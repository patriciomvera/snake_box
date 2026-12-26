import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4309253) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4292877))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 4374799)))) (.fork (.fork (leaf 44531361898505) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4325653))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 4342039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233353)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 693273020434023940974270644232) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214097530891) (leaf 85216110813211)) (.fork (leaf 85214231748619) (.fork (leaf 85216110796811) (leaf 85218258280459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 51129505521691) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873)) (.fork (leaf 4227361) (.fork (leaf 54428308889603) (leaf 54428443107331))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56627600613383))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 96211495673895) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 757673105447744466510940487698) (leaf 757653760568577280690654298130)))) (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 100613300412471)) (.fork (leaf 65424633159703) (.fork (leaf 100609005248535) (leaf 100613300346903)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356146207)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4358463)) (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 70922862583841)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 44535388905541) (leaf 48933972287557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366))) (.fork (leaf 44535523123271) (.fork (leaf 4391239) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4292939) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 53332555735117)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 53332689952847) (leaf 4260175)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217)))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 831958574674831012416107118608)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4227409) (leaf 4260177)))) (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 50033618231379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4211027) (leaf 64327672045589)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4243797)) (.fork (leaf 4325717) (.fork (leaf 65427317907539) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 65427317907479)) (.fork (leaf 118205486719063) (.fork (leaf 65426780905495) (leaf 53332287348821)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 861672762837928402911926845468)) (.fork (leaf 4227421) (.fork (leaf 4342109) (leaf 53332690034775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4292959) (leaf 4342111)) (.fork (leaf 70925010313297) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4325729)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482793059)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 66527500738601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 68726792429613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4358511) (leaf 4334095))) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 63228563054643)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 70926889590901)))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749276668477494)) (.fork (leaf 4276599) (.fork (leaf 4358519) (leaf 4391287)))) (.fork (.fork (leaf 70926621122665) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964618331) (.fork (leaf 137996964552795) (leaf 137996964552763))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4325757) (leaf 4391293)))) (.fork (.fork (leaf 4235779) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 950815326183454880137059500096) (leaf 4227457)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855)))) (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 87421577519247)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 141302345244833) (.fork (leaf 4424097) (leaf 4522401)))) (.fork (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 99517413499013))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100616656707719)) (.fork (leaf 105015642808487) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 131404458746027) (leaf 131404458745999)))) (.fork (.fork (leaf 131404458745903) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 132503030833321)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 100617462112307) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 134702591025331) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4473269)) (.fork (leaf 105015777091639) (.fork (leaf 101717107859511) (leaf 105015642841143)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 83, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617327796279) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 141300197744801) (leaf 141300197695649)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 114912858284231) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668906121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 123710025179351))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622493385) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (.fork (leaf 141302345474265) (leaf 1188499817268446144018875940960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 132506789159081)))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 4456943) (leaf 141303419363561)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4424181) (leaf 4473333)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4456951)) (.fork (leaf 4522487) (.fork (leaf 4497955) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 138004481400955) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4432411)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4489729)) (.fork (leaf 4555265) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 100617058443311) (.fork (leaf 138000454344751) (leaf 99517815234611)))) (.fork (.fork (leaf 100617461096501) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 13825064971) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16644137080)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 116557896908816) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))) (.fork (.fork (leaf 13825064995) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 17046683683)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17046986878) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885450816)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 15033172035)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16644595832)))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 113263120072776) (leaf 123158724870216)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 139651667968076)))) (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 139651802185806) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139653010145376) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 138555109113976)))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2236427) (.fork (leaf 2301963) (leaf 2433035))))) :=
  ⟨⟨⟨(jointC h 47 0 62 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 55 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2695179) (.fork (leaf 2727947) (leaf 2744331))) (.fork (leaf 2793483) (.fork (leaf 2891787) (leaf 3088395))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩,⟨(endpointC h 4 0 41 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3514507)) (.fork (leaf 3530891) (.fork (leaf 3678347) (leaf 3743883)))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 30669930512)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 2236451)))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2695203) (.fork (leaf 2744355) (leaf 2891811)))) (.fork (.fork (leaf 3088419) (leaf 3285155)) (.fork (leaf 3514531) (.fork (leaf 3530915) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22885548078)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 25301516340) (.fork (leaf 30133354548) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 22080389184)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 28925493312)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2302019) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3530947) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940547))) (.fork (leaf 4071491) (.fork (leaf 18322358344) (leaf 19932971080))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 28925558856) (.fork (leaf 33354743880) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 25301778516)))) (.fork (.fork (leaf 25570213972) (leaf 30133616724)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 17517248608)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 47 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322554976) (leaf 19933167712)) (.fork (leaf 21543780448) (.fork (leaf 18322686064) (leaf 18859556976)))) (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22483435632))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26241532016) (.fork (leaf 26912620656) (leaf 32281329776)))) (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 19933364344) (.fork (leaf 20738670712) (leaf 21543977080)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 2 1 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080847992) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18322784380)))) (.fork (.fork (leaf 19933397116) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 30133944444) (leaf 32281428092))))) (.fork (.fork (.fork (leaf 33355169916) (leaf 18322800766)) (.fork (leaf 18859671678) (.fork (leaf 19933413502) (leaf 20201848958)))) (.fork (.fork (leaf 20336066686) (leaf 20738719870)) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩,⟨(endpointC h 62 0 11 0 (by decide)),⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩,⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483550334) (leaf 22886203518)) (.fork (leaf 23691509886) (.fork (leaf 25302122622) (leaf 25570558078)))) (.fork (.fork (leaf 26241646718) (leaf 26912735358)) (.fork (leaf 27718041726) (.fork (leaf 28791783550) (leaf 28926001278))))) :=
  ⟨⟨⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩,⟨(endpointC h 62 0 47 0 (by decide)),⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 2 1 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 13 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (.fork (leaf 31476138110) (leaf 31610355838))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩,⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 1 (by decide)),⟨(endpointC h 62 0 41 1 (by decide)),(endpointC h 62 0 42 1 (by decide))⟩⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4309253) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 44535120011273) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4292877))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))))) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 4374799)))) (.fork (.fork (leaf 44531361898505) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4325653))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 4342039)))))) (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233353)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 693273020434023940974270644232) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214097530891) (leaf 85216110813211)) (.fork (leaf 85214231748619) (.fork (leaf 85216110796811) (leaf 85218258280459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 51129505521691) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873)) (.fork (leaf 4227361) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56627600613383))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 96211495673895) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 757673105447744466510940487698) (leaf 757653760568577280690654298130)))) (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65425170161703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 100613300412471)) (.fork (leaf 65424633159703) (.fork (leaf 100609005248535) (leaf 100613300346903)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356146207)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4358463)) (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 70922862583841)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 44535388905541) (leaf 48933972287557))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366))) (.fork (leaf 44535523123271) (.fork (leaf 4391239) (leaf 812149115899509319876720754696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4292939) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 53332555735117)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 53332689952847) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217)))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 831958574674831012416107118608)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4227409) (leaf 4260177)))) (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 50033618231379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4211027) (leaf 64327672045589)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4243797)) (.fork (leaf 4325717) (.fork (leaf 65427317907539) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 65427317907479)) (.fork (leaf 118205486719063) (.fork (leaf 65426780905495) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 861672762837928402911926845468)) (.fork (leaf 4227421) (.fork (leaf 4342109) (leaf 53332690034775)))))) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4292959) (leaf 4342111)) (.fork (leaf 70925010313297) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4325729)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482793059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4358511) (leaf 4334095))) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 63228563054643)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 70926889590901)))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749276668477494)) (.fork (leaf 4276599) (.fork (leaf 4358519) (leaf 4391287)))) (.fork (.fork (leaf 70926621122665) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964618331) (.fork (leaf 137996964552795) (leaf 137996964552763))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4325757) (leaf 4391293)))) (.fork (.fork (leaf 4235779) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137059500096) (leaf 4227457)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855)))) (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 141302345244833) (.fork (leaf 4424097) (leaf 4522401)))) (.fork (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 99517413499013))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100616656707719)) (.fork (leaf 105015642808487) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 131404458746027) (leaf 131404458745999)))) (.fork (.fork (leaf 131404458745903) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 132503030833321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 100617462112307) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 134702591025331) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4473269)) (.fork (leaf 105015777091639) (.fork (leaf 101717107859511) (leaf 105015642841143)))))) (.fork (.fork (.fork (.fork (leaf 100617327796279) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 141300197744801) (leaf 141300197695649)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 114912858284231) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668906121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827)))))) (.fork (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 123710025179351))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622493385) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (.fork (leaf 141302345474265) (leaf 1188499817268446144018875940960)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 132506789159081)))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 4456943) (leaf 141303419363561)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4424181) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4456951)) (.fork (leaf 4522487) (.fork (leaf 4497955) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 138004481400955) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4432411)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4489729)) (.fork (leaf 4555265) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 100617058443311) (.fork (leaf 138000454344751) (leaf 99517815234611)))) (.fork (.fork (leaf 100617461096501) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 13825064971) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 116557896908816) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))) (.fork (.fork (leaf 13825064995) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 17046683683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17046986878) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))))) (.fork (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885450816)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 15033172035)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16644595832)))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 113263120072776) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 139651667968076)))) (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 139651802185806) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216)))))) (.fork (.fork (.fork (.fork (leaf 139653010145376) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 138555109113976)))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2236427) (.fork (leaf 2301963) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2695179) (.fork (leaf 2727947) (leaf 2744331))) (.fork (leaf 2793483) (.fork (leaf 2891787) (leaf 3088395))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3514507)) (.fork (leaf 3530891) (.fork (leaf 3678347) (leaf 3743883)))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 30669930512)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 2236451)))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))))) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2695203) (.fork (leaf 2744355) (leaf 2891811)))) (.fork (.fork (leaf 3088419) (leaf 3285155)) (.fork (leaf 3514531) (.fork (leaf 3530915) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22885548078))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 25301516340) (.fork (leaf 30133354548) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 22080389184)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 28925493312)))))) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2302019) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3530947) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940547))) (.fork (leaf 4071491) (.fork (leaf 18322358344) (leaf 19932971080)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 28925558856) (.fork (leaf 33354743880) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 25301778516)))) (.fork (.fork (leaf 25570213972) (leaf 30133616724)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 17517248608)))))) (.fork (.fork (.fork (.fork (leaf 18322554976) (leaf 19933167712)) (.fork (leaf 21543780448) (.fork (leaf 18322686064) (leaf 18859556976)))) (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22483435632))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26241532016) (.fork (leaf 26912620656) (leaf 32281329776)))) (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 19933364344) (.fork (leaf 20738670712) (leaf 21543977080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080847992) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18322784380)))) (.fork (.fork (leaf 19933397116) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 30133944444) (leaf 32281428092))))) (.fork (.fork (.fork (leaf 33355169916) (leaf 18322800766)) (.fork (leaf 18859671678) (.fork (leaf 19933413502) (leaf 20201848958)))) (.fork (.fork (leaf 20336066686) (leaf 20738719870)) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606)))))) (.fork (.fork (.fork (.fork (leaf 22483550334) (leaf 22886203518)) (.fork (leaf 23691509886) (.fork (leaf 25302122622) (leaf 25570558078)))) (.fork (.fork (leaf 26241646718) (leaf 26912735358)) (.fork (leaf 27718041726) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (.fork (leaf 31476138110) (leaf 31610355838))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307104351286022947008974849,43893531317140859200334999466348547,36348583872420101510567642270797831,186104251986542214890497141950568992779,186104251986539797038821883895200616461,204715715923834479875035254791665913872,26611551468874179003327384360587281,180786690887054981592196098807461842962,22717804197570936019325552790081556,2795589178279578608743152335584827031729545696354209435672,42512821916204311943080085215842329,180786690887057399296261375476134842400,32886730854116157514563312765433374896712696565797,40161567950068951842328705229721644,2177945403340812686520137377560824216293421,22068687851214777970012097658523698,233962301564917945434038904101108486196,204715716399240931661029344854877540406,43567269502090665129625028923592760,196739373710084838569004015051107209276,4753999269073820604872522731581,180786691055414826934773596026428461118,180786691055414826935007800800579948608,180786691055417244786286724495748370498,3169205089899514502266808700995,140940972100,145237708869,143085244486,299849024472097775554695242,2439314167801031911181859215795346656301133,337644682622678749505226878858565652564,146314006620,139865002077,310722272073888647323062370,3347527697054309484932488564835,42918648374063510722972253082226793,159516447083345077272912675471578501226,3288099321908733349556975439980,30507200271690417960916900147597422,3268289863133344097525284802671,28558900489821458316007685877665905,35537218112854736354894710077853810,329668097554835392535778668967513034869,233962301564951795799709967101868380279,2206991148294064896001969964121238533673771585601999573113,39674790119581311752153971198857339,3169281252668872079474821173373,25962752021863400093065534578921600,25962752094399687139706233443356801,249914984595977343288003923809345998979,1644360053834124851057981014944967000494212,186104252075675106644611919399380095110,196739374185455023761037313553412001928,265862232723678548598829126245079847050,25962722379003041012121119165550733,43162096766047774152942870219264144,186104251986539797038821883895201075345,43242750948432238402841872903016595,180786690857339584946068513693184037012,30830530399284353119650688324735125,252567355894381476621443718037472710807,3149471794041146863022618120348,30507200271690417996945696361287842,265862476172014914599720371986606067875,297767842154862020708585894520412967079,25962722349988821341376621411569834,265862395022569459364472591800288678062,32454242362093741088905258800255153,2911758290802637286683556647090,25962752089568706389893164498194613,760349891013496714025773096096321950924712764856275127,40242836246231324739646833957540024,148459851961,25962682735907564155164629111148731,4437082994599965164110731022526,36348465030176330186136438178844864,760341120219373510069379499691123885335545539798700226,2341300881777161219535163002771723456516292,38944762046103104066176506045403334,149533593799,25962752089563983807211123655053513,7405832655303098032860190200639126858159774909499028279499,4952060006904763897976056320205,22068687848796335998934887491473615,140938678480,41657524977320113908159717963498964063937754140884,2795589178279578608735842149644263346977369473755260227797,42594189297145527381072347183255767,35374632025900666463176820036079833,1436882652777240755006518861403308739207581226020245727,2504646385162247045344412018594736892186850,2177945404801393765991652593900755492540646,32778889669976225331238991000703207,329669314529129430118844100839923421417,370210605675735188022168430346980233450,329669314529127012267078770800868200683,44542568424457712653901311507501293,957920064979232636976704988630423006101575012922626288,212692057454248473050364196373801210098,45676208416060176035548359264218801572232045072633,41945152189828673927506035142103290,38133366589275718217158620500136188,3424329589804749168920475707445030308054542324329608958339328795054333,4555904682500627811459051950334,30830976061325863755319075577106689,37321971173552990790660860997406981,180789044280418483373714350468254404873,329668097554835392831448998308226797835,1137509385371621685994188157317080332076561649256304909,364893693692595524530553202105858855183,1376997623410690678515672364753467167166164705389056276,26611551472501694331934218119287061,4476666848432088471460024291607,3704068939758483449699226030360,35537218114064400044272287634624793,2674044785497858175912212893978,24502874109260193320881697697501468,233962301564917944991317048545599983902,148460835103,5031294213457524220588436394272,1644360053834124834132871930343378427253025,3486193907448872446047302979874,30507200263227051563690982521868581,249914984625692740376979467473628991782,24015571422417713554258430401974569,26936099741556029352577140663914797,1481004570367263352856031381048371540398382,277164646208504581633241119148331700527,29775706427637671673137684370493744,180786690877146625427060612515202601265,25962752089563983933327306921513267,760336735714396183146175939685324353617021030931829047,1644360053834124834132871930343372253204792,180786690887057403723516010550748516665,289791419692923541869961864077247123771,32453915510862602248077773164024125,41864280006663542030578308029223234,42513317113980395484144620070375747,42837340469862738669863241236418885,5268800961895575607762986799431,43486615319706200879726026239840585,364229079932416571308440481596694270286,366887535923986403054248095717254959439,45110396607160740651623352146137426,45110475893359959425771834543509845,45434994447018386152554990564086102,138791063895,138790801752,138792243545,41944676733798531495709248820711770,41944914447302065171209562179834203,139867361628,139864936797,139865526622,139866050911,42269195287456958222492404841288032,145238626657,145238757730,359576781709455861038937973864737476963,359576781947169365753277156885713064292,146312368485,362235237701025692784745587985298166119,140937761128,140937826665,140938350954,140939399531,140940906860,42593713841115384949275560861864301,142011306351,142012092784,142013403505,42918232394773811676058716882440562,42918707850803954107855503203832179,143085310324,143087145333,143086883190,143085048183,143084982649,143087538554,143087604091,43242988661935772078342186262139260,144159052157,144158790014,144158724479,144159576448,147385389441,147386044802,147387486595,147384340868,147387093381,148457951622,148461097351,367552149684165356276360816226419544457,44867086978116139380684467528077706,44867007691916920606535985130705291,149531693452,149534314893,370210605913448692736507613367955820942,150607008143,150605435280,150605959569,150605369746,372869061667305019767976044467540922771,372869061905018524482315227488516510100,42918886068220688735045050043634069,43243404621879115461828206064210326,148884245591001468287138688395452256663,127616597381139409817474135336864092568,41863963074673623860926996015354265,43162037289307330768059620097659290,42513000181990477314493308056506779,8762595218031459531729805416698268,8762595218031459531729811590746525,168822178868777292876783065939612930462,168828020777256139983637985154167935391,159523424806761728873311335728447426976,168829805847190799716883839808651006369,19148456740462739700920832449974690,45110416416619516040888584421904803,19148456740462739700920826275926436,44867027501375695995801217406472613,168831103921424778598484417481879261606,45435014256477161523720047385776551,44218069680258061298283212308615592,25963197756440607443559670334099881,32941148949223585481769405296611754,26286993318058866233089087030530475,37159692081219635016118158491750828,5031294213900534324130001359277,30830976061325863755319075576123822,2931520601028285667213412929967,37159692081219339868212979138924976,4555910727129671834804542804401,32291636424574613711617968346075570,3169281252668908119266956415411,3169281252668872081673844429236,4437086614293784211702045217205,4437010451524426632295009489334,4437086614293820249297304687031,30830500683885788332523516058833336,3486193907448908483642562449849,5070913132336882697304813867450,5070913132336882697309108834747,5070913132336882697309109883324,4952064843050818288247934423485,3763492480381300689683561189822,3486156430305742534773857849791,3486193907448908483642564022720,3486193907448908474844321944001,3486193907448908483640414966210,3624840776211147409582806471107,3624840776211147409582807519684,3327718237245794467389037351365,2674044787859293618926168248774,216680227991626147812073671582868935111,4753961791930654664802058637768,4753999269073784576075503768009,3327718239459457803828834079178,4516285764802221305012859179467,4516285765982939033117443494348,4516285765982939033116906623437,3941811461496542637806823084494,3307908780684068547398021353935,3307908780684086572792720855504,2753282622960706511864854680017,3466384448673483194015612342738,3704068939906147474281449853395,2733473164185317259833700913620,2931567749578026538715247284693,2931509719957967308410813944278,3248480404358026903089242706391,3248480404358026903088705835480,3446574990340905884939637887449,4971874301531059630702225723866,3327718239459457803827758502363,5031297842006212819711761977820,3882383085170482968103345066461,4516285765982812925730270482910,4516285765982939033117445460447,4575694797429831507103957062112,4575714142308998702820923478497,4516266421989107470946063880674,215350837716757361801984392577199215075,3288099321908733349558586053092,3288099321908679299764377227749,4555885338949590164649665761766,4555904681762703998716461060583,4555904683533645479585176228328,215350837716757361802056450171237143017,4753999269073820613670764810730,4753999269073820613670763237867,4575714142308998702820921643500,4575714142308998702819847901677,4753999269073820613668615754222,3803107770711970549684427035119,4892646137688395506226247963120,4120135278462438790265752261105,4120135273887592216790255014386,3446574990340905884941785371123,3882421773158037992859834126836,4714346501600092891192249684469,4734189810298395324043813130742,4833217761362263787724288037367,4120135278462438794663798772216,4437086614293820240499064181241,4437086614293820249297305211386,4437086614293820249295157203451,3169281252668908119269104423420,3307908780684086572791647113725,3149471793893482829642153791998,2674006099871630507778622296575]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3163752277628796811949290658129642685545715694352441242276687464013829752233987019648146322686219423454663089733391484967726831356475934593172656330229381433846366585720049531223768573333767549402975961972796184012442960095669792550561106045060259934738856958382523265705280788209617708229992567921454768642264743855587169315803949412980058582730239170671431969562873345984534377905850355319986700558650206967932909652811046847613165476491975232026608589843230661115282176398568923538323129691547133594228607563736360761255056009554949605446518728751509352256557987487308610277862293568372915428547015881573046496022064948823860634198778077784047095087243730349756085067769375947213973109527243671541991387282086747515519920659145633987723262218668271719831946499099639168645980603057474383328225407640367124302453627265239340316508410939974553339868646967182426645684638248153457748552194659067855148525541853685578733622743259339492014590603569564392244055146858486503451480586481246101405623712608412462840705613203514001740081371613791378305243876632417707012248665337085557232036107610344725125142496543921278410385780547061290857336018806810886438674791017951249004033063547794414410307994108660734888777156772989122313108081452296600702390198380680946869566855035316667918072792705377636383017255175664318345002988436138890689958684370541329498231874365280227777237736927053223523658473448437148527390576287880525332881137591664284442640098763570995634429861145036630629778662625466589041785595876569401356976919230992780824709115528039331274100794141043394338884860079456202180349886799097950498048098083961945794486189266237899730597894782183427875317220046509336229531172472749367145070183226621553594306845800037409639369993671757552463356042061628767351721250454574283841997310260774803350738001256290376785131163696038446719756591616264511586633764089924489875186924251433333273007553524438863613510845002490785634287014891829573237546756705358183011928532682410507723785648364473437448185860843750352778231494546357070227245412207734654880493433035414857141273820529045096785621750450172992291998222592702003286677471969848477646088882397636684311134274520226859438367480694426942731841220928658240052973609347613961495056301161489575501034602347239328819511485313877834475312694439955735803294690583067316730426086290413908383989040458297053380879322233965344779691033642664090503938778921777034351467073607526830921822146600147210137249680579531426763100138734091734946270380939521948440352941297251218240277219137803730653466697344870546309816065668851349901515676273286689108334344927409117382362504415702811719605725660027768753310470432166876572474719935612212577112466171309215103857871353726652685626967178333860625555728336884601444471218415576031652362022367829917527930511005981440082780689902442273805161605310904712032929074750043795090718785150502387334283521463765506795581578233048929649914587225051928117631915809719194396793098569142685236511832286425899247889183696372988211859275321253920665783561711940875370866459345430897826344991111392615721967013139867232756774387158360508707463580559645413826124012686802110018792794814507282959360671489341760284439549625371939158474558287608155378220127721138037037871329780078836920073816959218266244569330602612943496401556147616469276179000380262555352668016207332691017335238727847117294123270206524622145924452649550313646789686675977921393592993723845680725360068948010137981166183445840730481338382452456706789791273309520572860288650893045256445845655991458123488401938502383018030501894696666208991719954768308612053822317389042332273961486463059804809776657692496357135673954465445059448068456518877577117700912996695206725573071386358782480240758685924464093309572223453388335539693625782960595320898133174105611896685037338626448638699089641368255559517477873602437513915948141250878600386603004891376225673899738849115586236599289494466919345531480582172784521516119757913161263664926377852832890809268061520858662932992835205451102990829853480460776042891219453232092991930177931861964258892040912682879670078609827425501764309651824813989974465542440168592743079567004561363618963375454727430810440426660252508881683261980487499211685684354360022492898526852539357731150191541041786462224155719587648910331216622)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4555904683533645479586786841089,2931567749578026538715785073156,2931567748397308810611199840774,3248461060364195340917863092743,3248480404357900795702069694985,24014927634359034497631122274652682,3486193907448908468247252177419,3169272794910591342927906902541,305742966938750860027394045238614331918,265862394982951749853871815225852301839,25962722379003041012127721604518416,4555904684271605314527447880209,41216391921713714539212265485668882,28558900489821458225922484426281492,28558900523671823896985485186175509,30507200268063640538086415674380822,28559851265248772581947881634042391,5575692690974617825417313494770812951499969049,116933601584033242607104381085009596091044570010138,175400714450346771851381695739424308123924785664539,4549711394572603867728902718383357571207631391,34888101768912445249870628528558624,35374939035030261663501614721929763,354244615838900883189965544579389297189,38944771949623418457329287430148647,5620457541502900817219817707998975871757128233,249914984625692740376979467482219418156,353584789282056866021444330250694627886,24015403025096113002293316307948082,36347989618887365047954577283879477,1481023850745019859579198114395175669469751,108163253709872121097190598311940256327146248868409,36347989610424589072672802137444922,30830976061325863755319075576910396,252563705030931376126233574522846286398,7239232804119049745371730425634590856876680098575943128531986326590024,265862395022569459069324686621476655690,249914984625687902164655577960015368779,36997412993724048735567014506140238,37321812696675042520708286523019856,4516285767311230720409044390482,30830530399283615249872336041448020,265863855375867962913309200399693517397,37321812696675042628810070742700631,11770942771933746296432997688884831961569813430539111535196,372203474579307724337596985681841820254,3288214172222996153545508917855,3479275619725248328983523385117586881175982689,305741587804218826545941785975734964835,38944762012251852933385782236811878,212690516020761455292052988652118086249,1341079759840499971006083916684386130050996685400183402,36348613544294680244246560344674923,2874788520043643710325391624171279861748332,24442999813296436505318398341138542799347356271,25962752094399687247816819930993264,25962752094407951443202838046872177,3961659608259324773984574411378,2989209139297966947522438753201266093920883,36348613544293942338457013966606965,110356576607101797108096338201424233487612941472376,3054543353746787132507406677828165590520442,38944762046103104012139907586724476,1677031144686099795064038543006562897465983,904041075565377921909525143115272847847696676619227776,25962752094399687139712835882324610,30830530399283615249887734573470339,4728248030571272513877362856824835262816522885,26286993318060046824709804441834118,34888101768912445249923409650324103,265862475865002155865607695309296112264,348265037206907844846912664000298029706,4516285765982921018718397141644,43486476661956663344217073532375693,28558900489821015504077924302557839,37322139533397595678552304642298514,37159860451945310204367207345001108,28558900523671823897003079251268245,3005542694857550762757587873009091034944151,32453905642403350847595833979310747,24014927625896553688260121381278364,265862476172013705378482625205320028829,37322139518890485843187749662102176,751327671079381300143742187551609514912241527158018721,1481023850745019875295676635358312045744802,180786690887019922300633359198328099492,269408099156990343750078204944663368059641247310123685,5268825141150053860269454463654,7405832655303098032860191660972618321080153553078332101287,760353909696935454087900484737623851425899369254032042,37321971167507623768772758745551531,168821191800840131848027118312841203506587338117806,268524664176451282985383825773166531248,285803329839493228493781202322612228785,303081509101040877041981006692003091122,5268825141297717893649918792371,36348613616830967308897256181633717,36348613616830967416983647238525623,24015571422418008684149211246236344,24487601273116629221458566622823972569463329465,212690516020829156466243086382749717178,36348613544294680244259755021210299,36997412993724048735567014504174269,2901980534962489597410538748409165874565822,4555925234239507208155616023232,4516285765835455165716335203010,41216391921713714629284258033078979,41216391921714895220887385137386181,36348613544294532688325962169225927,329669314529129426429441249515931177673,108163253709872121097190618865302575331717933470410,28558593474646200765710439315116747,337644682622688423272516633379289797324,180786690877146625427060665297129738958,40242836246231619401088478442164945,13471261792859106092296916727057369904702591698,22068687851214777970012093631697619,200727545010072261828227523482348884693,3248480403915305045320213467863,329669314529122175530854708355058373337,28558900489821163132080308454691546,38944762012251852897356984680977115,116932263533857540553692416912386727294233739727584,30830530399283615051696364278158051,329669314529127008725411999445253886692,329669314647975300667699457731209990885,11330096293040006539402480719477573655202960102,11330145297688932790088040097540943955692163816,1595459959802725429652189596414422045134519129371415274,38944762012252443247225932884710123,3248480404358008888690196353773,88431287059663199562113333663126607758584455467758,5476929649892202222477537252079,156864157617870762744337563727712850672,397739251164516792961962740,19148842992262549350840910433325813,2814859607507293618933214021940750292456182,1030085803425866628615685378809,11683460271360928952060639893885692,26530045435023261973509337843340029,52093929536524157817602,138253991962742876746046859520825103108,760346967697946270602603762683033794519740114804871941,2337505251030925999026462626568,25022819165191225915857892152018116172429857545,51025628830409587632289772642438885905248468915489325086348042,354245183993966258135752028319805182732,218001829662727834747198721987784577805,26449272401930184010181749831209742,7405832655303098032851550218666524904986062293192180732688,289791500574969112473386972039515607825,289791500535351403996074101564446774035,79197344532,180791640716103037802978328794078909206,26611551483382321910427464744833815,269408099157023010857464874322448136472502234062623515,337644682622696886934710375181049500444,3836087548218650282393803440915119821295817502,285803329829580036330057194135986017056,269415772397458143863466829732639541073837354066744098,24015403000916416018380015402783524,329669314647975300667573350337057657637,186104251986539796595883853344057594663,204715715923878005484186006542571311913,200727545634048443732645679314963469099,181245383063859461870383145730450198027520330601262,36997502145959059028320866741261103,329668097554835392536229035534836044593,249914984625692740377231666862328910643,186112527843532957567920328392394937142,24015403000916416018380011912565559,249914984625692740377231662456496755513,26611551471292030570492455897830203,3169205089899388377286107468605,48151651445975493041033368445870987233785998941766830848721755197805957955,249914984625692740376979467473628468037,186112527843532962585957180180877546311,2901971893925831704530549098773975979365192,904041075565377901303083763644125965554756691874288459,186112527843532957715494280982608221004,24016086405474498940258565040116558,307089591692989750500954959,372203474579310141894088338353777873745,24015403015424706445376282910921554,760338927966786844621247127364868306514914787930870612,1149509047865181458787926680737788671331678646420902743,3704068939758213198527815979866,30830530399283615249872344632398683,2700651024622568841397317967286723029668704,24014927634359181999515119844037474,1524633828094222029504456422040707677819748,37322139546697403061859105378800486,25962752021862366931282223063634793,186112527843532957715656430359866282861,24015571422416532836517127920325488,353584464743682867896637870471059149681,24014927625896258540359344638301044,180786690570086717552731123186665788277,252563705030939839788697532302248219511,25962752089563983933305310782460792,25963197680277837977869680838185850,186104251956814728986137381747525161851,249914984556359633187215438678140294012,92815345907744629510584244440161448595562310865790,26611551472501694331934220267066239,24989711416483701102559725712348033,24015403004542750683297541253534595,186112527843532957715494258991839089542,4437086614293820233901189403527,354245183993957794326849152608494523273,180789044280397931634582743388680098699,372202663164052316589805480618274984845,25962722379003041012121123461010318,24014897915335315691232747059418000,329669314529122172874523561740882940817,24014917721167018437698118224188306,181245382982185712283525437601411127642498677511059,4555904683533627465186666746773,305742318060122840006759277675078357911,348267877318712142683245419468543038361,2983764622806425916699480968589982935487387,1377018815095212671564847581162046186099149934054970268,37322020685109933053746711951348640,351586159847331051444157930458828608418,249914984625687904231195321767769707428,51026487198542791141874726225649425525028707017680995911308197,180786690570106061398862620982075691944,180786691055417244786286724494137725865,41468604950067456086958,28558900489821015504066916299674544,455767690506018993347859379,2703702151933648721566110946228,40242836246227044608562604036068277,24015403004542750683273349849846710,2693930422095688636439908979641,4268724344014864689867306308543,24015403000915973224453653729416128,186112527843532957273078714172829602754,196739779833645886687998519554443842500,2931567749135250637747737105349,12489800319747866628016019318738310351781368774,5110308364664699418077940552647,1524633828094222029504604518406456083157961,28558900489820572638091759902823370,30507200268063640538101809642476492,5877887142615181391378499160111906694326244319720927649315775939384273,329669314529127012267511177946068423640,329669314529122173021520912824122381273,22068687851210498055109441380160474,59463573977930395829502283891254329692137469473519480110060508,28558900523671824005089457423029214,38944762012252443193167342312887263,92814007574436047271985383508885440840822557709281,59463573977930395829502273920745970164684408445163981651416036,35537218121318102841946314344469478,396258745804450297301782611134096843549999051808783005619880911642248740082664,249914984625692740376979487264837768169,2931588303825807262225699214314,40242836246231619959596413208761324,2047303554053674929168215959717538937738221,2700651024622568841394661654154507363718126,329669071140206928168818579449109287919,269412849394183482057630422354510742272736904391791601,36348613544294975410161736666747891,26286993318060046896767398479762420,981873342138933371907235151074264588857644951395210229,92814542933886252825460944645216400648388741108726,6228714463779597514417037719306912500573328946035108549624,204715715923878001794837172006498735097,2901971892952276043554826052449351789286394,2901971893439053865579837921443282954589179,27341341819169328790467227894780924,5308422302316066243667432838141,1206060580413940172999423695904338448672528952451858678000966140378939974522801825954914210815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 160950810355457358051045378651274588303377382189976926140555657365857186723097628875383427386339954082604199630838880862745603521105860308674309256964473258116639297944886107473709558706292610439519234758452178380349037979275881012139432781374754489747230258529871925955436510280961151655818458828556101598791369278684196881654587330862547244372575911273829757690555748712764629455757746967424802446099226487394394077194547193354827827776946982864855697631036505567290252246679922880697223156647910990917216707816008636473566566273125333766540169054312822748759406862299763788898362523157528933869129414790508685600997523360543161381185286260708797815458767531153925273661757726479530874536212426265659640346777561898391867702261666609181303199259549551983133089713327517210506586432303508353686285677467634237956527722457583554223587795735306997912592729274283730254516420871255888886241672022759405967504385995987971263853599001408772884765655524987484789742366903561549489137789136557375644055135948857335409837487965871013370634610634186200309345820863442330276684400198803773941190742498545676892412222363948365689313894804913169634581021320383077537616614281062553283204895562173904900834917162288676087841378416118377683359741566239876985420756696472053063579757171886070968670903897034583041397603473627325239231916322650544512716962201462618499493371129572460150129812215001772497676815843644957092073246838597498165119965678381588362670167865248891544092532283619035895304639556397144140051941767212765402691759741257188089973607664627905905107536442909356381075105511001841440789424880581327090353734723483479381867399550902533304727929388085740540883820741302006897110801039596257532847376304489856875915779669118982807750911336234041027294150628096906701185743929115236486187742074771913772002543188661491081789768840244443833508592796612646072907226489569949633782217906336346934531580450368463008972276124402621999123814298320542284378932550986022737813813352698180376539606329456413735191779656105506187912585702143760327561172584740433151933277973576176272140345587464140223126918738962759329972043394590092868295929732701607683282667762771131978766755805937275982067696653230903974652333715741901206840129182095558375789838155667984082407068656549547222768510430117469972415006073265638471438389877780812646093635674787358514975492410616947346780001705923022753641172325013498284770520825703560655579373534145480850795853896961354876837518614898012317238014073219633147557632198075550092545549458218856491295186518468134996577476184555526194336799818159091497886341889657793215536655349104948282119942435560368750963500095039136406191339499353234209962281392174849801756242204416487229978535800962617574085123194984929628667541353020385728875489282397915484964108897030636992184825928891137649774369334179368079313838861637398819703773631709502842345184907424000759975414166225006487662933946356590287126212200425849050402274229528568151910941250713020967507689790829556975622915511573141491498945781778870648719901936346142469371488677242838234715123877043823304116140091014106628093397258277082421189820178725974673899766220468796750482427857379687663885712195170432274784105052816122598209725784184784427486831972690282839848953230344167999386247758126812773873692330519596714398472632399906516298738736897077252364581661571723714439283863594575835995512779967508826989343487889710458669471452756400000916162380529449779417803279046504894070944761560266250201268045489601818704233573429149363306061515312494125200703167492388663599902417372129821126120638104713685864489877938394703029315293781136286973185289316027842565104182162868979266428490197263444625653554741792871515007838337890040886562565947700820309569925772119741575706909106905309763404920726423174450586629839681875790400972228335049109142225916702592544527682903242488211148751618124775101688894373715422559498642251404484979686463334116189526050358816970147259454280921045763135587398494024396668043970693602094447593374278660761949707169170670879974)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [147224191945061056274343712878947441923602735651629886804479729679193649176451910375412737,418006773345443422187211439489911378453867838502803026051069842434,87588030223641381459604373141046203088663086968504084030166023,24015403025095670316473141196264463,38944762031595994230822947792098320,1677080330746689834323444123434126794855441,249914984625687904231195361362805298194,24014927624687332720740317417149460,24015571418791378817263514471896085,30507200413135771963568633870554134,3169277634155644630609611985946,3169272790188170816862733472796,28558900489821015504082323689706526,329669314529127012267511116365095769122,2896650335486922270927977336381814061732899,119857585710319015125355296985217002404918193132580,329669071140206931710737561194981757997,25962722349988821341376621411341362,3169277630613869768457377846324,265865153450081387399248813215248290871,34888101777375073651259213396513848,265862475835275876673440246468148991034,26611551471292030678585444024489019,30507200268063640285858442892842048,354244615838900884223001227105633670209,5620277838513471104152997434859958932336874567,35374939035030261663501588951110728,35537218121317955232211248051065931,3383679019506195164679838232448158383390542095068301686511282872751182,3486193907448872446047034545234,249914984556357215335576213817837458526,3005542694289365972313261200399108604367968,108527826178030860088886339237051594824322694354027,180786691055414826935007816193742738540,1005799587227802531683960924766967008064160680210863220,2814873565942712498890772699196012143678581,36348613616830967290882857672152184,3005542694289365978359956351844898689717370,1524633828094222000490236733244422649812091,133427139710,303082807254484881893733984622384092288,4536115777825355249546074100865,37159692092101738334143883918808195,19148456740462739592814643741037700,1426203646406363384273394832517,21905774902143333542426947486848134,21905774882800077508576728058008711,23853123972658047252902510973785224,21905457970150020451226353882207369,203386325559850936588295129537867519114,203381133114390030497484927101755823243,36672854840491326993900825301062796,4437086614293694133112160031889,3169277634155644652601455580307,3169281252668745956693143196820,4437082994599965161911707767957,186112527843532957715494280982608614550,186112527843532957715494280982071350423,186112527843532957715494258991838794904,186112527843532952992695430557966013593,186112527843532957715440237787079775386,3486193907448854431648526537883,5239044458524485725745940960412,5546266388730122256313482351773,5397713584015876623325587444895,22068687852418981315028874801878177,3248480405686318590380841637026,92815791955315706860669404624393701683093110199459,24502874146737336648951355551454373,2931508511032147689380639904935,30507200268063640285884827950683304,24015571384941455814010702051972265,24015403025097441167866622859056298,24015571384942783979584009139950763,13247584645229733836846057142770467518093038764,1524633828094222000490384325211408151647405,265863855375866753692341680591165985966,15577564092362419610404890259657903,18173989825034336628310232526918832,20608889255036149900346433734644913,19473074317231656356605387662169266,20609107159080908168564921851647155,1524633828094221985981060880573403872105652,204715715923878000761675388690687988917,22068687872975737888951016173573302,1742442458415038590910637794005344580048055,7258737057852831522156039296966060811118702202773974389947,14274088619335996136739946431877354068587582652,1676260544721728072397509576487847205041532556463740093,13471261792859105785240637401434445707944924350,163706025371154781616953599482190788302644208735424,110356576607101797108096330946540970069349691233473,32886730854124797821054468377034102546341315056834,32887310717063413337113088666322112093838343509187,112692759038186976157081186305158818958779754252025966721766596,904032306555553959089378864863612351303845885512193224,904032306555553959089378686600246694100966922827076809,13731926382360396385415947527518626607452636124319827104971,48552154674371923907790,55635704398676391728335,330041766593454182076880080,26773830569670458164952863059580114,8762595218031459423623622881809619,8762981469831269181649889574098132,44867007741484650152229848714679509,41863646123334841000422768004666582,42512683230651694453989080045819095,45110396607160740651623356712457432,4728297049178066305686955455784187424462181594,110355506171332270396523925940045996997198638978269,107872386159347065404812297706829627713147262336835170689193182,4753999269073820613670762747104,37159692092102476203906832300872929,28558593473437274946095822220039395,37484250253795317373506799905510629,108680514210400727010487876401756256431865313698314275509966054,108524213413721982187621044777635611778373124199667,1580514644371551952188670876794809638371598778159666420,981873342138933371906910622617085846730924689570501877,36348613582981044467807019990553846,22123733193708003007256512915451443979694281976,24097958833301447425773591923266811,388070205934956382462776574,249914984625687903788257317617523234050,307104498373771494882153733,1524633828094222029504603941899517848360200,26611551490636024402067829469484299,43242770778445114142980012639425804,36348465030176330114072247071151373,25962752021863399894898354881598736,24015571384942783979584009139688721,122778269925268863730902738883275895556554373731606,4753995644657599039016400852247,307102727558389216710104344,25962752089563983933311912147686681,25962682735907564281265417603781914,2703710616775713404783830340892,307098004867506436405859613,194756422780554129666448276952246468671975350015263,307098595055344753263908128,28558900518836120600516969098122532,307092691088311704374088997,307098594983146421737624870,307098004867629581708170536,307100366086913007689274665,307102727270154442511881514,307100366303112178082125099,307099775971259828217976108,307104498373784689021687085,307099775863050291858773294,307104498373648349579842863,307104498445846681106126128,307100366303098983942591793,307100366086776668247430450,307102727774482833986688307,307104498661913910103643444,307102727270018103070037301,307102727270141248372348214,307100366086899813549741367,307098004759420045348967736,307099480607159876518810939,37159692092101738279995128829875516,307101841790401311341417789,307092691016236518150116670,307092691304484486487872831,307102137442643678262072641,307096824095715345620669762,307100956238586188086515011,2700649695394632506612532377560599725741380,1436882653580127475173593966912268133070350720778507589,17841979199965359313391569678112362259917837638,2177975979803427210865569337747048438961479,2613538739745701888620248441083411248321865,22123722304672829494210973290482568151075001675,305743048464536131243695227041122489682,2504647053021598837857998139073190502470995,2504647053021479995614964612329748568610132,2765985240126282343222758769305511493244245,303084592264994792521082999766599996758,92816639350944872500726736300870946881951825794391,3005542694857550739783865175578043629311320,2177975977045039327527820152583231652762969,2700651025677343308732789910227289700177242,22123733202348796325780761777142902551640151387,22123733202348796385180122998088092421653402972,22123722304672829494203719735564880376026764637,168831104307700759727837183830066074974,2482868980565172449537177783648903695308127,12132988410529487845262913324741374078703900000,2504647053021539416737735754298481785050465,372204448045827342873087135775726114146,20518068653036350403342620899556578395517490531,305743048296184749267478847767724823908,22123733202348796325759001112389839226495440229,2700651025677343271256385154482122902607206,11280538138740747198934597176726425476810455157913975919975,2504647052047993665326513511359815847646568,92815345907744629510405947224286238669395464721769,2613538739745701888620247702460087010727274,2504647051642345467208851004781336669328747,17841979203953043300746317296931891835472057708,890310371731496519370986864305156871250952055966955936619354789229,17841979226549919229089887136296611860237915502,337644520363411592435929861687341356399,2613537409462743494864913507544896819828080,38944732321035051453756143542736241,39593719901079664444592429204673907,264535763353474756201991309898597635444,2177945402042579981707936028535229224818038,12533438077971378875272421178090791512704128378,7441682517603502719160773864876177398387598152645213810182754295289211,3054543355694136167962090991794786087671165,28558900523675365833977211120031105,8656295139486992636239053450665432489364362479963224511877,24989711416489013764852949767591303,2052702877929124645903210152585007542146442,4437010450491282843585693619595,4516285767311230720409042425228,22123722304672342468755000945334332343126988173,957909102869360972214468936833057843474824200190170510,99393441429340613948591674829854779637900794664336,186112527843560768617732129392876066193,329669071140206931710737556789419054482,26936278024267008336379222115620243,4516285765540217175348414256533,30830530399284353119661683441014166,24015403004543193477223899436586392,2874765256281929142365813836708087888942489,12489800319747866865701715492203032582235002266,3169272794910591327533938546076,27422996422752135257797150006941087,249914984625687904230979148989682455968,33752148201164298551842643976754594,216855759627945769123792311159710482746657148047140638518326308936213604765240278586070443,116933333969616434252208668891460359412122296522156,23728934877907250036687133182407866278515840430,107878785860725721356684802164015007404298054191409409411880367,960911027232220818239393647272359377425656651473589683,7847263242607742227210763747446380634049648053007063193016,2700641055169211539279876315016958179710393,23853123972658047252902515537188282,30830530399284353119635293014463931,329668097535028352202810854116779627965,23417165467027871878199361743218429208247375294,22123733202348796325721523968755524794784814528,22123733202348796325751747114245890524152468929,40242806535668758018520627474339267,329669071140206931710863664183571387844,25962752021863252519119547878774214,297766625527204496146905902017716164039,297766625527204497327623638917856630216,354247699230681711719838945666519897545,2069001871613459173593639282693170227156426,303083375320416154831348570729356727755,87584989752488668911518721575666569273920715700804988623394252,285803329829580036327895253007712359886,180786690877116401986188154424785016271,32454083870705731396463146419361233,22123733202348796325760210038209453855670146515,17841979199965359313391569678220470654631024085,110286814676648687275628708295302249854971149843438548144494042,1481023850745019897055898432343699773167067,34753566459996380427636555832741417969961038425321494710162915,168818069609390746951877333692490094954163965531621,2945652996169827547368880404364900391917030,138253991913213185178547718289151759848,11062487347334487942603347811156493484757685737,28558870808275177769400370908370410,6228819238102832830536411898198665575206750208203872376299,366309541181893057318065646,48371428931207311682346510148205066745253660826996117346593709173724419571,168829806045311986642802978378218903028,20609265639590651898085404767032821,20609265654098647177176492921984502,20609265654098647285262883978876407,1383075703790833864929293819167651246020088,20609265660144014235084579724989945,20609315163236851997049376003724794,20609265645636166547960479755933179,146161493823938812252222616162156327582207719249404,1383064405920707831359791469045854163572221,1436881192078430246597674869455072546332873485742151166,168829806045304732054867622475435775487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 176816429304388981106657094247653779488181011350097674441800971970499744217213721575361339399833525345101860769882399245239869241220348700346206099477004696332381253133487473296039875297941109669963295959506188723253242547280614693001475477991701422421320579280719783919013758499073330267999875988370939263464637160718134533325993912226914511876094893197447354715187462475315792576529716715431541232475976893311163518878510350554035383264824093523336892093494914147583613094619122940095171808236356364960146174518650024494337318876579286091663497627489177737980240564440147907094501600427187339242290239386356262594294207200500546102457813050083181082889947238984867406764424863673262561973597693834514784703096526510119679625691013864581697372256193056954952640649929398677433054744693753165003918980784004556234798274140254396503001323732954274663590010402609291957129668415805474789230740659255750738068854126901967322279494776983052238626485048830454330925941709394569878404411222550557146355443496478223496603334587374549022576467450554876686130703598954233255219103249182814503652923992293583461815760283257333813736131644100216702090241064717456880294905378824772774044508956254010200250554244587403364756321119409971481657617518831689463907350339084672806349485959148748020505444400541187811711888547734215089883241944652983540891284725924195682461085793284018045560875108505370622490777185990556542182811273206643950179273534589957475156194621852517825558343028128905720241789007164867800526726009186910609995486403607663463417141295258798052047294460137097373719826917424662187587263683206609209667462443567815085170927487238652966524204413226676738152802557318942977670621226231742934296903717677816543401807699514468429534909495713582938614473404423334233223171756748374290349445521096589334065179468776988187797535484316560546327081613029918276732321638606238735226829609829909687971588777634226883056255211924156478810283749526432766398446553639086082103929030507274646023079195830014169565386145243441895257167801913517773839589493316946107722608927651107123868219278505254750401991006020073217080197947000675216201188874120782002048734820346263623318951688135684421301505129860058318299650692189185449891531851507368882345836853771368192552545179622520882944979256428428337744705713001930895066107386310210944850717672891421802543002707077810417480901976573932271784080154023962441606452308506543050401288823596955082556632469037631458460347165493977492264020307288168219447473932697710530658914771969060829155132727970179775695682243181232780211807394781771430660621408065870344740184401524214981240732341116652482434263903096201568377862404155629222646592416132953325275915411254418429299867926343994274618817974373496431734843483327474763208194942844321531599678563888988662003535621085888976128426627237535865272316336305971916530121757003401030662284139623955307344329595115247097271545404873498138849281801067169271963967203868731127853875578061924765990230547553075724115771170805743438044270845551046641229147435176097239781577036783693174229590919311512901166933515510554499301847937943729261926975994917326825003040183022351788912526289566828706109429872310709197142787682625849463585977348606298014105413281299434465963455996619725987388686963579363091384237943832586104698120406003396637233941096505516863577986465121277187931681192446837824841558895778086679337369256823429273760396714546292262355871485054425538674832345371202176705313868615453707592055285324497024715338182482631655592072685151025307639769258052685506125523773473629518281622970355380352169921169086584252399838997623302022671051198296328150319139115562454086512215536737864781513961531585457746644263118846128124951419499639815248867367154662626372303835712195380935503310527580609437222376435209950906345397491689654834471078185322908160940093141874568292624521265261310521370576599634392597727754197854859471287292984566319115977172486004970065398333087324319381334269202543842720555360554352704505099000542927056613405402289027455565969478504668248070262336184427046097286703157047633136140859245182909988095892609898616357154492472139260807611402898308258175292207548645)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20609434005480475819603176643237376,168832483491746767561028375376466155009,168832483372904524527501631934532294146,168832483432325647298643600667748734467,1383070388177113129760088720085810015507972,1370957967805201417163056900149885376535218642663904774,168831509886574236076400662001811330567,168831104238376118413894083522633012744,175391526543324977234647383016854842881073394095625,108676468422172841688398907815202326642489964501281325214733834,27388461776430035869109761324547860281962505685967030539744948534565246494,40323946049792628973314624213423672,168831104238376111624879770450149119546,269415041646639487052476478322663701749358368716330560,11329932899673703423316431524255264198911104588,250580086233344034088602616209319663189,329669314529127012709926804134576002646,298432294398601917043420621467550094937,168830211743020449517901954486183040603,17971703118293585849656297117527537207591327932187401262053686968690772102476491495005,16815703876996580739945405455302284090326226527,1481023850745009956058883831352976476477024,766335836433770512539970385280456960091512048845461092,13462141313365143617471599815054015888952075427297774671463,1640342681017776440533565915322139293612953625637623401,168829806045311983838897879174367057515,1383053771122908542917751762244712368838255,2765985240126282314206768085022545616967280,11330047279750124542545110064304807211750037105,903433028235837345843570148666718413883274559991210293132319430258,573444107652835457136841501065036706947925862475815576239979256111155540633727943313892223571736082093732,5546274849882225553863759468199,3424197929551460485819518158792373226068342505422883774206459030640297,92814810314126979823319069225198281389226095842992,1666142772828292549905123092986169907058353,43243523477422841977710371722761909,20445897042735962354718315838478011,2373971310124390039708249346681830655825597,1383053106914905528616403717160152161752766,168831104119526621087579889357268850377,1383064404947162073904825932002352805877450,2384861677528170867729588498985098323629771,1137491850117456723100088906381688547413559901971453646,51026217428439573146002503855925077927526420495823320274835151,24989711411647997950219589423765202,886073374391272427328570684649744656301828423364941524,249914984625687902164637499789562123989,19472895988577214853231109479110359,16227710442316818661999646230484697,330333765663494901086467631443662640903,20121933105565474863714454917912328,26505038244037629411324948559545402427540708038050593918657091619359135500,2357306247030429951114795390889,2357312293725581489278889858988,69453588596502865276386560200961388113509497272521128917190287060547163868085493243116420953821779942,760336734777601525342661610182426890337680450474514409,5051644133873924429235392873572584734451756829772009969644,1034931657922629074688225878782834926753591440718413178184765760892121403710980029792206821363,487104102533516025098789473090244214162340203759908027097378035708,760346601385660606321988053728714660835108906487814143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 783553561390868514903680772253599632266613321622481380217295629971245218452546401306458700528482427694335543592238265980975697595926265682903252881077377209494326632479429769135119362252524547218521394916820162338502159427920704009548559255411536295748903662790002235252257851870917009057533674988968451194503852133704610637373242186622105092828383679274233215532377426439299030463797734881205213568627024375941140870177623081300876764607262511754710964422253290055141314743266595809824460224590343648526972763418151169753093593625729495401363863771472228140540725028304485644950698462652726308928267138285450495570172887618332108015054287315016481156131574194522650081693258852076986033526495660474901321049738362462037916568151567820162725585228261332327515489659610476380391611467790498011541908271189454705082398555638490791504484300956561484694157921266256079136091330820959105605798576452665300963906120707234802421204874022406878502427109121018181545216066924580315290926425015141157213317903473427057694027019622532069548750139768284410533243651304960761290070291149877453906646696635067661388450614422460207588089812313123800294437305225415822289381263181791503368276229094308273972655964716686529123876474829900300778650168462044613522592987834587966692417022470388418873188081369214357614698897513126950974146586289743742189381224563491624843520263105725548140245773408729842873842431567581239645635582326391295131115482780330711514282657929972742034415330945889066424407961319999944925269041570054601562661101096054261343858493255086395221860458680351577891480849120224699256218516443625256719413575595649642013341836488131766393541321978440011506153541016803851885818189380165182315766980683260633412403061119321744832179072201378002276436647018799975343668979236982985741320159093574609906839741816690762078009207818083657694495657760154064236377612506663021367150016098437693022860419420692046397492286177177329376711965737721310021816503324007789445992650871361594018061299242241276052115976802764488308952085617487878749361581194171637533131889004113926312007936632547402626488428989525500017835941616843396036542731177027814022601717952504071034159518494946127574954751669239062303527454269922050176557226680136420315663900537762866578953864706505328057952901542936922525526306065794658735088172175722329152217574798662001043378375578242304098435080619119684143370754729153229749597076192387477986436237610203533354829627241133876059248069775649591527287166809632797124941395495445766994977054422053458244575563695377683698165971909576945572624014192025317649520522031019185809422926295690910757295462696457534054881718762286897575115943745992630721266396966210964729914704452100529791099562409206603862084620812130002996926848160689680551401654966671330708617957233746956442416742101520235843741135455700082079171914658572178015690308104362143436763626864135933588729165870512006454486398863020529395842996749874632274536251631816789625544860408173538509301878718723743098074157608220602077936405514116210396923343857759494755658)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1524633828094221989609609172778783705667589,2015865205591943638106827291766257961483545649517189783546444962555668339464706060,204720584246881338859006714030102190093,13069553010992042246355860416995210182237063697913593567249,2941563158437869562961677031446,249914984625692740376979460877364008986,417992911322199766335390400243209622322795715994004351575130216475,38944762012252443229196140943808540,1383058424394796122671637311369066266925086,170161792686515289028049539732460673060,2297891170954439507351533885480,186112527843532962585993213375943022635,289791419692923541869961864077250271277,11419364614029941524348978829660056709243476020,28051029438889180449871505870765808753765136658756285546272135576509585471,890309567208078544547871407733246508538740240399783704238105204809,44715231907040337172558,1436808116996716155927594369992978168182640068677474384,1383072380638922391923341421074865231534162,20609027921241969256234967634843737,38944762012251705233330202360158298,319035490691580148381606974190956976224,1607519175187752042356017750890372275400455142766647440,119640661855513133598888466599236901036,9318476884964324851664389384741522082584856382547819960508,90620818269336046545770286915793490346569558956224,1383064406164284941300042011562697703168210,1383048451938830025917560530346287747864795,915002580665220243423894034934439027380830796692867135428943550802,225985959915726991514698427029684623700,20608176147160494840818770196863318,38944762012252443265240331392653670,1383057094598892861599962754032504921299306,11770930725506812855899134660351713696553201070759673764206,290171713678017475651082607,904041075565377921906117698301859367216473538402982256,36347989615260735199092076455139700,8478221264221176669031314544262279234678420873643680800219139571902659655685549002451510381091189,2373951369919640836139287036107546890475894,22123733202348796325780764285900096576139172215,11419364603395549403012741742581657122290014585,11419364603395549204921783717987364442459478394,418008781625566133308227199931974754653966838114299005131209611649,11419364603395549521834433775044714818783549827,3054543357803506748607534717844482313623941,12971802582564978931135373705636804129161388367389802109321,17201266187924727652883608269265292,20122250090754181502035651380156814,2783106833409340887774589131152,11419364603395549333665129952027683773618788754,568963797782527026916946222757333735228103367477158723208649376638618063125263716624429494794504733038999,231612230299509835773667613547837065992846525145301339691887232696343513536921,421300192867131270303997275433830873013789851953691638092791191962,186112527843532957272772423213578983846,14605058252898962407063339382905256,67342073884722780771451691294600699326874558665085720217179974988639715694041114386555817087337782538509133912535,8220468003506198824640099034985444167880910540170721307274063709564543979453867816952178198129231021146741210,1043088755042656464662049462268441169137078107551556292110768287401307909071728881348054129151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3458046904028189682733161368472960521249859942672082202359570085174132725109216714632700361088878786621175106454014555872460167380616057776999809924354376621362156692722759315269403709058737196500510252804968919674861413644166843121750739772557601648082503887418366406931458201421844377853088497828578796184416877248691819824168670154354140210550839871719988961582343088056265528757631758626388648360050095493101081337112534635107627258294718873566377511484648567427270966497109270305012277547764671475924390383727263808925594237839721128447462776375823367374611279973947720781696714594140156116347793490422163198700992962466620827765005538293235320578384543591533840599716884533089670069605598947136289777772166146283743371452003430167002637382588060167155258451610575307207091427965040973641783094799914943240271243887947012092488391567228849064556948871946023632405860214115135737296727082218617566697380755037527810976346706407425948244794303643109678765587548799072078277728253599398068463533194768048227646979811022681448370145422341070651120779396547475851718030512475594923938237421543625270179078460703437345556462144127860513486496325401731297142736617346356741883581751334608674152976263326693941707728194566532318071230972741599607227163475920389956940735174323426489203022223587322809113347824385666568467538388910853449413440620094367866453281710719107455426247165737742407561487377238388804949599467687637738597925092628251805774044834866373320019317637635100932582868113607397497027753859885418802243186879837492251326359067399650510652312814272795712101795412003239949716246557127788114534861342187548563115907643782424077654927461892838591453222251122759581019631454700202782293404279121617143577108886451456566085339285543532146338233004081367722792473232842261838711565446516553840801889207069139579699947398725759518338201344197557125272490741809584895994485893769115511940574872204461529902729816629704756074070129771637188924670861889421574603600170704987337796001006629160230085779965649028052809494803256849287294675512136341471337280716844700954771110111683159338429169539440847838823166053670356593385238288515565152937025370274728649663181038633817986840875789270635456628979339644661457889542841813938590471201302750691526965827840131602246148015492374816692467982303658779239792433708733927320456732904542296876369576151506391545303236283168793958553967563699915901826677717794404218041682384390380861481968822678399490998952963206715149287396809723789525210934049728861219498858714105470868774325979762061424924120498426688315164604303482024257586912405070929031424455175272519135467283587191513417163723235556603321098273785607006754450262975518472806398084946793759078142987745068820714561091959565892731526974408365886556289106622831950859341891866428003572879851832416541437851051312994556047348520365089214324410373840919103463610302740293271307395425722360304965757103996724628985524089306785049454553732928353521709195568446940957235450862726010786295017596567317782969060640199064148437514600972244254994991880946490917894487904755671673675444313855631053)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11419364616688397515918810575467679625897187850,43161977915334437496500294198073870,69453588596499881215447536957682340726086836850239101954180832105218378959467793517882115798333495845,20608710974741989177705341043087911,45600675622578395650603,1383057094192898005207434021762363069700653,11419364608712461544618399750821120316046449272,20446451664059604868956127637314206,1383075042016412842805326758463970214714039,30507200271690417744706725779118778,37930559479656249563836,37970849813664483375029323817425611,4753999269073784573876480514788,310731423478581585656683237,8478221264221176906182560663779572734534755184269751155140021408553556052245486693003222696696550,2983764625646537625490406682335682154568423,1034939119167624105106361638703891508139455673052207128933000436023271465308490107475653139176,108163253709872122476632163653090489304813134191337,108163253709872121097180694791625973284947055876843,289791500822561956476607513468725762796,6147285844874405670270692457090279680654142818180142265899003676662511,329669071140211768447159828212205755120,22068687843956943137421666868927218,7258416750035660559376935191198628066203885621645651581699,107677697782156332955455546982673157297491663838976164132887304,3479275619725654016804185228305548730739825417,168828669596456981829368571593855605515,555406625929409567760572181243700776639244,47488005385650867809735789113038064164942975392529023827896601538487130894,117294695086869232311560892440361669062061644159765,28234342353514140914921465812196118,47371563053654512605977,350926332983410195683655685715863608091,117293223019939310667490138593108784160217434790689,51428246199600985144530917411356277988066764393906338824362786,108163253709872121097180705671958349816611776011044,175391526543324977153517745811174196972695677442860,3016268536164266604342102009509224348615480805237666945838,1685199085051895914015898220603048354278323534860921597487499572255538,14274088619337943634302816026735542658883164979,1350395301040488007129739369996703039527735,11330128961475728639852222330220116952561883961,11330014615965239826388342536995014070739835707,69127888258815198368348548475975211837,2052663663998853135124851237197812475206465,2706095543547919841230939684637660863142724,22123733202348796325780761629568949961963739977,20609315177740862779378760917064524,2613537410436457623045997459074171646909261,374189365104777905589210038617256006048644514963364686,310731423766882330552965969,170161792617179764134004068085670484819,3424301612812163535502388789992385254108296807989143373812987697961813,168829156215831155805727902145819056983,96422511390956380576578630703610777637170887360361627425086304,17841979199966738517244617991701190673005288289,59747663663664798018727646931464782674150501615252645571014017813446007653,24621405751618486074931022498574361195305704294,1132574708316795968929658889488231364565864,760352082016800585908032801917890712664769525159861097,25962722379003040868005932969007978,6228582750326807577542137670481240178711896841338178607989,229802316351007455877764813543871520802156401495253105958462111264313826188173,159517501897453097896885473851262933902,48212383706482122600073030896266827188018997224307391591455631,28272977333118193023095007009028363094648903526252999043810603562757626776,3451291181372629196250819637957930653602182767072525781498427370675100,231612230515202575557664745296848855417284081977112819561882496669355239119775,51428246220550514320217582858998712696394037063646842064772003,8478221264221541171450190420503949426623494265190148978275336280589944683481268182575199880846261,28272977331483134543945438640058018445525195432050873993659011462068280249,38633489352895443393730679982124607089019487457163148131033915031756695203262465817507602381315295076388427635658,69453588596499881215506822507371846618143705194563550163001706340690500306633529303198772338425437139,388068877769407265973050325,1158998053954710170245861786391330300955456953046628045766290345006348980179922078865595311835060728464091011505903318022384668872905176069631789117497639925736438565141510214307166462319047842815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10747421370469109776422637204273502231814205520079785026676736749492081340989498498309078397704446122891915128316582496563682143674299194389412875728005348336272354925449185680898082251327166937949851661569191896110508547714809311798997715991862807908127986276240332075391076508246497256866116123771998521155340716920208944524836499460266191786586179561171413643232471451289481466363151661538055262088720989097046663428910853435117082872727733263150315972969539606437842196634115514455265268926857659195998459406778627043591251438632933172847057892356292916556242382712331880906109625120096263193060191520416488395429981349350651485962536519006335716533801988734521807491287106501824151405565377145306855462762269969124450070973331473596131528166011748131207670694045347378255638736966340202908571129896827106814893224754756482572370818257872203574365318164824174497992162746396982468039697773079674915228744470847715635414779313415817495575249181440264191147525450509175805073012482464109998995654995405805728041253389930029437783438701430790031638907901710964549930978919695813567237991948284418140137175243239410477442551250799307303062726072735342045207023510312350544570330944230752344645415029862252432637781791642489859827006974219063507172497337081066083547685946622528345684669910216521785801300374800604435942772301300635602749958320968580387067678148868587354346378343371185470071584030329015148543240765192473279402678403985401630012436182664775926574568510564127909514207340791786584895800138135959802446817805266777612389121290189065094952759287306741419500365587716181723342819137698692612189516004360134509458266072881630830274416604873588435948825860302449845344628086523952196273098960466667030684306760801819818435740623844597864973589626806565757839575961900436830118742160379843052270262229133168691621066709716448855441393208476373385252619793708480367744487432151270054876240081604344185486744149607861100056213352144886469257895566299238834090337457974163745880005637805459689916613139766778332833888257344901249151032154750399765204752065240638599934226669914059987273973910830881876649017860634496817682751576260738055093253609215781103986482105158775925889950802052290151604393861554867465069232692369469339304882802491487341743054959746250405778993233319602198325699706708911384859792238228860221729249548509546562363340824632119406256734512319146519860887635470888162251636030954013278559392540050914020785490921267239743075158436650016201643616879181139325596266437665327724824649438394557752325515517714159010328958554968488901746085202250922252000928502611300760232890998943499168166576810879576430862267893139190920205385650046392337121630331976393029304455735543761170027453462838289707254873129163312003348895372449224797917067039196431380056919293985112473422291601561697958046548836728958124868679917168860378547146820756866415967604163147595328065736492566825721186248572813670882908785476152810232346699838204725341687879629327932035600166781210009928788480164437484790423943811200531208226153265512512564559931400095466343550527553693691039395443665793999617770262069750291301)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [92814542819531436361364119618957052208803889060900,886073373097388156661811566509926753325909580106177576,1075147476746748111497299331460814912141510611894652524542480585691803881457604735563317238792104171379787,13266041750164110479654857827453427109430330003350095862860,51629113407233371107394007869910236587709098125143264450878563,310731423478434250561690724,164843743828624522414027886624747854953,310730538034714313382960234,229799776076907114195693400323945427423229651930330980429480553555894623902838,196739780002064971462006690025755417729,20771703216049016381285228809165955,1383053771528834055321135202607704186428572,1640341949598033443046360088516150662718200128985242811,170161792686515288584823278805165939909,307093281888534017439440070,1524633828094221989609609226821979234016461,20608918974058835328755709031881944,48371428931207311682346510148205066745253417457889123080862252245115477211,4660951427059893160537386259575101939682279178063483889701120403776578999275223636338929874681065333900549433,133742297399653932553023550355443696488937003883845,1897367390613584563132924333283786408360451187501601831833057131149168971356413260,487125598027205802635282524491643146654135810296772028572278824278,7131434151448769616774909686086321140593686820747928125041813917638028,11240517566731724056443596853365497761901354383,310731423983055112666357136,11419364616688397278210140384211701750831652263,863954377211463332788254256344975047902063689808661074510372183469,19473212983437327904354151263149486,126335341695266617926803196510030550813360068561068166290194567711989580350739211299691963,4716002118273369554898764646255445201296324152485735855839100956024987207429500221863720993812886837572771260,8478221264221176906203369042652180217102881783557730411446045538422697202939784194210839281114560,69453588596499881215617999197406660338506807889669986341377394967647879426821828206921443508203134415,568963797782527026918342649425155361493047770232176528108563619574974753200802600643355594301246185512407,421300193038651024932961381586661456738547701058657932311819754980,4660951431434661661452301051802562918013319551953968266948755928747347150426177684865925801840444465423162864,418007978352736351905553444455990738223762393069843256200215174655]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1799754939859803479841518690839761411822054863968347947405690409267352823138801327868360771450956305545874077368067781834498280489342278259761213441076985749376446770450211073285477779676829014790485899583687240051696682105186498007592120603627118143296426306739353438127096558205982510319865609344865594662047357001982258456917299943879400612395643139236586162929867879060949052122102440988078585445393320875738380155256430156050841277637174783912575905687420570275200745155228868539737385861760514905766940080610460286450047330061078424801311181046852110573369334012405539867179607544731223263034302159695578527934797958647648845416136665021463315613830371504517224148273416161615782261776887511139327991311943096717762487121023807032417286912665821459478337745264616489705006516558442156695807010140555381748568821584936795193778562511518485446105475573743275899734744788564490122615267610455919130010368694579401695714676647744863127869187482273768991486085917750819419938012316550298833687738140913969937574204498426850264461603009564326415665938647562155582657605647087066742584997089083721216418777727403864561598123362755229038772407300861933218999834441671343587469083766927535253584830742415151079886550498966119069678378479110456808271812874059657100686037778797552179931772809245038098488595625124068494135209909464961689231901933453235653421237677880150664128859498090110507101064069003427615765012408051394569817107311209340218716045876781989044732111009493759684627587249144757332222746797119485105631163646138759962889467065942902233712505519166699190278244497745022338524139315101214282063993350157226895192031828207368129184568288004812424654055210084581205530123138947604515134961875564750644408989842577409575656951121706536479466662039677671659680317280831856448789712270926992556943608002999008425799461524089551125609142798146829597144194902512669532198085783431760852909875172479493568059992631262413256418720630057902803236066281538892403714411858852168081319337029056081019878098605468094312293627181843881259065780026711351293353933117938261946006141233136077716582812946469134219303556004422390872672835227372759232451045769824805679220855172880301430962481480215898799960325112618427388994836009574919508336448731192064722884317405622461513934013420719131713706087963173520356865048315977648710602527127420338590158871587237256089047256717479811511732903559398724249981789808548087164966653571914312398198776602592474162479069304565791069034625307306711369938015432555572993885844162216799914584149544889570174784576747075038159900240336545214323986458475793011247498942536654225081105446243678393778736874645716862467539204855920672411838054370260866354326538879307671097749169927099112868455948216813241422033494595364094874655822122294166779677690812243302220820892370689100723248257279767887059592276416816215119981257230962873940439876954888506200849117687394837942583371440978297206683207536758102833034179345787813460112833437482225586668804)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11330156178748170341701624754972595948974644819,1034939119167668600030540822815423513844997205730847799849858320447212159432140944106177273485,69453588596499881215595772546015116405410845694168066508714885322140133090737983704385498507544469147,146525977127231042538583808618966706179886974869152,6228684525283129231794944578135358731617441983559945952931,2052652361666616801837239256099342342266600,4660951431434761785844610148004689594373823873132018131441179503679838496917465390039178258746745487146196779,205712778838913311648423129355998101982504283548446366685403914088,467949933300265195110252917098700480640665974192277058238438882512673790384759064869103343597264038105937752686174068,5392407333373128402999668197556296151407946487435883495159786832928632,1034939119167624134056924168173890977702077063031351368230858066942447397090587747976717901757,6228786307182565075837335612246707008900608787007746219990,32535490875400790880889002970849241,84326733843343142675548424918503122103037288312215455641656058732252378143306372935029886214951956346610814918633,16020937708525993242096719168057451028587269807518254346460882698290450260765327738827919956484079,16020937708525993242096719168057451028587269807518254391122271433777844961798009822570177047404543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17771051615954694235483292575150321711684992360052580905214541913125598663082274529129005186087808234428319419251892607856380724020800714183999693154319475345244501121680822839331337926852841782078721204825695857808842060770827439698193152811902840298083501261940848876974063858926065583026286738962517955789674163232287694181581251027112856147446663773786513520080639543859919398547383019003818312316890084293451052890951659462941476520254473279911407002563945556628017673072214633842000702671832192930030248931228613904663697470239640052009229101503196543396426408538052731238896733997217052041523126914168871781084930047740900651477548990228328219643888990374737025416396944294785551008300490574233519938776695505364351694795260693493620189602530904735436729542246432574609888798922921622645853835604951985643638026880502390087870877037775675873141958465579157586358380171565319038370411051525450995829591037353307797631200421566682748728502324323901026222150990110407913197397822397973036640376064289641234127723824344440529377530533720791388311059813131444854553730969220871072437222306395699825563426728171352912016582609448035388374351429656536870166249842147470367438637692738703659672141420547828515049614224523993290542080770899227364839482035404740011057735500895751563786860245927022413501124615717521046302428564084989991916609392417020459283524283835825291219942336991911012987863446170026740765295353947495608631122890517155161405837638635281260275851033598742952695404239762158429781096953441003500958413773995067781842511925814119575718055402864411533989029520758985425991278756594835599005160674197029294854345779045642542994760087045132931402729726851659479962977917406993015958074090490971180283385643784613943019969220310317686594621915910197309523452863198034647011470128986045504263696147450142105320568697198822591844004798562299898298486413822673341525653945322639597421513274680044000584699051793634169126300937497321144748894829203882756997163526809666328322612631142955785015382919665854486075295120111130057448100169866084216963119133629202367071387677827261468975213683681616980051573477823382720982140489425679225758276813104787605436606605210277161622375196446146034535828174234195821538559960923575133170669738787174410268787486994999033403462564567835449630657726423221681649137869842846504985862578625664616769001521096589744929382950538748991613541141376803500044820269686759536645286130840004895819062807045218799690120555911024632659014831199091584810026398541516880880762475500325067387237147033077561702271646889461553294238985891615696313425515519651294388731635762672193074764676841145941116462119709559102338364299321330462806938190330949992627728376484664300210441797003654360562122548860678336853094317878401888091890118966512272074987159697989219061640611806378023540198469396152264985839231849100453284382943704536815767133901)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [92003431811155640664715240888371428089943876652014022062121117,92814542933886252825460944646397154398692737753246,15421794640535475821142968323978320762304810335614857942918533438507350779600096567554,15745268107467110829151690978215162738039169290,18174940631905824673532203854995756,310731423982984743922180428,15745268107465163945610707646364434383354569058,249914984625687902164655577959209673059,38182514126311107391882439206325224496185454679446822806008835401732445284100100247025162240977810288805937258852,353584464723875827563219733036420637030,38182514126311107391882439206325224493470252371763862565141001666974892913360865615206780733288245989077841715689,1644360048722908096411079514261070505353708,13470597519138063452615734194907013696469639662,886073373097388156661730417064471518078129392715047407,101483900609480189762268162745904118930004474149199305851683611812646002832453715482988901687706396164183197475477088649415203216683046190722300686475775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 63844897852157841837807042212426017835434075238022663989078943842440592475154142248408723256695927300365079684379639664412326166450887820815891678647906452680338805850333716977042722868277577654796991692860232838321111077831729955570085883445553277403862673011561604054317839091081020795712817068671024583358289938373099221465683903389769808971160817062925863116605203523344961829193460373289921751654044974038754098333453217567612543096052286184523706890323390764987435153265291277303542496769071552115589293736603424599261431980699481010982082901060056529954976802104976362598213030766476764598219656756238023195733717886896281678104902893037789161503888381370205251265132757566089825810911354456105608138697885340753834793100682450564688436397795058118992807939552403224056137293936692011726224651254966371093259677270386950902830071725566426449180532223747291929976739787851255193684149130701659285251868646713014097006709995631656148513052769179431409237708193193595935064559715413482821548148524278832744594427295594182503018092180476688242174525891381223109669390219539273848202548312559412013002775461921397051239904011291868251051973020122280063016242448365705750498857103410036361046113598287464688613179821115251345763413090851783536461785816273558876053666013995344186457740602684922037336748838543109050490909335017738404192493485497519854336664925532995274537653346943001827071074798831392813690676142833678889328431517199016783910653651830894552659921859172874098093402306146416858057557903186496465658931403529510889982041589626306834104369699734275226560130153083112760812632856844598156908847011071119719592501761135824816898665563667849706695493123474016404198421443634411588353653549685376493331786576070812919117066639234511400528015851193926753484705118236902713395416720868727075800947074128531393151442722374713888580915593710644899695436621603984313743117568598456377101778978014493004046719071254941942541117529418492659687100334989150309099030810514832566981462808751183364369048232391906644159435295212265384179495043845519791878698297431540177426351651296328710687487253393197515915064822174612847887162473709998904930046765419834952610396754495534910208920050020015696084560729932262751179441332950774019207549203146938624912074707638119289667220679489497794983902592930881847184360425771838416248853116600301762887572257294072549329109462207087273170449832860258497450626148473553660341586001549116248712878709058089122516789508724354029139148599365388774247848317739957215936099234766400573319149059013041313459198609681723449239656340132118686835172307592114875794733674134324233741280552921404706340926848794949792976551860792713733854820905305437445827384787622324139766293243180693127208380900988802921045638740962043183856419335049515734977771501766358054364486002525414225171733512770638855676817192560827976185086239530288806031573138973374167118485996243236847058)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [180786690877116401986188172019386982943,5796875657428084449430638319462654316847371365659859237245461354258995,22123722312648440610230779381825885501825360466,73524821064174516113362475346274931413321849449878716512936582,1524633828094221989609609172778783705965197,212690515951475500046591039888205816462,49819321750746959640498562318226617722167865507627547026891426,69453588596499880426297585040669411557112305547508994339523976981736568396363140064327604889553314648,12177252340817508617384373940791677836912239450,4549711394572603867728902718473438359848067931,15577920661409089415911617509565277,107066489577450831630405440836474270603173593462468647604822879,69453588596499879758371751803691467322729643207822384291177327570292358593509803122491390498103731040,15745447795833896615122596949985650812838323042,18418537597247869988723923753771877,25962722379003040958084526076076902,20608829785552950962052494952801134,19473014841702500154664995919537008,20609424076561650341240891413373812,30507200271690417996972085445174139,22123722312648440857828461301790004129223287678,69453655358327413511335225153004168506781007909500725414713605438360305867157681922473460235046593468,3451291182378412311356311745044050002452872318750423429282372668826561,568964071289077573609763911156918338866500332351275431538702310538572861147705529803714269663599922357186,20446709237797241313526066235581381,6228816243849122718917925965045585207144444334385402061786,13247584645229734153758707199827817894684763104,4660951431434928659823336306293478629602163158281495052692131007822159542023920852367211750446682217610585077,433462954232017325351359849328578907779217716070306273393771992280922978160858571817660567045720582997989173693096959]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9387252250648640809639750387213195351264162234124769854395555975406681469883486163806725612079002801169437038965787980630342118181733209101102187362002542953697592922637428197545784364778900544424529548110541170878184621475413406512411290712156864452469773801917166307970687397115630317137898881536476999364662663395040307768445829071538402328831637924656198534417278382254555942573625355443561576327539568806442559171550712647471030897837622034850996330989275032483913357502385922252946325386367366209985766245120099891033502457538117137658651581899736016030254456235881601596319242347637958832063323259313092933743449943923194953830310226000727568465590310779076863591699738436400947617339364278489133627906292468112663135547997901007632497181711445576086766228680118636281469821082546352874175764119979503059096594479623056536965965454172960269633741407626648089513341419697149000337803383740759058512054363515999990752147626223041212885862616323288038355276481177563511075456831321206603302653821304019169630690716988265148820058572694439280179224330113562615324375515997108855214476072263071063284224860140075192404073926185891666902670635443925360233600246384518778560645221135117941386076755982805010316385833229001666424408729075797364114275062433014142568194529236393164020427295065278731975188133791261934549271007952827720831367278128255802792014467761998288248963334962551596468866746165109740338545057032622884042036592312892682456386015491312780246437202672744195790327194544196126759669333588564541439587406320342659065647263032372350087372608032075342152216857605617732779177870211193436726287379675694928033226942216978486802035525327481263345939555363835011301434824553134250955155957442880286893224592976372200814565444205434123686250388189169530557881374635421837896143677206026078512329358062404630299243869390526424457222114789986302526025483304018572221066488733097783066099710602108327572886584802222209577858042024988655470147149494037933213993329233013534206952613075909092011370110814699587869460313859608348204694419651603595064015535298887213781095740401610505590874286825992186568433812639042023016997370573024263533853932252031460245474585161078061807595538835074526611924028393437244044362761213560244160092646882142775239768524145470697141689872120883307210749672663343279055199647913935300146794532764899313164044876315845916597074021526679165395642691152103368713990452919233881543187737792219678957945423814186891743568626520084817244867759064792717274697564212542919111131613109489582455540597172904633977694644482622423112526234227500891762346841691411561488546669249899922258761191851471945262181188410761321084531510569786398094278607452865492295089939480122082320662422181799220611124968934564376157908074419108587820874008011794579981583088257319090129055540221196822933988002814590774338161054339212963828780060143795623892485155010048682304994071221737849897956679534921381)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25111423198109535113332885581654124277511383157483258131883034,3746884566095299774233286214715405658256155940,8478221264221176728316864233849056069669145899392380894919107369420364760711682635510973347243301,2373951369676212305604988639129995442791718,8438462922218652144573797151909159,1034939119167624134055488362277779874821137107454803607805178394400714876707255958111902606632,250574081778457597195904783995239507243,3169281252668854067275066942765,2700651025677343301479234992539514651944238,2700649695394573077031117925459952138593583,2700649695394573055267796841250012818449712,3486190284213278512100539934002,36348613582981044467807019185251635,3486193907448854429451112424756,36348465030176330096057848561673525,30830530399284352705286530546443574,2069001871613459173593639282677774916887863,3486190284213278512113425327416,4753999269073784573876213425465,25962752089563983933305315077924154,2896598495838287357994034758253653700912443,12132988455730055413624672505803320173254681916,886037200932087470627067274175925021106451420717098301,112692759038186976157081186305158918002445377819750362874651966,13203522181380874157370691610346478247218816319,760349891013496713359049757315645183597843117794272577,4549891071638355204385110300131858758770992450,110356576607101797107680383093341082296983585301828,107066489577462889866352630024235140246282740528980237018572102,413046755310814839438456815484394333870361783832884797891529516359,13462141313365143617471599815054015888952075427289453176136,421300193161427284101112273564947510065047890472463797517941679433,307089591692989752648967498,2060145019191591904061881328971,2060145019929749903983484872012,250569294921735001846295281856107619661,4415972265571236923769334239126186433024468303,4549891071638355204385111628441567045143864656,13266041750164333563330758424820105870185798170114418222417,16227829309955263880487703503971679,11196324490950294882225766679309226676273096060,69453588596499880061913766213961634653895566148997213454053396172190051215128052817693838740474144186,38182514126311107224906583812092054845381476316895756949060768999905454355533388309900228811991801297933189621190,171958756391323399883187176485501107193467044447711973962522100682919510063235332255429242088335462115150811399146870805945755135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2628379025461853844900097353237517895226110165672528992399812137221175949319949257790850963708877634559770088159990086190778177211647874351620616673629154834116291818142905817569646158395963340845348104734076663211868936217712083835691609131379437865302983884805759281434420192481862484093352479923043565716574283310753484797624698655698014655671183373696786022221367790860581836816479665030883553849976809407037849163653537968031953123460767421029995548382870129488093345176112661909183151154463065355271642912425009413382000193810211088862115431094685352051946816600187328499809929599675951642088210293704063836629865176900260126939324826819149266366689088593505639020247706493302835204796224526614298638318483562327979887374394629940772432175566882691051656712421165089200050711759088342935649279813487844549948811290884725633063541630049588071318072357864109251524999511699722334817725975694558690157992146499195320559620568968462732263677845712283217810263183524375039256245396425583310401253760716195672545940708822880563248149102062915559163619749691478617826473756201654002096233537127925665357720958431320668440714412081963636453765172254000068806309170474507974885644512060189116863773976667030214038971845624989181681782789869375001634220222046226783838579469418612409150959102893362075453955306628339808012030061673681436077862459479653374945293033233511283211404162464429392014836027842226812317497168636053898984817147019953199411159556602421191899105389202930805358346902733446895677917863658985781045881540638261526976351383973092254613218772372356158521305794241031485200270798716260344315728501612335442913587454350605000306490690239883951308748895210966663246868171105161023715446610852330760725452468618931877519465325649053886658878499659062112552227849996481590886162052678961267190725287272433328771192541855566838882265579099516818229594453531999385409181722140689002471703704224414375874452003490576968051641538651090541521025083579676749800381999580221137153748764189553338209939609387220140137296417056199769298156249875138278638806628425806991442776272809163182710677469870269233491894811174694978796136452964646566318257920195357631974960708728072845830156619022104242505324298126995855240616318555477678856993314337843867361370559346737140606339787789297022776989953335884343582794985542457823483017335195358253257195560705663964139964941813814916845744871891294921496555072660075689054181288221238259531291606519488334150848742504208943048974717570787962062547396647414679603838922146021858322242231514237818736159032278403173283915007555198300892136349294256665345536348828062968020450125691600269746865535523477055464953731812118592267685425233880700162033709012041727375998580987870295918240748796360144022503290689630674469485166845696947284963488665724799362847008305832552432595770972520108605690299658951049251476551010049922996020789546199060178265149817733478780234848772976239741196188158686930886558712842731371103906391666251151560971809910503370788712)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [353583328512741591940685719152500287028,12533438077971378964404104006638171305441076791,26611719850481367213785215750383160,2874788522477691342063081152862347763983937,3763488853012987520906568312393,87584989752468207665572292096481503889490559432551143598990937,4753995642296361760984998618716,26936278010966315509361283783075422,32291636445128713828308099138692708,200727544861498903604052904536343160422,23951844287359135757048845456521149511834379894,20609434019986847785215778357651064,1640341950177918161729148370455958586656541462346737273,3228691499240032483407235753596,348932491227475346269392866984326145662,20892646864586795759316194190902671780450075600534528195667587,3169277634155644667994081371782,3486193907448908474843516642957,1524633828094222029504603941919315500115598,348266497956345952484279488070262597263,9078979841783035474274901251446459884308738590116709595174669550091492866525109378755642272097939,2836696833206067131588254175590019330320024,26611551471291883068604057329116825,3288099321908715335158465963675,28558870808275177769406969051883164,212697087759231280634977676483300468383,1383067728422789796937800692584032127329953,40242806535669791162333526314460834,3169243775968500065764688537257,16950243382032016258489582540312572082906769073,3248480403915251002112605726386,2341268976410901087159471533793017685518003,760289800081319089916120112205655071759705444489092550627762251445,14987908427791193491983169240438849715256567481,307089591692813817902048956,1306767374813719508593625189300690286421703,25962752060549764190503218990458570,290370052970161854091564477485846026588871671232440012,307089591692884193088677581,92814275324939882773936449794468342029440641869519,2499202532879194306150363759719572530669264,27098319412768532356438579984410327,27586176753566502289896292148356826,340967589768467038818284675020812658395,40242836246230291163457577316525791,26611551472500956498200073198610148,26611521761939866039092088924284651,2700651024622568861949056900735418999678703,26936109645075900823669787071522546,252563705030939839641123597313348871923,7563168473163107456599300376173045422169249273789219735754032166741748,28558900489821163023974111424325365,3268310416200443119517873317623,26611551483380846044780974320133881,2177973983284185192088931761632634967271163,25962682735907564281258820534019838,28558900518836120690615352608958207,25963197756440607335449089484531457,92003431796186574939894424651766870797549432700659247925864194,22123722304672342409354430502574941536594044675,186099059659935638877296115249930479364,249914984595977341221752381781044897541,310731423766811961808791302,168822178997538773736023403052206434057,353595011656118440685056017081438381834,3367464108536527704703445378829,348267877170094058631378020885573543695,20608176126606247060095259744937744,20608176068576627000864955311597329,20608176126606247060095260282726162,168825992140099338964572189810940454675,168822178353788191757392843647003928340,20608176079457697319223757910583061,168822178997576250436449470955131250454,904025729798185958063195223912990442339564100262504216,904025729798185958063195223920245325602982363512743705,110354703344505121833886135732894525798798104766234,168822178997576250731579361735975511836,20608176147160494840818770196866845,168822178829154749138913592540132058910,168822178829169257429340588807640196895,168822178997576249255731729652649600800,168822178829158375473578510065982809889,168822178343874999741332910642953463586,168822178324069168038586445271788693283,168822178353779728981435571869367576356,20608176067367701181245925137557285,1383022527611693783589144779285969972242214,48371213208849247675698572812002266418791950628971665615320620207471601447,20608176126605804284194292234757929,168822178829178928835897505841037223722,168822178829178930164063079147588331307,14273859949587210504378540311079672470693259052,168822178353778520055615952842146424621,168822178997538775506874796533869225774,904025729798185958063194807965137242451791734156568367,168822178829158375916372436424165861170,9244773427179493957848658709091151215873958302881727751988,168822178829178928393211685665925539637,168822178819306840592978487195377870647,1383022527611862201464255134116461133702968,168822178997572624101712484836636370745,168822178829158375768798483837442336570,168822178829154748991339639946965428028,1383022527611693805350990160007609935767358,354246563187936337726579473214343554880,22123722304672586105295729470437480784059574083,686091008889889014487266771321653187127109,220660853759869619860446327804526995270,307095643360067401065310026,1524633828094222029504603725726739492775756,11062503686205093290140650945922930095686756173,2983764625483357318853965476566567692904273,307102727774482833988265812,506618442399923464735015644513714764201400087763635661734215286526249351391062,194748527886597060954438363504550474099199276328792,168822178829178930164207203133099386715,220665883797433188340466011341791078236,116931460707018429831389771553808001900553793939296,212690516020800142246590349681066223458,168822178997575041953333699696477218661,212690515951475500046591039888205588326,5068930765726734584489718118753306010041921922706486672375298400724840,1125563074288344170289425494280732452117444099808372586,168832483372903315601682017305357592427,3424120581195049630320086401939529819936626903860734409295422172538733,980516218044207988565208049518,168830211346811929573527469523460073327,2177975978505551085985093275964985951397744,310731423478581585657079665,20609037850156662087422207643232114,307102136325647616044312435,126335341695266617926695356723361801125627088312353956030905565722743515223053705823758196,168825992140099338964572189804229568374,307099775862982121600984951,3763488853013401896058120710008,760324675292698253543304999163544086577595452420630404,11329900260484161721854398101632109012729145221,126335341695266614392866410974596131364679647589380753043579154787997005042540296322262918,1034939119167624112343367216046027352254534411546921495961805098806196870204062821717647665031,126335341695266613288452176008715484282760022086831408659999407145584137041821221129398152,1069691426925276478632840243081,2177975977126149143183106119928233918474122,1481077686832242582297137764856648096294795,180795615781165130086607510028566931340,265866208472098048201201292958958626701,2177975977045296819056729201299365636351886,265866208135380777286110816674767185807,180795615781165130381827477201077151632,760324676095552307933843865378310737504762158498555793,203386568948766180408340216904882956180,180795615781165130381827477201077708693,180795615781165133038158619416132888470,67798660243220823129543466655934424983,180795615781165130086607554010105554840,3169272790188116745079097403289,180795615781165130528878979239771383706,265866208145285504607391823870806206363,265866208145285501951060677256630773660,265866208145285504607427861463918192541,180795615781165125806224226411555858334,1481077684479304749297151660751038913456031,1481077684479304769848595464308952161068960,2177975978505689734060567851308713360500641,1481077684479304748087340397420874096977826,2177975977126485881012253902192330083411875,1481077684479304748087340397420866311563172,180795615781165130381305026650094970789,180795615781165133038194654805926061990,2177975979803763948694274758441337442805671,2177975976558271400560494183321110229559208,12132988410529731234207171807485343683348047785,1481077684479304748083651012548743569516458,30507200263227199137641373174114219,4575717769086439512511479326636,1481077684479304709397581990963047888725933,3486156429862948599618776082351,1108273906467655697543322906670710435096320479022959311743852812618547664617325800444431280048,329669314529125802308349581039601461170,30507200268063640159731261826705331,1481077684479304769848890612170148095993780,17841979226555030792507643574481931786946881461,99393441059059558270625152654517589495311090591670,99393441059059558270625152657026544856517703641015,13756440312278683612924949500141469481392127378320999851960,116931460707019759465103073186242461055262417758137,413071463209325571228008657693760857269184382082194313080043841468,11329464629925234794331211850185091446995003325,4460688102808745235149595802857950492928092094,760341120219373518709685990846736519116872301961750463,3479275611749555806009808925782865945187952576,107068475691693717194365046036112244927055769766431109209499585,41657524977319447509379147341180510025884494833602,110285932019071850749885490322448063737315348997152132089522115,658252848312149463256795434272008807544915342704485530182644934597,625581405164465841801781603115742724493404197393746274423006356147269143270101439995278747038683829977955277578807238,5796836161703098140902898480232904756458794688882501248876700632360903,19914431369344569509208987274240160542809092969829881406819091020178957199718310062025,307100366086899813547780042,168831509936067657213160416713872713675,181244044937473800445988390233830422494896011618253,13069882280004272184011145282525668649280854458539647805390,546330414350060317990332125799216692402529003939438540164006258639,3774810522093561772947655906302738305107420865418025618952012213364688,2177975977126178853743753803146270494697426,3288119874385482509203531802579,28558900523671823842948875721418708,20339662688789892706608560403633815681950427095,168822178442911411219633093709824010200,37159741609703309695206128017844187,318465352615289719601841574524179653301371328051321335528491700889001916901341,30830530399283614961624373072930782,351589486519064218131366043956168501216,11182284821114529262358108370695701348401233537849581119458,2765985240126113954361425273305159337650147,28558900489820129916229593095514084,310731423766882330552969189,201698556096961627192793495873887061242143727036390,2700649695394573077028165942005003567245287,8631775235681387348429593539800213840495254940630431836136,2177975977045296821475761612308741397948394,20771703161649568810587267012700139,20771703161649864030567636884465644,20771703161649864030550040403453933,20609434039329218375412041507612654,146161583097677734037574588371904719749265895204847,170161792300227222624510989049486321648,168827615366788454801174612262313207793,20771703161648830886778927568594930,170161792300232058770637412725340186611,170161792894450531034783500685308536820,20609434039329218357397642998130677,168831509936067656622810563159638616054,168831509936067656475236610569962203127,20608839757990892805670935092733944,168827615337079103079293005473261758457,168831509936067657213142402311336699898,170161792617151962825190186850931648507,168831509619151379788294368897938696188,170161792300233266368111272671420819453,275049862999808903520110040534294353507493279296099838560095613592390332716290658951112703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8287858996731635773015971966666097717086834385755092043092211607012217227557197393909867660151957332197219766343945029102668891393906519771695970706612147143503517079387422132816039019330595962784998567004126371216377387998967030259224836235347828662124689647879347900092190508444767561339255331562679490279468936562952103305991417733779918172225356083857203345331997635203933561814862353858629041025293587285476862569183128518570327738171035415999871372636017650705546340969936378824411686703830456441791651197466985845537027642665086050027466901277295188163268320757320404761888361118960236727006897346976969398302136866606845402612210347640552008845968417409282338052454456222203647377168112669095528876258762608106643154701553506490296135063213155485998262939153040655737300876767583682895253196809897166324648779337352909707710937247591661236658287488521262361180994649963279967340523971716980240728835348572692305004255439165171619469932019648843656487269133584656329288971028980494188384214179969668854902997227497326072561819639025838211888016694278572061010764718342914958004746933835962234898505486952311965890336411266687240319591954872126843616330004054258663947264051939080144063846260885961740571962630484495382976374714148826397465240065114145172186076276539369905059847067666633856367665692797549363641782654862510604488490773914597752356055733611525070299292707608874370158862213326782645116756018402901805412562112109061645942145390664587870379181084588209801883597220192606228923350441264644803436976400224252146907150119918750621804616133887422650639118508082473199675651178301074716958258929561288863671901023730946631989737085587998195000061826816222951382274275370536572800813373363222952331134585289302853675675761738793590460682202506455026171913064791040374426128858836331543316820825276156875875431360056810280609356220278875683864611533628406719237897454569795377452931715744695532376040996279765029087916125266663631526232995425406309664133370618806537034939910018081350401437091713012826673756717467642687906005468682925012423943242649528927067333463196381953126706089222497569033436504680320515327222690380893392181787894350206212491320997991210613651348455089054693884284833066966589116312022733332147006305077928121747212464464941639478250003997392713730073338056524598452428767521746410317592031830877133142101173624800762801828728354112297298136728250868023010092647915827104504262468426711661851550156140439808769859383062649398440274940177294666105228262706455379705530861083647876223494881157538377300066826116221357420562867966687186963828904293595050607565584497024716984697740704969666365975544795902244317632887480645859650681439209317817274853514485154367402749418431078776541736101180431951727867690149924112179486555963861054120147588856455560046575917831638562226085232769519724817509950142212255251145788136541810957688052434003206074437809180350297248859443558260446038873476066640607457932719890657529218785276038684458241841904510653883717774032699701024413257440178286707401545926539834180402880918378963450200539131040386894785978008315558842548065671525176035662368964764546973577249420442105644830607534001844791389276318765720063411656530449244755382939481137533426244069387965768294593828706477186407007699024773930944917951570100493614407885372906477660644563231407395539944644950854956849759801954331911268597683422839025646469505221192443145480574168746281485586435092919293473517837760691376366299636146062714630701224498954614251464480044460745286763884008155902681012730288692007482953847817336269012559896327414527108614742912743706484766425245618632957578369872441511965025255044173536727474299660042929723379341582125160791056120956451489998834791075224426415957482739043468119139059443223891166070623165657111342437235476277808509853448722860253386310231958278186735327224694279296184294760493607860353168166845984037321749856534116215883857582164676078311737965237220897441266111001649671989495331948906994204191402671478953979418808330818975941691463337583247223548565290296512638498707493565811059354035827609361685569339092989644359462473047424)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [229801543274507154644566743283173705027316034762762197445392012382685958121484,28558900523671823842946676698163217,168822341306391234731265132677156349976,28558900489820572638087370983254042,168822178829197066265543118548449273885,307095052920141854283802658,319035328145097603719424473507422939171,307103317637965220652394532,168829724965197218974504329679434328102,6228813244119153518723571763990166960690552828405149968425,1393965406093264544066163223861762593302570,1595444614258393909826642828961561275319319438706190382,20608176126610527227208282927573039,30507200415553180880940123190732854,4475538754757428636041913808066766589757007864848728377255014913124407,20608195960244572039480577746806840,168825992159932977289641647120147556409,5070913132336810622118587705402,307103317926195596804106299,307103318178397175936854076,20608176126610970003109259564558397,20608176126610970003109259027687486,307099774854175805069994047,337644682632591943587376195696091605056,20609315139055679273643163684579393,20608195960244572075518173006800962,307104203189646202951804995,307104203621991767179372612,20608176126610969877001872391546949,337644520274276282092053875058699806790,168822179037181870983875890210017388615,20608176147164036831886691772704840,168822178997567789726689678217716967497,1383049118825200616045498109855832043071562,904025729798185958063194837682953068420217005373073483,343626045086539456030560903396578109516,356253711046496156823147070469241382989,353595255054926325077339456348680693838,351601413061248951267983745758260176975,348942957069679119522176131637699487824,356918325044291887705864444377319974993,351601413061152224214249216136198596690,348942957069582392468441602015637907539,354259869052722055960056830256759285844,343626045086442728976826373774516529237,346284501078012560722633987895077218390,2896652329410065411893122951473871625201751,2613538739745424575543158088905566338295896,6228813206115516428318190507457458707338423374938097657945,307104202613185450648381530,20608176079459025628921049973270620,22658951087114342696417313383865929538234886237,20608176126612298294796551163488350,6228439048541149770619054581268643792586766318427955112032,6228439048539856300174950613710634472775199605318345664609,20608176152003281885196365321381986,20608176126610969985094860518205539,307104203621991767179372644,168829724915679613270423971034602809445,2896652329410025795392390758504330125453414,168822341306391234731265126079012579431,20608195960244571913355597045573736,2880318775797028364749323463509496731641962,1383022527611693795680616584721106865793131,20608176151999740110312221243648108,168822179037181870983875890210017159277,170161792300227221443631076374145280110,20609315139055531699690574008166511,3424326273684358432994770837846557106350350461489017187192628893034609,307104203477876579103516786,319035328303557555082564034023439345779,20608195960244572021466178969315444,6228439048541060567646900927526510090232492755824547047541,13069882286583705608755594744298194567324016574279853385846,92810974297361477849917432359441111885541865007223,168822341306391234731265126083308038265,310731422901973498258270330,20608829785553541690190824626727035,421300193112315583391908286647652470973123452236793068291853527164,92810974313708989005184663060406084701482274367613,2896652329410025792974539155303876848068734,92810974313708989005184663061734394409768647239807,92810974226566793820768011846666573115059318401152,2765985240126113960406054371378305211181186,760307501042462914639459527770323053570053829772290179,20609156686355804385855452085627013,196217924434218584411777175897262311777516803696774,20608433644740970368546838445336711,20608176118145094740609528554334344,11329720547526008808286568939819482787814320265,460792300060249239861774348177007928673109603909330943355243309194,2858540704314920295521563594454186348062859,168822179037210885203492598114681890956,417983469899142690917182318765521688584947288761849536179060451469,168822178997575046676294732492315043982,2902096847279968426412012474067656141547663,23238759507433468916428410248887641789767461008,20608176152003281885211757947168913,168822178829197066265579147349763270803,168822178799486505175120039365488945300,168822178829195857192149551333893777558,168822178997567789726815772409139832983,168822178829207946155125728250884794520,2896652339551280122075861096601759134066841,168825992159932977289533536539297982618,168822178829193439488084274660925253787,1383022527611862194212028526121580369848476,417983469384161331825736396314764811033331297569042650573452716189,20608176147159314357288842963200158,1383022527774170988642813322738552854784159,11329720546196375094984936505360328079190501536,168829238127938351761133066326330714273,92810974182997358250381769100331853483700975151266,1595444614258263224117132166666286881188899536043616419,168822341306362220511522323987220572324,92810974406265794755038829036970330490625853597863,96623378595599631876955210676384084783382627897823305381980332,10544335661741711382668956549456555803940999987762474428589,168822178829158375916372436419602458800,760307502113160066226156353838544343637126606863050930,168831509619151379788204296896264415412,1383022527611693784798070598900599146916022,1529960702877365596240735352364027015702712,20608176126612298114639359044135099,1393965402523461407739550453620329459525823,168822178829207947778547299729746929856,106067228877151385419309278831504256482633162117932760737065153,12489800319747866865701720214785688229162100931,21410109355994518192183864670239988156816206022,168822178997567789726689671619573229768,92815390247849644976762353718356542985523043772618,20609156682730503170982401571432651,5068930765726734764086713357214841340529617310407928181425723177969868,1383022527611862202673033379778500631996623,20608176147160495056991552310257874,252567355864666076433415115005813434579,51026438107797457833998102802758910349343664274237087614347476,5796806539405669990201558994440616487319058512647167339732876921153753,555406625929409564133794722399813252524251,20608988302330026630411814737291490,168828832142977017508632364917365156067,20608988302327370299265200561858788,20608988302330026666449407849277669,168825992318389304531473313592840038630,20608354416567091306466213428996327,168823639380556304545369207983657199848,168823639380576855989172765896904812777,168823639380576856284320627092839737578,20608354416571371689749830440069355,20609315114873620439880902889711852,168828751290652891131713736049083033837,1383067730532279279068956363242582162548974,168830211683567894970363745396807182576,11419364587442217206105100276417783672640907505,20608988302327813021100954393815282,168823639380555094734105877818840721651,11329720558159832774584032319299519914290718964,168828832479714846656414629013530093813,168823639380555094734105877811055306999,20608354416571666909717002950289656,20608354416571666387266451968108793,20608354416574323276894607799199994,168831509757782528677270878020889487611,168828264265234394896695757793676241148,11329911135561873252822989146699513123112986877,1383067729396424629241765482611514001336574,1383022529072245211741067164635024094701823,51025383667046394807761249068605551820996451053584843201325312,168823639380555091044721005688313260289,707617985767335604150721654528223006595910303048271057833509005570,168823639380516404975699419992632469763,1034939119167624096059000225863397247244370100935322899742716847059031957387041158053402618116,20608354416571666909717002950846725,20608354416574323240859218006026502,13462201168067369856668034848506476322915622875259474553095,126335341695266613288452176008715484321672868689991397792408169764237546070632280663107849,20608354416571371689793811978692874,11330145273093103136264099255681224092866685195,1364971656786358369491404813140109785871201989508475149,168828751290655310164124745424844630286,168828832172687578156315582953941379343,168823639380516404975537248620041709840,168828832172687577565857524239651219729,312775329702430275150786297423765304179210521412557833133261783903630948342529451747928030059450603335251461430763921105955694866,2991152096371856379651057461527,12873722867948759015879602922486427826207916425012324706586,1383066398789046788376956839820155161159963,20608522798184610450326603773028636,186112527843532959044182318031059855647,496993401694581466598937964389612001542409205867354724868857571620,273225011587246313071213858931699771133220486535817921798604932993090217683243,1383045793158785392066285140920559464884524,168831509450770976507632442739706571054,8141376650546379177017126190791409834591580829625416591667,1882472716802973782487900227629840494534236183328656166814248342283104137655724343,20608176126610969949066064036112697,1882472719674194642310356501324236488791665219755903920264354673423168156238719301,1383022527611862165196332971724996216662342,28558900489820572638091769029830984,168823639380538165640452470120684857676,760324676095552280681586936397306681564510238515439950,92816103871705967166641525317750892089421291891026,168831509421044697166864104059836868948,11330090806646666723894741327123603706656336213,1382991288968633785024853085586683438082390,20608661482532877578846217941035351,1383045128463657861193446859416060966742360,168822179037210885203384505123065342297,11329720558159832774584029810344158707678226779,168823639380556299527746704954421029214,482193547336078618384757330581216888599026385126530755328477276881614861871455,69453588596499879272704528746596591490485623796889033115395098796948817166324839505966278865588431203,3005542694289365975941809600739258006448484,124238969236732075198467985150573839489975974504806,1364971657187897022927205929760587167384655317173807466,168823639380576856432200868437105584493,28558593474646200765710439046490478,18173989835920129835635436270299507,5397725662351834653604645382517,15577653234929713199536579652266362,1640341949999474077214124585371033277276000436430973307,20609027935749079091777653163075966,1034939119167624134055488362282720004177284041340877249938650095088035339682946684463054170496,168830211693493176391761420719984486786,1393965406418228806918339477766406732687747,170161792775660278305384639370752436612,170161792775662696747319678987807500677,168831510064865411602769660455826237830,168831510064860567191492982087199631751,170161792775660278305366624972242954632,1383067730451337807540764015393537142434185,1393965406418208999876677894055665813957002,170161792775662687449025648777174067595,1287150349333966350923358705498887447890991694124329356,1287149618003279309650483751229525898245977930066209165,1393965406418208999880219668917818047867278,170161792775662696747193578198241126799,1383067730451337800287209097705762094197136,1383067730289078530715240036948855913720209,168831510005430985777040881439612479890,168831510005409222455956671500292336019,1383067729964252950997976107766922661472660,76360477402574300833802624952887603650160008744950136374842027321979848557181557321147979474743874450616691566997,170161792775651811249224234569007901078,92816104192963762373775747282655369666082416109975,11419364609377643539118698531965931910145157528,1393965406418169377329103101775348031170969,1383067730207948892296943970306170127002010,1393965406418199087894768317426600456497563,1383067727935932740709630047971278844209564,1393965406418169348314587778715913442306461,1383067729964252950997976450044895610546590,168831510005430982825057426491041130911,1383067729964490645157221452283047258368416,760349525548857154652075476424461379501505607986751905,168831510005410434038107432746864880034,1393965406418100030926238367416631757908387,1393965406418208970863343703110473349605796,1393965406418208969649695480922604859566501,766340586537137404907276727553786761824048171827243430,168822179017401433660308005649994164647,37159741609703752417063897047083432,13069882297179592789760770510112396795455956995394660051372,233964736226582449571503763873177020845,168829237939737613948650964412688378287,1882527910677332248201952547469813604732879212025821014374130473160970861940189624,8478221264221176669031314544262279234678420873643680800219128271111916157998637635005649275431361,4660951431434928680203145636126008128783268461159519510495023589615216995850948540455093062628736969004394998,8478066429095144144232314365389494346952958958031437078701480966645866757647991451045309738265087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7455229510625765208615402873773077853393223300896823748245670600955184883010437892883468803479236737630845299601999206020712740320894915104128202274889405814082574974045931872371055625791038669589762469535933445455750380218496761024951947271622150700955497994471746549199974948936656567323220837083306892854657136530103971134732426277142359785287883428821007329653453166099206438975478085782991041117426409645814175494285564012090241308229038386299458943933227430385547576116670453132023705767035321784923033802831759150543518072183417112248415115306200548133060709398293540430695292377153878013023412249265660287649655548296689517477599199549753047239417122738128157439117498345681186962990417482447393252219676643981744245270461319798759389204509802063932190738828627146380039778328448092871587548110516122772078300595875034654973019435068468740786843185273732555351405217958068666976962576859971362535071753866525382140999411615042692890928601457507781797359971738094783478700694645371627265932416539841863906239971988656669288619809894654795561257098629608911586975935814343086456644587248889035292842161812678066735842522180750142878937725890347602308270470445238549377581500801136883827586853424738434303560503114894310785091409505883746119633320172016082364878512908524916007069452500559844758306983725871797170801767713013886156541328566714478533780272209802893518854093880421219384199005281955090368411447160958852249318937512069208620913902960245539523216050272050106790584696125058721767169824508847215002804506585125481732773927259264506854258257095290035154579823786036242826759577482112900957816717861789408807859809512730035651499558328820844406491519767618905605335596018798276640732955674495607291934400519083840007027730753520973815623415467038076242791496785180673215141472769994565176146987379983831926378108946111915492829081922982593963161057778560515789190891922447660144985916702941569920047724097178393906633844828388676336550421490296802706023634448278622624540072584166872505729302742568073014271871501120221836028675251828590007969969766720791143107815129706227244299708318979187207761227945396040879195824418286981559040439257711131310477503630381335118240718950096644436421682672709825784898764496588396068487554070153615405018120037249170314786972530156880080622891896887131858651699593039434299950476842815828624023355055399991842098027557287771291159793985393294985896606994104131502900208818828346537002165635845794142837472220775753204708673093238475071597797713073903167619823740716247652611076068307852977997340512598146534877268098337061351043363496080686845109341156041029993011887064349161706615027121796861475724655324128451104750135136018989794961031763749713838945150297384780909522069500829589656533800930279663120494908634759546514375333732691301950124701888252049104669811847378218378915619047862689393184575746246817409118631796831390162893784822436550237540077541314617255880806118957839993608051976925788049956062516610419157667823766411714643858609771030469364655499021269256864247264218584013487924866631961345240353790914044141222048908006498895398106769359225860676999058602096577234314825983375579322679613336257017874760700101458203255073002688167034713937733519813823496537357003864328055511202625218988688485387951340935860551038455690481614796549069464899305867143120229535149961569004570577518581809314014152315976128302787737106919944984107161965368490408355839776902350521826608926379634999677882662257743370172443099191428143275133275116778603802166582642482775560266493789090911441477532709182029343109544464826122652652884863523310040318241556786040082538528457238677517475988368676519675684637015967571444220669489141423903381131503553666580097138743982623940286552448382185530661008549303925024930282908795122767618586526830726850916282667981815642552858270562370706439980899238900353642587129636171752963227394894394402896814938245705875345329879954912043705506067365214856202362516691190001453260636831430516762892512)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [875459450932806800903897292822426990016167738399948481449657903642,69453588596506843862322302656365868450071050797760319547223659906780076556665522013752846295616301624,92810974313708990384467752736813872298260502260335,568963797782584064918322903035280627077082248262616392661873255693156945986360175162007662178009796946651,417994920509751428460069375322420118794670646045631854461336169198,92810974183002010872915291406917188879526226144018,105464627487692934836000157299251268680362300440429781463411477,307606752967838851392222751110707227223207239208145309048299664247573731978008,30830530399284352993549892046990106,5486522385928107492499169877054231715665521435,168831510005370536533734390661950876445,168828751211424727879597649913988000545,170161792775660278304808068663527025442,1383045793158785416244801533213134637509411,868902744454097148014914961731304389850850397937657373096048667431,1491260541715463519976065463300245792969357849190221705668258579124550197779366868422116879147,20608978397602704917059054470703917,168823639380555095324725947350716820276,3764864017514179806217092426332840115412700249984361818053421024511838764774370102,5904689112408355429162423438965120412450189285763142613169307801365305,6228795286648624836900211459309915713614351155092134964027,8337787506284730123936040907610326968392038800092116921148,1383067730532279237963559422366421990517565,20608176147164626947524477276433215,249914984556359633187215438680556219200,1393965406418209003504488424676847299078977,30507200268063640285862838255004483,92816104192975728103213977423244195063981560736588,6277862084911917225432754810031110968809724349976494484304,168830211366652825142773414531143576401,573444107252329737271149288747835874069454599847147868088043309031983865979377047471951070450884827065176,418008581150725255349902628162211453590814569230095726770862795609,923179082457738341023506340853174617784341334479355645788915510109,8478221264221176669031314544262279234678420873643680800219128271111916157998637635005646859512670,434248607617278736112583694349349057665148518128854800230171196174177374055272,168822178829158375916372436422018378601,33352689638871971000025509807405737852143487887918074984439028567152798577,324960410362022057853211030957658468616864695445252246061952596113901663525178608879683282147251339194540647315734132112731777913,418006571619876634600066762963647587813338331856348293085228706682,1034939119167624096059000225863397247563144140308409530715407726738377179941146396510463830907,20609037816302606725262097200196476,168827615198400797522782963014339931006,11329720553507697266520115930607478364233837439,3774810522093561778935063586477324073051580400879345843668390212905860,1383067730289078552474724162301093977009029,11419364609377967542614339983097957294456220552,1383067730289078552475905114271354229107595,285803329780072106608082949104100387725,2047303553810246396216360584939180289993614,760336734777645093449247577804596756001658457132379024,6147414198649348688860100860697807816078299298189241771510674748779410,1532016180939793926635548012671392347562750168423686965049276328956320586837888635986598013881,36541956938209240966414832804239251042351003577294,760336734777645093449247577804596756127759246698523622,168822341306391234731048953297972800497,6228439048539856234840736164900355426563493060235902430195,1047162827177621127624556976772861965003424645378206730663387823740395980053838363320125598709,1419778842146177923110280272951352798943238917844847217886111587163448185517312561817638347592604260087080387580290513192012040219647]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2644597456004556361209208359698965780380432806926531884732426082688069811570178321811359418785499930379163975197952077489614078427856259344117100513293805377450353968110235572020160114215565194961154093203986331828669060851362428412091043164431639281228341466030753205029323763240686992292758417262474560537200653282309444351036233243491577278762231995074856349768983319321939259014097136260035147264039012712809204222260708399322657298902245230718324488015883412284144290461246856671766115602363149157459199881487248756533306912235066390333102964263909636687195008249965248795301870832347090910106231754229877228793593801821257813773207049302166803696876781022913435898924559146508686426573587772245707101432194443108529785042300875424580678856914753535264033297364758863520720085347158035496492980613193745586588698027047805814772628311283116988395587263562990975740241889853334056157117633926856016105846567543111921506347322431661790474824450894041934112270721019750019702133618237053105919645711891711737201598157422770706536961444354711639780273532591223719351886836715225726596578808571617433587657151892705800461565567149589565703861230184962023163609965650571697916182040218880229806524765983017215254531233349619356526306256721575631683848962088017706174349463628665770802748008293231245262418666803593824525183435413557386952505924628154041190638986589189052992584122488068325861216457739345285075283679227002688562292087673417515905712817558916130167616887015527715342768717534340280715225607288066980037712296182455127525637947569177581364836785915878945656851240965644623607340609676236562517279217277188573155654354796272338275607452682961375252206618838241273360263404991188621992668098934492514632977510215866270604888005180045834333785926162756245270870599723267376848883487121899870951181250579486949815097620263825130813545072355509738660990200176877452599525100939494746453079536889719453858930891404220808656606183457711698831632711027953693355526860936485802204144909301293477309070688336124357797046106802217136984127185019673373504668864421850763470416452914445812835552795717955914724604661820881474154922334858187646124529090448903050719605066712513545528207646481253910719406061838813721382863332465516311580923285062359998420702712503398461851923334899287788130878904734214368894368072568312463160886718093066315464106855578536905996124764490911447265010701197195057274906722155355801859584924771452716951434692990348816832484302848031758779440264738432919410716294314371577567680860266322470621219903140475949252862680778557905926775194325970139963261964021676921167870978232209122783681550219068337290837144105163453996578441491366306019274224901905909692646179490617936202915828348993759136299142772402093894910887745400285031865006578659211084022624500849782491730338350266671395042589135241776135983271781954871965202867238830370055544125067284359975006338496291293848328602012625948808100527129913459792131092461404515850238085074953389801847173679020)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1364971656786358369491404813146155005265085494087658550,26936040320434881524086893888023638,229801874760579128464057144975998966177741142998875442350210122196542950878297,760349524165927805507396189193905303287866198158257327,11329720547526008976656087017353690514581138683,126335341695279282907729450452875130316837189775643907904143774354279633742929058066443562,1383067727935932740709630390249251793284396,568963797782584064920812095792651126143453093146039462611919293558109386325278037292263195771321391885753,137757859044459551550145747193048061360192874458556,14117646546336618962276617950440895,307102727702548385250946496,573444107252329736773279632243423914420889630991266111838255916177125376261459390281419739472956476534209,561535710946393910448905274802663920880678113554164769634352157845533545897353354044800019743365511214912413597019609,2853010449777945318405515233310759138504154,851185579220333682087540927560837746649232050090749522135201394336992058618971526764323565526969791655395,760353174574648001503685364679874862073701530218343911,17000235350255607917215571678972966412253282422409818132177093028234881143569230507501,568963797248473222475371777286421389539151008892039090861772480252634574245421599774078784413154528046588,418008578330610160277771195491057882086836484286649194821470760446,2167556485858512900617189431852159342438445355887312540879457208310204789300794654875004808703]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 57269899009818725168643828904641487632482164252306908231656469181936310328697060926895259613787631215147889337183583276187437798268921673484163124806484682676703215693365166487373618633439288963333375454210518070373280893109273962260573820448289175278977016384037900949710823495185316358088292389791258357993347224320005150613735821018323467429271004286428263779310618674163252587245819571446659021346943209693619293571034366188282325160894389220610890978814480893601682208111952973463084073156596264602288351249143027664913823948367815559121353047490413168452638111140164978596065115833178715235827862656755443001944394369408088723584308861571179849095036537699483362784895899436828133259957194270734883730877809520393608903263128373691966816645865251309628507566662017122934533668064323892790305024515092683281564578843517470076176130671806709555225472060914589823320645434649405698026937665875449355055692131643576392871097808966596747902725356646292245991808368334493703979887000719902110464940880395262121607997382661005817340256896538008596303142773316595330062541414815324988030175751600879169018160574514359499491664506367752941996408874436706875074110665493168275514749287699108197800137985723472049269934700309897694880589721523238406345456570722403231069864547024987535691130848401814569642028319481146867718451708180565088702808576551985098754043714429967812695653024827139373050022722776366004965500825422611126847225724430655121412223751374972094309093125195235648660170851606915434259092541003677989267290625180465918720834928190412264120174920987911507944617125589963477761425100164602990264326053205857965738998139085186211856915920240234119247678118138072116063469216071837885007701547484849386499025692577386273108855642292778933970965243333634821327404360149359029483831948957846704360082400680072738794629964073462431077016255693794791950651951025819048351963871849785737929490024991194040606616284951866082804258736561980461077433752357584886138004974468677873825659288429820682272302709570017893326296106673116978304662391011367345627281805535013519221478221819232007589848478325839910823806017471967723970146392205448170567964688175582435932454509351568547676522638718894815060685657946694214119660573075677727184240195514743983881445846601264720402166712382822342084632967039303362536102859727376319726968020706721831781360522487186588769886901285826712240549506296985844745566310156033645293840755222746467680751506514768293670086916415234133967386843295069735381805815991608722997756821402965286526303571910664672576278426326344925319882164403815139005609033963993276481984226281700966248201907705905537489474747788790386413567088133836894848213763948355653777437535088134383193677305457961703577841202388280707060573140468707724048373088239996455984273272910786100124585358810232702918813530018746605261)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38875165114171108349750357996497848244926703676325120323450888147830320960,11181847814952323083747456667062880788953037311072528773035,1034939119167727885580119658109953067555572164644031356232374549824628177797925493507778260908,92813070812445351468833938760547543475491925962672,38182514126314935581211648501731662126899654201455628256265500852922480750071835148972522715672805503862518689790,69453588596506843862174079734780502125246527740841589075394758146554255387413291526732997577895161855]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13624881638375730572987235532502371402360938349333118258354836487244672197995202049146321273153365356714077978630584869838644287844082803753702468475960531648320927301825185229233690245976365724659490028377984704267215069884999071756962161940563568292654854329749515643151013710801410672935953767378787722594436250570079334433582387867575490077560657875895064908522040760548320437323999914583648702827584896461960652907167723155134749359433423034786269521560461294130792409596140406282901652008906207761834047612351181114216776532464212222024979589982046394535625746289227253157284621395213047500230692213121254248634410717403366632270622781397192801440275565691847973521337030177342035869126231525927492808786399833124910544730619849146174743986804181659620258022015480343792383965765444740626756489875967370841853177069932685541035898348215090976437999026871718174903514552955123313668834756549111240670419909785272423067687645670980874279039016581372322250049571186885950562895861476000372757946043145386253689102437529229634995098789908323954027116826921361758980568370554561212477440649569587127433926734183606847816040757090961400291615392526871198386621154226770699162035596968212977045266523116126742906022346730621605988859328394370026359718435797603944924432271694773989616299386889090702303891551199795091971928752828314105007532987447195010937965947126551361814192345401384081984985866966959577099746660033384334148727400331431809990355227918955253094955111039100105349710060193200108824218394184362469621542277879970886203093974048476331917484271507805794665675856600971216307947411323295973663334163700085336750300481406125417958083352776574422624922664130276619190280478773465640684784218577708303745435020415832090310119181466209614225345733386119059441605493815090784881861082238755568198108621850819889825782462625061004808487317185680453459582308692229542348662801584932449768703221651398589956270677297168443045289352706834445140764992495069804723579205413631102237457733261778902450238432881336560607666308679893978899410728944087383776727723074524077483269445128909829130247183657913725436177447693298341965786190657644943195482286659388533489454511486520341385234189333024704497094217654115954277088184429308834820978440782696379279949323027241934712475092268931065416592264822668888788694856642164105458618558611714439085506495513703011679836998274754776760122807651458060739011742559183172860107743703619373882926590494157771946056581271986105777791046127076339370760977075370746568999603021267909248846357345349542691252815703168389629113085710034887995682537651728643885510755031120517285454140992190284911402246940937877782164940358051508276631244359987177340082366362176743614855970858053404324241358910856531846147531903902268)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [307099185603391875474272259,6228813244119153518723571763792069954642533452227322687630,15421794640537021839322442682235733681254539767534656726580017938326181251886662922399,1352718218891634402564612456220255101265618340380825190387792058210895957520983534541891285154,37078760484187058052609312118747300,11230887672991094632539727432982041885402715535562936561830,760352080589552893202072683205340493558657314315874472,15421794640537021839254974986271641206879799231542365494475840918354800053739329794217,418006572257466620445125487964156891641508738356163703610959999149,126335341695279282907176755087537284808665317261257739758036069681117777620358215046901945,92815390247849644976762353718356542985527339299002,1723345525675856762933772136672,11330090846527563277467202580940900311638520113,15421794640537021839254974986271641206879799231542365494149024747983459661165960999284,15421794640537021839254974986271641206879799231542365494149024747983459661165960999285,15421794640537021839271432040958776293947735722875378860925553126491540276122856042870,618760739917168811592575568019954178404245305339521946413710487929,8032477999572977350579135126286714,418008579507710417716687458338215384235865683622034079206089011682,38182514126314935948472959635211974227471337208892959550851326951747924505061406212364463283704311017405186945507,51026437784498310580886065799705525815177110853363086435627497,126335341398792727825804701295177832380387327480478326419714063882050531247472515840324083,1158584938587359563907803120404290120263822188137334648561729235453022791984388696315602238924248177338257410827791336142807982407015160537526782,1158584938587492688610590229742640346056651870795226992745830009274439122999689659475364136341566272902285075709436870201884066923696434970735103]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 70980618595441344568907398013573932489511049124528703685984070458982876563509985952597884634499676736312391975781141812277346645047697415232736187342026261310249675971741995240986318315584206295890638571746073366836671542403595562282496724633073158447440009070214458121201384233994224221294944671045283434346603310219423250122037246779946485259316306665430200760701884071484211576654512998407152921548530389144069087556417915126112630655780016412506568233364568330953268283691664911457088456080751547829224313847816853753824445076145036205907480535254549961580378542884141301859886629317306042974233232808653697793943316530287284293283225349652475988988019171420040446695132991616361772956124645242314755634276892975290190872558790426925344013576885942249761761732036868316801892257489331522176629823656053519261897336147158505246237942139240215809369413035628701217804899920570013329890327502673850652306576417934943379118178018945730006076137936396151398876512160180975658489837572079879873188667814854518069451040323745562759825851195927868542420065913007520301733992141824598975896288133893841752476818730930847140336632596346703558965750762815997391591527406949621760303558742004156225400503639494164058672954762203819212901713019075044031287305085725113975992107122004114833885021324575851869242522469842580349839663677484589729887378200068639066485611429677324186639265676633476365386168240373711998445242881900734102237681725508673113694765075908861600753930917554906710356011579920861519440418848303925667818158325302676612248498191029878891668878160576755419484277766145429961829553054324588821008119487602450164756588360511632691296815885237602698714715946943893770027847045316827043751039690722608956330729563229572789057672572272430052831472744734096407091671885809964830654395762507919232698805087717395037780667440613252545821220035708353507428313473634020035830064167077955652041432465209352834388308357863172103781511798274825056035397918906505010792135356367076316600523254341626258619905714703299673198404179378679682009572278391115297735801256973609625244846553844741977940299898655213365288282085770223534241665730682151362070888829889207849809362821682005834470398530239799424084172028234212924264548875303633598559976808809200350050654255878174239421677310790644803263359932154916201991547196245251030347082326708891163186393261280961273370190248510798422691739928113730940590161841387029086038927543257323236287784637031139202549260013759936162930225316334582639155079175942596444816115088759295537910481866129407857013618510883134648577976555634659244662139668587736991768205102471746665550054309545748372980247384052134918231684671149652321425210352731472057640552795710771828201661971074224339704979321293710933933201809841398148232027358159723611832191926277079066619814683805794244706405441895407779388812293109070618246199370010846292362115727352)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51026437784498310580875173440894363427666029097673594941813387,126335341695279282907176755087537284766759315394057937261591146014128264661260613755974388,126335341695279282907176755087537284766759315304795058129123496036079904773963171718345502,1034939119167727885577469387512785491061155312390960564786307015093050786146705955341941715799,38182514126314935581342027756642542036602495949073596817142598958522092567332132614516959296230285516369475777511,38182514126314935581342027756642542036602495760345742222542477382641123885419270769653625165167613437183787119593,2896652339551280119654910368337119390282731,312791155722771952282353891382416190164465904698634870626262032977999123366473508788925473431255905675566064605443071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 606607269809802323788962943502195288938414806952059554287989653051351234587775527579536597456834946892746688526818377725727901135974764058091741189398755634812481802441795848002481826727663094270010952310145852947851464210033395314644369764350092615114667614742012160865085328598855428272379099206779252683279418419439224974075794201260209356505992726357140865403028029868116236288653827856787972840376581128257110874712846600986614117949581679813447370543401752492074395822493655390120255269577419968476778748533523082760911820849473269077128389978669994485044164590188024658194015809966021618489968131673940055404200379469096782220095394309166682331815826918621102061649825419806031248913228592812600787723688546516949531300123926423975636326490659328228984964506989538112054749778120957333555144958620796401124328632132212662273808853847687616004292925328437498622347465916376305639687905982940130784904828018369202953937062025331580438572969208561655839543355571492119157186445918244458534692919083351596975685621481969428541540607270892729950235663311677189218350527252595298801263921133403386065160027574337847662669499619714542476439867432548732185787804532503163662066704561293001172650633314006603580793194479268318268241742085049564039022431256892630218421311459663838426221385277972765736642399641833083298656708580613417473434430625903355969333604631076822065396735174018918723273458319165265166375119019135236930053077711204438015373089679322711869840119490370891026820462341527883515839471064417418591693582803667425399181669269994226448370312918004729059994963600562853102732715971212276221913651761743390251586930247403761438573182650025589648626899397161652816347251036013069593814750118114425286617904004509619127862000866025303168959936743145167320480494880664455830307284795573904165265719420154598511154537815583546483062061056064943667330283068176345897105540186544679479482231734015209778422826069192872879382092197808452800777858292631039700606735544824470801245605667989378949914179283763107380263080477800847138309496904947166079162543215214418616605176295289875174397939426435138023291271801909262698518024811728264599855430871086552036367074421219410313534792018571531570244703900768771596446317688363012156724614922353773121950810840897522851738022312861304867931560578917287787653852354077513523576192568409164409181824711407786329730088549742367774595316654154668352791720972015991910962736846598926766828827098853222061014315446276785053664641906631800649210661978272819143526132227009139185454207600169666217952533046205198876953075895603802480831034543755599742173552108341618048280068038146440446925069734181015847571162957699713426546334661168604887625155536134984841729027361349980772664277203496926669037932167511473403670384216588)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6228777328447256133439910656080751703678442857962234328149,1882543291081179423737179563753862452011694242131636412845480229631442605058405515,2814984561349020371201809454836111994074254,1677080330746897808248715379322848914584721,204721720061820354197479971713188017298,168822178829178928836041629826011411603,204721720061820352868215544292989613205,13738642069474773722457429373353893791729038486,1677080330746432341585755928298630752646295,204721720061820353606535675996443292824,8478221264222026838635249481198252545741606149434009021577964656166868005833323447720100837307546,138856394188505255816195243474359829860310886167707,51026192824691971997078462275835887184245401747841356143277216,168828832172703294487136481702536819876,552516585762063017159111845,307606752967907951535931187483919591577885263083861691614510692345133630862505,164843743828624528760590656867529045164,168832076863005829582693676738875405486,760349525236554165067627282878399664944486965796418747,11329998260476606599783946570600231238755726647,168830859918366738665210007631807690045,11329464651862040796722559411034176105181427085,23729375882526931315854465388833488736743405007,15421794640537021839254974986271641206879799242438713044627825440144676925772274972116,1882543291080990631706299873219207281700652461101187485693816667219009175352882645,299837365283146665667081686,307088558873510811219015127,307088558873506413172504024,307098003408192809157801434,307101546822494981548422619,307099185278965576536176092,303084592264996000708870710865690899933,307102432014022134613882334,307100366231041389904541151,307100366231045787951052256,307102727702552783297459681,307102432374310104803522018,1383064405920658285948793987886485487236579,2989209138729742545417362954835951184262628,92815791955315706616874436582108225527774368478693,1370957967805201417163056801065114061329167415106745830,168831509886574231943825544537742521831,307098594983131015152940520,170161792775662696746743108280581895657,307098003750571933954225642,307102727269976308206286315,1383067730451337770063620038774737762268652,51025383631119395291377620311257265877276760726763624964044270,15421794640535475821113347232832616026899634090821385772220980581142319573610029757935,1383067729964173698650009439309835870156272,421300193112315582295335994739526677721780244582632879141222331889,1383067728422512464516273895017661744821746,92814007574436047271925961177631165084231809676787,170161792775651807116649117114601584116,168829237791144909664249031517167433206,307100366086734872308102647,1383067726799939537114691758414479732651512,1383067729964173698652813380464234683708921,319035328303557555081825368917221324282,2613538739745424575543157350240460120274427,1439800539547047016753929995939788030566872531664909820,168831509936045894333753121665005860349,1393965406418208930963773600904348449584638,760349522916933616590700479450287789589706828350797311]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10367252983639150302796430421975044677939816048178226491240634667411016559464310618381628442473781071543465266714935713412397265921272055136322440937139305167624288306611051649113526364432603085457425718951661270277849167965752904035235719008525601805780931591062038881064803638863767249154719955992929856125820023347869129670437007080342226278286706681339437126446580571931019480827515985876733436308464875586911756926915521691220021846743931046135059175090280601418814977465308656163933483714896132707582614029512530607820855641568106837409990740756442839360790433211009051259314281509866463457042594008969994627514297684188575594074870628846178298601345144728406087120393778926862400339662487151693849346940047940812101785307554211311309953490727735028407644158606369202027242947090781831869795819448155711274684206641170832582400169705785986758778094378972762981243970409471381895553787073262638402271051367839041632953155909602371110397523430143990323377053255818529769358151008045386339411539927243249964892852832085608558875450709291670267278887383311933782846092606431990294975991124101264594131330551856080063315164250643468887558280538561321374195546412129994377617733226483938431439718801733328710711594873325313603635239702141004148794780382654375480598124964147910491169329379022779117563868082329298034194917012573000120863029563381933132770958830186407802635157376757664165266455014391506349238502400266790635418951792224305162558928939578490081826241214836725007468656682225027997785160648250161045850712989384193559276332357658473871388764125088856596164507726644937016790810718536713487794317050271195936242602991873108419431516306745823411590820901757812851584751507872539361252140871935452277046297720409286957181281164553654338644932469274016510222354122024238175954637938767776782364898642005199006164919935482962800480138024838557918969847510234603468360327922356260590103622291719282107248848805114556965233780919509883944413630161473920525656553308566941939124766369121707083685223072174398136505631132689247445050645712110876687329101435100294606294514974414817754765507879516683876779154386603854310177332979179214305309355224995771907845909384383127637036582606151467875490217186044178454029411715021599592926941524421988625773889316211908918743330342222858709114082871474292506215082486728808147707574950724791515052932540961546103683608744739841827316489095743167575870139060996829710769122173419248567945622507797211756328395653858043131543419471819309559361003360174203517035856162304319120453745715268734013903760080205619822436471596453303234311859302051795534788420929026388117491677520621868856642846148486976120093285142025939739906715376616297281073916611462054061157603837257513357539913085524574014410746383370245824882441277719336345374943521050934840668667530854876520449175858483835579883353042762865893008180347964537027093081285514038554760876293937543516352871341381084998773135145014234835378297954562991548918303283534915533723615440059419991131209800118846035800899696479963110171788247855633169981207733077462376846933139746113006265901690432638976843446718778551092546675845670524496442323420053677)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51026192788764972480694833518487601240525711421020137905993217,6228777328447256133439909844566467138893054864296153331203,11230887672991094632539725161173890821204973058623566788100,11330128960808436472467650391378514476482442758,170161792617170092727104873071808624158,20609384462480392776744123673130529,1600855086957507625270487396411640268305975,13649422757125099759717561666440951554551952952,6228813226941959361773954071451731696576205106125253752377,6228813226941959361773954071451731697904514814411626624570,6228813226941959361763314973900479752317021914103793432123,13649422757125343148632805486486038921567385148,28052080927816224917669413199401660049180795763817855763078022715865675326,91717390485000317086149681751415603615548487874111,20643139750404932769250318100648471005476908474727774280927563556613640829507146462784,1383072380639437431799345307151582077171268,11463966104427651797764514131576643437240792653,3317986391037643551207640381081,229802647837034989221960433742579013879472847259965465822307649324193142650663,6228777328447122225516897590881292910289471183098319615784,69453588596499879272704528746596591490485623796889033115395196819538787405899294291648480263446574896,8477711944050020709693598875964162384221663676253174377773359930018438353043561942747063483742015,15421794640535475807633373899404424688628418258561592241344159465647119961557720741883,20771703161649568792572868503222269,11195970518188515269305384024649895243963021311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 368277310289106077922315098698104547737634762436408574421946005056468415324867347751680225273720913904396647930077145723631463087637406408827573968856974175607734647868609803622338959429298931439885931178333059654467568073616899245435617833423397406882333183921445516865428577585845605381965673153862523272430295367486223633245343189870134067866469741890319224849120855160366141089736864083448192846661105896792475573412099429995822676296010019165117290258232595763185977306624492442917711224063976698031214232269033444706307231074087961755884433785848356040562458838465410074674121841692176102083983414827789420153300063469631934616562765752065814918526397396815638550075394161526494703547084146387076453726518942707315058454110918680673845286465784187427005706939050784996843124022734283294209452306445579208396433861643121745219644563988173948931092106591446824201776002090283951888152404841487028581620516713892996517782525314736093671764868149445137905570579179931204986486983083957000138553270538645869359375469238382365835816188690107645409913095501777522222542199968578306347356986949760831998166829219034266860744684106439537435330650702033758537331738499932688266544215982376671644863678167709472236300301863209781535130751042724980146908080225677811947341496503433972550112159864999498529483612327626518939186965488993952692418737986419725985645813894986865755402502604965366734969858065612970813444428726737783343748608284700490726047182277513469677644734608519933473993186895540559665595013658978055549937284190755237814950652956338939661904426330783383659991609688775280284383434304533220067890618053447965385464071703216850960940972821347016975866177273087453229011875662956904536373178783473732919196208982212462584074029620097599673783169567350953132281336589235302765399086532554581647844544276108730112546324806371604020585767756993533255164329757163559423454742541783485919009257836260358477851612843372601068043382027745067770413456082873326706682597158117845165824407875053808128646196567368668354841190966265991820781293572217020562479505459307750872002410652270357462397235190169851892359803524630104882205145462018028101863158890425188818459285754401109027709564986231895528688192782279615724752796558368224083782594119931842513498824536091748973669104995203144520975918448356207205053370489611773087211072222306383979957936435352643878305489332425040564377304447305799949329106046899662731504323835606188925246585759876111474421119801005404696119343307451495448060363092811786888759891850744420991375545776035161672944238154584668525386892475966004581317534520010593704833046682164901994386668366597228059595563416590216947202044273200900226762585871370515090038279370990517093557269553072961181729172279894264955684930261584404772328701501268861101040165077080989327361092588605091332145939448641333108418503597438342189824464793142430216409482240797330835464466831534272488240753014439180451283271798274419629087912889454)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1034939119167624133149758250866407586966779566201563251829680611461609488345220872935017920777,1034939119167624133149758250866407586966779566201563251829680611431861450111415661103438477692,20991059129800220299438767822835817829294466608270790877998295060762701448186203086290231230389519297436877991708928250067455]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 609340603963691221559471472067069609587452598387845997618961121500885766489515045900346742587862384729134139317652076831047478264712127579330779995205535270831450994595540079057878143847475735687033042933845719308854628024153108263997887922433103959439543539098581375510112181473606041868426269906347601023658944500549321117343323398178791588839749576298743292916140941954269150881270179694854311825667804945499306534221749333426086544033051848058221556132589224849743494158233030137158554713435372794287119058917853890008145045201640205668876969190143293627945993997514153305472014426317231905699939395331062060050045314319295728109797239419621667763608860541758738443151715472118821885547024150033145194873868617831374543828172974613802700320657890473090560828756836433892200886803047582337044711990172806140921282771118750413967281844286304933523201015777495006267007450244014711489095776411457792466050312151062060011040551698733455500539876340262736098958649123169326735335671950470274674338390958481622530098179759806175879466129098494979621062261507535412112240506183114899151495247445414889716517938160042471454385648902924031137339998115497679465425446294078234703355288067153482013314680405376400456653305122870811867245057857364762242969776649183798782945724888191149722944821738453487390049629342766438705130906409975057257975704077593084292743302690382737069218414375454875650388056467130912394003229949358084071660099715694824924793132670645785701112284538296886055622848697896359714776413207417625911233873678682311115327142211624576328386686046903830507862358149400865834924740540105990931172302940399380516274493835045168579376581149315226791003407718490429052687876093850493674627682019621371997004993741449685882730711450194721477256886370256089931248079741031761771376087039849224803390314850872551222014428155551923380790766614596989087468861844418356713422791439088804826490744979581240320414569199853153091848549227849863517540400808347948877293053573741676227989389028602035425147412344210434084654095295257573051666181346339266766543235900158876367635213148661596220846189421437201508708910403615213445639542437765631571334072632316481343993118724588399139852886257471338882937823818510589278788756448624234417686492857413478669147514753441466595983783268945855025891953990651359864509193223446339842814169936203555821391658335496989933129288185511346577851538620163534671009374740086312008287078311373671707653143697225459186630423717674775811588493265850573712331442201252560644423365903817690124732145520327808497416390432617899060664394090097694107588831933259378565258637267215092734935391696543031080262607264644768989187852279089814494350059730616409437364886476569932534852128495175452093733425332095942417025622220698755417242)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28052081034794310207758842009592164780209087800288749019994403330425207643]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 348 s21 14848 (Replay.Compact.unpack 348 14848 3981557073728051149611906851666750665357832954904537254607108084852263498037013505492198069661122364289310087782737759249698467840914961884571785328075797292741011108230792695008605909205352554643407776303732690739443795937318396156323333702301247694988909391229679831094158393187450019107810305892934958026485572774212865401189466338220605618936887637953847295732664364423528694695902664819693104380576526263647309727255054985257753791372809413980861264192062591605583538470164127462519498048619695367195307472716267556696500608074061924149024280783441194359451452018276710504717431618701880912218965652908026950561442161889223372995888566193868295806665732664786670163836758644058856250311791615985981729983471622889412545228902525753457273854296640225136431002649018638065415570623926898198761290876570340799419696916053651634002750379912177373449338799617932107893000731986003082430540342129237901413424718636091539375099413686971006814266905362942087087421459066130639756123038821046255432698990503750159557119998923538210230697991554155801448899367717018790704659847053567755842813563030399186900290452371855030857562642416731232377386934820735182875204045728843002502017556957861682530349448910793473462761013055314173186802131024324754623957614124898934371341288557264896336840805619102161818897881461822675137421320455334535638019238635772931186735948971820608007780225472554820839112073332373097589387273623311241187262877581033624078637452336179026562178764934578043269791892810395213483985138232106338767665747285715492769840217645097543731017544784327502547964683114942553452459768873323254761356864355163817160661073942890771187305791348107767587802836519991674835111597543350534407731872868565202893709769430388920693044889306339883744842452165614619099575460530997027855597219760220917464051513404199956858327926060940292448896026340603757416438644132725026860563304230554272020479309336526865258507190471195630811080035160)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838162258019688470053988219502965320020254424878335358599534294541271048 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15195
  rw [show get s22 15195 = 33018838162258019688470053988219502965320020254424878335358599534294541271048 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838162258019688470053988219502965320020254424878335358599534294541271048)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838162258019688470053988219502965320020254424878335358599534294541271048 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838162258019688470053988219502965320020254424878335358599534294541271048 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b49,b56,b61,b63,b65,b76,b77,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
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
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b49 b56 b61 b63 b65 b76 b77 b86 b91 b113 b124 b125 b127
