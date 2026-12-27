import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37933755179011))) (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309253) (leaf 12644987756547)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 79716807745545)))) (.fork (.fork (leaf 79720028971017) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4342033)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4325655) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 31338296188937)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 4342041) (leaf 85218258280467)) (.fork (leaf 85218258280459) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 4374823) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4358443))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4358445) (leaf 61027123585067)) (.fork (leaf 96210421899279) (leaf 34637770711055))) (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 96210421866511) (.fork (leaf 96214716899367) (leaf 61027123585039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4374831) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 757673105447744465411428859922))) (.fork (.fork (leaf 31339772813363) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (.fork (leaf 34638441930775) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 65424633258023) (leaf 34638307581975)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 65425170161687)) (.fork (leaf 100613300412471) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (leaf 70927023349823))) (.fork (.fork (leaf 4292927) (leaf 35738356260897)) (.fork (leaf 70922862583869) (.fork (leaf 35738356228129) (leaf 70922862583865))))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862567457)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 802244386511778662864833232900) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4342085)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (leaf 4342087))) (.fork (.fork (leaf 4391239) (leaf 57729259987013)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4292943) (.fork (leaf 44535523156041) (leaf 62127843434573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 831958574084535202057401466896))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 63227757764691))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 46734814781461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 851768033450251791294591041608)) (.fork (leaf 4260185) (.fork (leaf 52233044189211) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (leaf 50033349713947))) (.fork (.fork (leaf 67626072694811) (leaf 51133398294605)) (.fork (leaf 51132995575837) (.fork (leaf 861672762837928402911926779932) (leaf 861672762837928402911926845468)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4391261)) (.fork (leaf 52232909938767) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078)) (.fork (leaf 4325727) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 57731139264549)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 66527500755017))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 61030076801099) (leaf 58830516477995))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 62129722466349))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 70927023743087) (leaf 4260207)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 70926084202577) (leaf 70926084186217)) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 64329148555347) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 63228563054643) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 921101138278638931019851006004) (leaf 4325749)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 4358519) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 137997233119347) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964618331) (leaf 137996964618299))) (.fork (.fork (leaf 137996964552795) (leaf 935920755438411884356153589818)) (.fork (leaf 4358523) (.fork (leaf 4268551) (leaf 69826975227967)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70926621089857) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4571525)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)) (.fork (leaf 114912455172233) (.fork (leaf 128106594902153) (leaf 4424073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 131405532487823) (leaf 4456847)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 79724190736521)) (.fork (leaf 114908697059469) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 79724190703633)) (.fork (leaf 88520417976457) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4571537) (leaf 117110136348821)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))) (.fork (.fork (leaf 4424085) (leaf 4522389)) (.fork (leaf 1005271996146377638875499642902) (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4522391) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 121508719730843)) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 1025081454921766890906921844766) (leaf 4489631))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938193)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (leaf 4571559))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 97318121824393) (.fork (leaf 101716168335497) (leaf 128105521160359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4571561))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4489645) (leaf 4571565))) (.fork (.fork (leaf 96218744414351) (leaf 105015105872015)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 96218475782191)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 97318390276241) (leaf 133602945179827)))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323)) (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 136901614297257))) (.fork (.fork (leaf 136901614280873) (leaf 1089445269836591205483652775992)) (.fork (leaf 4424121) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 103916399665325)) (.fork (leaf 103915996946589) (leaf 1099366924296454412649131900988))) (.fork (.fork (leaf 4522429) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4456903)) (.fork (leaf 4538823) (.fork (leaf 4587975) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 140203773386959)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (leaf 4473299))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 134705007206549)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))) (.fork (.fork (leaf 136905641107669) (leaf 135804653068487)) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 4522461) (.fork (leaf 4587997) (leaf 123710025195727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (leaf 123710025179297))) (.fork (.fork (leaf 141302345490593) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474209)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4563499)) (.fork (leaf 4588001) (leaf 127008962797667))) (.fork (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 134706081079523) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4555237) (leaf 4588005))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 140203773485263))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223157303181730225354450518126) (leaf 4588015)) (.fork (leaf 4530727) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 140204444672243)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 136905775554745) (leaf 136905775325369))) (.fork (.fork (leaf 136905641238745) (leaf 141303956185273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4497955) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 141304358985967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140204310257855)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 141304358969569) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 98418035154991))) (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9664815120) (.fork (leaf 11678081070) (leaf 16912449547)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 138548129792016)) (.fork (leaf 10200743955) (leaf 16912449555))) (.fork (.fork (leaf 16912638076) (leaf 138548666662936)) (.fork (leaf 11678277678) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 138549740404776) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 138550143057966) (leaf 138550545711156)))) (.fork (.fork (leaf 138550679928886) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 138551887888456) (leaf 138552156323916)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 61 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 138552693194836)) (.fork (leaf 138552827412566) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2629643) (.fork (leaf 3022859) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3793035)) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (.fork (leaf 32280543248) (leaf 2236435)) (.fork (leaf 2301971) (.fork (leaf 2433043) (leaf 2629651)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩,⟨(endpointC h 8 0 11 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022867) (leaf 2433059)) (.fork (leaf 2629667) (leaf 3022883))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3940515) (.fork (leaf 4137123) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 30670176302) (leaf 32280789038)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2629699)))) (.fork (.fork (leaf 3022915) (leaf 3530947)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 4137155)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 21543632974)) (.fork (leaf 21543682132) (leaf 21543698518))) (.fork (.fork (leaf 21543977080) (leaf 17517478012)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116))))) (.fork (.fork (.fork (leaf 20201832572) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 22886187132)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020404860) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 26107412604))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28791767164) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724)))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 32549863548) (.fork (leaf 33892040828) (leaf 34294694012)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 21 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 49 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37933755179011))) (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4309253) (leaf 12644987756547)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 79716807745545)))) (.fork (.fork (leaf 79720028971017) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4342033)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4325655) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 31338296188937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 4342041) (leaf 85218258280467)) (.fork (leaf 85218258280459) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 4374823) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4358443))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4358445) (leaf 61027123585067)) (.fork (leaf 96210421899279) (leaf 34637770711055))) (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 96210421866511) (.fork (leaf 96214716899367) (leaf 61027123585039)))))) (.fork (.fork (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4374831) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 757673105447744465411428859922))) (.fork (.fork (leaf 31339772813363) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (.fork (leaf 34638441930775) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 65424633258023) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 100609542250535) (leaf 65425170161687)) (.fork (leaf 100613300412471) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (leaf 70927023349823))) (.fork (.fork (leaf 4292927) (leaf 35738356260897)) (.fork (leaf 70922862583869) (.fork (leaf 35738356228129) (leaf 70922862583865))))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862567457)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4358465)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 802244386511778662864833232900) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4342085)))))) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (leaf 4342087))) (.fork (.fork (leaf 4391239) (leaf 57729259987013)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4292943) (.fork (leaf 44535523156041) (leaf 62127843434573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 831958574084535202057401466896))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 63227757764691))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 46734814781461)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 851768033450251791294591041608)) (.fork (leaf 4260185) (.fork (leaf 52233044189211) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (leaf 50033349713947))) (.fork (.fork (leaf 67626072694811) (leaf 51133398294605)) (.fork (leaf 51132995575837) (.fork (leaf 861672762837928402911926779932) (leaf 861672762837928402911926845468)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4391261)) (.fork (leaf 52232909938767) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078)) (.fork (leaf 4325727) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 57731139264549))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 66527500755017))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 61030076801099) (leaf 58830516477995))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 62129722466349))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 70927023743087) (leaf 4260207)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 70926084202577) (leaf 70926084186217)) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 64329148555347) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 63228563054643) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 921101138278638931019851006004) (leaf 4325749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 4358519) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 137997233119347) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964618331) (leaf 137996964618299))) (.fork (.fork (leaf 137996964552795) (leaf 935920755438411884356153589818)) (.fork (leaf 4358523) (.fork (leaf 4268551) (leaf 69826975227967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70926621089857) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4571525)))))) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)) (.fork (leaf 114912455172233) (.fork (leaf 128106594902153) (leaf 4424073))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 131405532487823) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 79724190736521)) (.fork (leaf 114908697059469) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 79724190703633)) (.fork (leaf 88520417976457) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4571537) (leaf 117110136348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))) (.fork (.fork (leaf 4424085) (leaf 4522389)) (.fork (leaf 1005271996146377638875499642902) (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4522391) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))))) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 121508719730843)) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 1025081454921766890906921844766) (leaf 4489631))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938193)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (leaf 4571559))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 97318121824393) (.fork (leaf 101716168335497) (leaf 128105521160359)))))) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4571561))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4489645) (leaf 4571565))) (.fork (.fork (leaf 96218744414351) (leaf 105015105872015)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 96218475782191)))))) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 97318390276241) (leaf 133602945179827)))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323)) (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 136901614297257))) (.fork (.fork (leaf 136901614280873) (leaf 1089445269836591205483652775992)) (.fork (leaf 4424121) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 103916399665325)) (.fork (leaf 103915996946589) (leaf 1099366924296454412649131900988))) (.fork (.fork (leaf 4522429) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4456903)) (.fork (leaf 4538823) (.fork (leaf 4587975) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 140203773386959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (leaf 4473299))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))) (.fork (.fork (leaf 136905641107669) (leaf 135804653068487)) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 4522461) (.fork (leaf 4587997) (leaf 123710025195727)))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (leaf 123710025179297))) (.fork (.fork (leaf 141302345490593) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4563499)) (.fork (leaf 4588001) (leaf 127008962797667))) (.fork (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 134706081079523) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4555237) (leaf 4588005))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 140203773485263))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 1223157303181730225354450518126) (leaf 4588015)) (.fork (leaf 4530727) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 140204444672243)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 136905775554745) (leaf 136905775325369))) (.fork (.fork (leaf 136905641238745) (leaf 141303956185273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4497955) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 141304358985967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140204310257855))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 141304358969569) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 98418035154991))) (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9664815120) (.fork (leaf 11678081070) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 138548129792016)) (.fork (leaf 10200743955) (leaf 16912449555))) (.fork (.fork (leaf 16912638076) (leaf 138548666662936)) (.fork (leaf 11678277678) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 138549740404776) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 138550143057966) (leaf 138550545711156)))) (.fork (.fork (leaf 138550679928886) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 138551887888456) (leaf 138552156323916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 138552693194836)) (.fork (leaf 138552827412566) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2629643) (.fork (leaf 3022859) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3793035)) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (.fork (leaf 32280543248) (leaf 2236435)) (.fork (leaf 2301971) (.fork (leaf 2433043) (leaf 2629651)))))) (.fork (.fork (.fork (.fork (leaf 3022867) (leaf 2433059)) (.fork (leaf 2629667) (leaf 3022883))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3940515) (.fork (leaf 4137123) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 30670176302) (leaf 32280789038)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2629699)))) (.fork (.fork (leaf 3022915) (leaf 3530947)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 4137155))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 21543632974)) (.fork (leaf 21543682132) (leaf 21543698518))) (.fork (.fork (leaf 21543977080) (leaf 17517478012)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116))))) (.fork (.fork (.fork (leaf 20201832572) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 22886187132)))))) (.fork (.fork (.fork (.fork (leaf 23020404860) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 26107412604))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28791767164) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724)))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 32549863548) (.fork (leaf 33892040828) (leaf 34294694012))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,304679413863248780078780418,186104251986542214890497126556064026627,26611551472501694385986224773140487,186104251986542214890497141950568992776,186104251986539797038821883895200616458,22717804197570936019325552790081550,2795589178279578608743152335584827031729545696354209435666,43567507215594198805125342282715156,38944762041267400733681391961640983,42512821916204311943080085215842328,206045106109574001498458168018311352347,180786690887057399296261375476134842397,32886730854116157514563312765433374896712696565794,4496476306026850073976747790371,24502874215652748996693369538678820,225985959915699185630443349819848953893,22717804196366732980586534314741802,22068687851214777970012097658523694,43567269502090665129625028923592755,186104251986542214742670987781759832117,196739373710084838569004015051107209270,4753999269073820604872522731575,22717804196366732980586532435136569,3644650234838908657026756775996,3644650234838908665822849798208,319035490701483669729178003869753413697,24989711405599679413259709092335683,42269670743487100654289191162679366,281811264772426257750606996552715341903,25963385923326578785330459764068433,3644632100508856551023087980626,307072357253233727294579514814862135380,142011240533,285803329829589708031888176537700601943,3288099320137791868688260272216,3288099321908733349556975439961,1677031148742581720629928332301936687190107,2991094064391856910206391095389,3268289863133344097525284802654,26854801702185222375792807223038048,304675872088281061843701857,212692057929625910616795628322530791523,2206991148294064896001969964121238533673771585601999573096,40648345780556591932503439260586090,39674790119581311752153971198857324,196739374274607258476056057037340282991,212692057483891333409445134186775613553,24015492156778941549673108508282995,3624840776063483376198047174773,196739374185455023761037313553412001912,265862232723678548598829126245079847034,204715715834702797636837746145349111933,24015571433298488652639064568369279,25963385847162776283964542435725441,34401264525765547754731697400451203,26936109646286007343011323707789445,2341300876828104719811334990829858818789513,43162096766047774152942870219264138,24989711368122979023220606944546956,220668398816222833402478697478090789006,2308641084901010426155525582032168899842191,751328401830199965595201289394025873053751355124289680,220668398865760987745790957904384790674,43242750948432238402841872903016596,180786690857339584946068513693184037013,29858083935000943687662457752916121,4199373111202938668743448072347,3723878398533908730527130325160,204715715329584574506237204186199101613,265862476172014914599720371986606067886,1505441481507866366797620023474,38944762048520955705410162441326773,50624482917374825577117024631034283305277406995734014407348407,1644360053834124907879560590187592115753145,265862395022569459364472591800288678074,2911758290802637286683556647099,2341300877963929563555027474510490168103100,4575694797429831507103958143167,22717804197572706780649241734025409,212692057483959033993321420358359093445,754363580306989335672810803021516055676202065160179911,2911758289621937579575088451784,38944752137747086612768778280243402,754354809512866131716417206616317990087034840102605006,38944752137747086360565000124240079,2504627776457083889428273678758212391047380,180786691213871151963536491380830638293,334986145461866095073265998020944335062,34887794776707811614253449079099608,244597423595537402833829644264231375065,244597423605431251003163465779297947867,212692057483959033993159279775851745500,41657524977320113908159717963498964063937754140898,122047429718497046194311240301905140033911867412711,3961659608259324773984574607594,285803329997958016003047179914728378603,34401314102605517420796239815282926,35374632025900666463176820036079856,32778869862935596765154592614650100,4575714140242945341170752360693,249914984625687903935524994637622907127,38944762012252738377101318684676344,244587769029903480873579303445681705211,244588337076025290608459886472533020925,370210443416458358808805038768969879806,6147417493274073930853086101038109841959578961566107299030551958688004,92085397986693034139747441500107240608965391683847,44542568424457712653901311507501321,957920064979232636976704988630423006101575012922626316,41945152189828673927506035142103309,38133366589275718217158620500136209,334986226591504507170974256626002563348,32941129103497330688016873319960853,24016036850396227171037260188619031,4555904682500627811459051950360,37321971173552990790660860997407001,2693952182760441666778899550492,3268289863133308068728265838877,4199313873395037688543783948576,200727545010068633427437175704557556003,364893531433318695317189810527848501541,2911758290802529200292499755303,1644360050264420764442064479167539885576489,291121621541477460303176515840265359659,3704068939758483449699226030380,29856974723799453788243500499112237,32453915510860388584745732489613614,2674044785497858175912212893999,904031575804392245143645056591249485087655456158093617,24502874109260193320881697697501491,24502874215648174456366869068976436,24502874146735860711267074377716021,754359194017756354329787078464950736952285780021285177,1644360053834124834132871930343378427253050,1481023850745307100354381416260042962178363,1101580559825538042718301262144090851154053824177017150,1481004574261802928751350709452956179501375,26936099741556029352577140663914819,1481004570367263352856031381048371540398404,92084773446028141190846690888552808509841895985480,265862475865002157194043504385235358026,38944454997077333451023074685096267,180786690877146625427060612515202601292,212692057483959033993285395959118205261,754350425007888804793213646610518458368510330698928465,1644360053834124834132871930343372253204818,289791419692923541869961864077247123796,281815158995077412869076046160164294997,32453915510862602248077773164024151,42837340469862738669863241236418908,5268800961895575607762986799454,43486615319706200879726026239840608,364228917673139742095077090018683916645,366887373664709573840884704139244605798,44461359499843887198057040104984937,44786056324123739816831966687138154,45110475893359959425771834543509868,45434994447018386152554990564086125,138792112494,41944676733798531495709248820711791,42269195287456958222492404841288050,145238626675,359576619450179031825574582286727123316,359576619687892536539913765307702710645,362235075441748863571382196407287812470,44218049870799285927118155486925175,140939727224,140940448121,42593713841115384949275560861864314,142012092796,142014452093,42918232394773811676058716882440574,42918707850803954107855503203832191,143085310336,143087145345,143085048194,143086752131,143086817668,43242988661935772078342186262139269,144159773062,144159904135,144159510920,147386044809,147385913738,147384406411,147386372492,148459786637,367551987424888527062997424648409190798,44867086978116139380684467528077711,149533462928,370210443654171863523144221789945467281,150606156178,150605435283,150606221716,372868899408028190554612652889530569111,372868899645741695268951835910506156440,42269848960903835281478738002481561,42918886068220688735045050043634074,167493437809288859307717168816780906907,42513475589652959781402306807206300,42188976845453308407842385458303389,42838013952770161861408697499455902,41863963074673623860926996015354271,43162037289307330768059620097659296,42513000181990477314493308056506785,167492788613715547790515867301322297762,42270799756893072633023721590886819,45515668438861625791706024665813412,167498630502384936122017563281205629349,44461240662433752828473741698601382,43812342201985809133755960339599783,44461379309302662587322272380752296,45516064608692549449367529447625129,167501875925639862725580610421598851498,45435014256477161523720047385776555,45110495702818734796936891365200300,167502525438183862775128340907517153709,34401264526974030852492955592593838,32941129142186498690547159144468911,32941129142182956915685006910558640,2363088258262086410022882507213735972114865,26286993318058866233089087030530482,26936753373896771997326899487871411,32778869824249970537486459024052660,37159692081219635016118158491750837,2537312830125606942006479476830556836663734,2537312830125606942006184328925377483837879,2931578632419250345192301826488,26936753365434291260024493385879993,2931520601028285667213412929978,37159692081219339868212979138924987,26936753373896771997326893313593788,32291636424574613711617968346075581,3723878398533908730527935631806,3723878398533872701730916667839,3723878398533908756916214698432,4952064843050818288247934423489,3723869935610413541557664485826,3723878398533908756920510714307,3466384448821147227396076671428,3644650234838872628229737812421,2674044787859293618926168248774,3327698894432680633322242052551,216680227991626147812073671582868935112,4753961791930654664802058637769,4753999269073784576075503768010,4516285764802221305012859179467,4516285765982939033117443494348,4516285765982939033116906623437,3941850147122770305940413682126,3307908780684068547398021353935,3307889435804919377075756274128,3307908778618033211142551572945,3307908780684086572792720855506,2753282622960706511864854680019,3704068939906147500674024935892,216680227991626147811965585191812043221,2733473164185317259833700913622,4991683760158784831759117455831,4991683760158820860556136419800,4952064842608042356492755145177,4357781079346364821934611108314,2931567749578026538715247284699,2931509719957967308410813944284,3248480404358026903089242706397,3248480404358026903088705835486,216680227991626146631373964474400739807,3446574990340905884939637887456,3347527697054273456135469601249,203386325559801369744193133627138216418,3882383085170482968103345066467,4991675297235325671585865273828,4991683760158820886948710453733,4991683760158820886944415486438,4991683760158820886948711502311,5051104882929962842485103202792,3565412399737351657696087249385,4516285765982812925730270482922,4516285765982939033117445460459,4575694797429831507103957062124,4575714142308998702820923478509,4516266421989107470946063880686,215350837716757361801984392577199215087,3288099321908733349558586053104,3288099321908679299764377227761,4555885338949590164649665761778,4555904681762703998716461060595,4555904683533645479585176228340,215350837716757361802056450171237143029,4753999269073820613670764810742,4753999269073820613670763237879,4575714142308998702820921643512,4575714142308998702819847901689,4575714142308980677426222141946,4753999269073820613668615754235,4199315081582879438439014732284,4199373110022220940639400628733,4199373111202938668743985861118,4892629212726920901417802076671]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 133463647296852492567630902159456402741313204131360325223289856497736593287124438191191704249146850474419392578700175462233933875240099719556033351888281741781093093456770155926885184556841776428403498401735394169191474620754799825013961934423623656982232433273600230284823455741139666404811895427780584348414951562772330193845419309610751339656329406554354022626832810232693409498418463662183929393021961149402377573784782372849649211546173355829044647333829645131566209859094491556189530375831173671312916104494629147002993498023289480276477260259988084840524000278635474093921261701755381083466371397439845107833250220034181206469925549549763126649384463083245115793657923579963056871769795577945248230898673390279496015289280532295084841740014470991330731289477600446322738125113893466946085993044285081876342352412470187174284964182483592583759752973511780056203207733068352326278738567983026455894961731574739909345337232679084503493840144000080820784565936016571300958245265803527382686328046337909771613293810514389252538001612940249320375157208464527082762029744551149801356558962888721890043351014363313704938069232615496247793647222766674237257759555311529580995800572270097720001950102742604713773304651768056161728168120542037440966195431615009675100355821511588974361040663011331605011685423006065405051723680777500709677018640871265559480082547698255146638539374740231639372828526690138350196131544270387724747739975042324118552368026834728581679021832902887549540461724733566168147066609913669028777333214704092134197228461548739493716609919115294836971811095985642964001714869573066478065670340039827253135929900081883184535222798569901707931301604474558194476742938941584514992898811358638108615128716926913133702173900914652127532901374527173038592282184800170261465709289795085406314491765504546290022596390275175585027418744882945752734060636223989868853949681188143778410682304340292340255150373550454193546412430810383494309866972255467637114429783335177550638004060055279551886125429737075202519633910704295811000861326330964958064310515153851645290818940098755005098236716139073801305407005691763558941837719989706928868812515917638794767789521204331617092740548824972168413839688432337617706250327860756888259058511276875061972338307472448654369365534036516374211591072037756594641890823206304292312224507325622567119043262122126432438414319725062653011181385010605233039032151424496977293523279525166902882564657421455174372881509925910527916042096840596347749705202427371948026373232818675185756074600188760786470401239674862075610096313937981425835792135909486544461171799107938172209632950410567683258768782331660059921395816853454158932969761601039365066297234984443433235559138844865304324804868621952043031254824973404502201709947178103861679121849375638206840493115983155563485645253799404892155143333505698062004646435519758086551149677141786715379047452684881243828813645292473305165512834342353083893542826053759932837867298360206428374578660106253863814288044234948686352988522348214096965841028094630230766543039920959451436872453067921535480316520760740317228469072811475364260024374627246556625113341750455198369265652052166503678846759588493592384325430974715269375060899402789527364383099644434765073492709430643205618455790240324492985038243472702203512452844864402905395991549286528690296546482519129060056796481545561464275283063083514857673100633264336918996923382243335178804187304946593130716049728397002051949489126899091001008123051277798643141240114286111842520663240184646424542554344778702955419059768890275227042410408282073768302743139938412928062774788836345827722173035702887792935108288038044956065596907790858898022121224783308333239170680185298776594145251957052215313366185433327785361249171701803679996949725422271209092622389412779964785470068985843824296548993193750441104279341539010523464768389902833583479356256017352261992530007296474670592854712684932577236751685066579602460703619834600796753909023364608230977154970979010921252414263145482514838046520259311596010954767946432076104681432534894116354631605006410378193369290514211202288429073493674787472132904601416856358721553528350331549217923771683790693506895608857560396952072968529637279592468049531754261990316677728765170418874876493004900036929266254221175799383722830)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4833217762395335503453115126272,3446574990340905884941785371137,3882421773158037992859834126850,4714380351523042100809141457411,3684259480983130226464554357252,3406956073380423191238185062917,3644650234838908665829293298182,3644650234838908665829292249607,3307908780684086572791647113736,3307908780684086572792722690569,3149471793893482829642153792010,2674006099871630507778622296587,4555904683533591429792578015756,4555904683533645479586786841101,2931567749578026538715785073168,3248480404358026903089244672531,3248461060364195340917863092756,3248480404357900795702069694998,4496476307207549781085215986199,4496476307207441694694159094296,4476666848432160529054062219801,3644649025913053013600563106332,281816538684205374286563181400411247133,24015492156778941549673108507726366,26936159182022499016046890506031647,24015571433298488598595869039923744,4753998063689829875798022033953,34400789156790314666822143133880866,29856974740725743464459209144701475,305740695368295163999969028906449015332,4555904684271605314527447880229,4199373111055364716153771659814,34401264525766285732600836907078185,37484418610013882726389100929552938,38944762048520955777487549300511275,26936109643868155703786464212029996,40891863459700451058748290502496814,30506011840789484866328297576567343,92084773527703884863265257419763031349792543216177,92085397986693034139747441500107240538588326007347,754350425007888804793213765458806858863089866888385076,265862475865004575045682733644121641526,25963385999498202670148235048260153,30506011848043777960030395153748539,23933897005755848159244089678729788,4549711394572603867728902718383357571207631421,35374939035030261663501614721929791,532823310404133993527552243404707414005307277605704257,307070978079102120403826332645693100610,38944454997077481061004461380473412,270518343732589668341019509247944036934,4516285765982939033100798300744,2341300877963929563555027906908830953804361,265862394982955378107340423002442961482,1644360053833649480873969609304776561332812,134471353372573996202513605735724408152606538601038,46824844568166357213403919544555607528715534186090805096064712416996233812,372202987712335879953086845153663128151,34238985495089327314007140776120920,285803330275256584802972368094839116377,108163253709872121097190598311940256327146248868447,26936753373896771997313699174060642,2945651667104091047748243394139368204407396,265862395022569459069324686621476655718,265862395022569459364706811967606887015,30506011840787713996911619969028712,37321812696675042520708286523019882,50624703596732710265112618263796155238288601334319262392521329,36997244631460116396829827500610162,2983765290179405879533736452543422752723572,4516285767311230720409044390518,265863855375867962913309200399693517431,37321812696675042628810070742700665,5531221893601067047596593882825090231511880316,3479275619725248328983523385117586881175982718,3308021213146746178520289317503,305741587804218826545941785975734964865,244591987919657472651178308204752179842,29856974723799453788243505062515331,38944762012251852933385782236811908,1742373338559495459771904199387447418688133,30506011840787713996916018015605382,2341268975356205881830385713793776831861383,3961659608259324773984574411400,2989207810069971162606565849394205813510793,10691898219928642236201644911470497043993705038148045247114,38944762048520955687397962955100811,3054542024518791347591533774021105310110350,37484091789007808107531414598554255,3288235946907562943266064568976,3288214172222996160144994603665,904041075565377921909525143115272847847696676619227794,41378641290187205579067107781087893,3288235946907562949865550254742,3644650234838800511252675728026,26773880095735248403402004212552348,41378651200962255605644567039120029,41378641290188386404914592797889182,41378641290187205579067105898107551,92084862550995648721897836726678556756870822761120,92084773446030799646838260720298616123962456674978,4575714142308998702786828014243,38944762048524497642419495325668005,26611551471292768566371595600466599,40891873370475058129219219137237673,41378651200962698327502338215842475,26936109645077081523396694264648364,26611383109028836191610010159289007,32453598578867518377523693843092144,41378651200962255317304222540075698,40891873370475058129241213127889588,38944762048524497642430492320993974,3054542023950636290681429926095602449257144,5620408538847735341439116704470729969573630650,3288206923538307164594506207931,4728248030571272513877362856824835262816522942,204715715834672574343773432228915319488,1508662845085271214582559302922775101884697085402550978,8141586134879372922817173994998779313848241154857617167051,96427611856398621942648690879728451308285640972216541248885454,174443973988401363246565036099699655027577094983116954663274222287,2931607645458329475575083897552,4516285765982921018718397141714,3288099320875715681430851162835,43486476661956663344217073532375764,32453885830526723783090145503744726,34401432944849288871359028661457625,37159860451945310204367207345001179,372204204676720350821865744806572004060,754358464738950224799869058136356795891125082052760286,3010985880984756167358117976344336118190816,6179674599529399389135173470006755617326754517145798709985,34401264526974030852226847739253475,3005541365629554977841714969202030754534117,92084862659901958901055919439085961353863353996007,369546073282943220349425811689477051114,40891863459698680045196625290433260,36997581374121130480728698708562669,212692057483891333409445156183183168238,32453905642403350847595833979310831,24014927625896553688260121381278448,4728248039213607473803321072649480717419746033,265862476172013705378482625205320028914,34401264547527393225536329593557748,36997412994932236667391094057833206,91603658993155865830974073723526475366973321091085543886328569,1481023850745019875295676635358312045744890,4753999269073820604872520536827,4753999269073712500858944393980,180786690887019922300633359198328099582,269408099156990343750078204944663368059641247310123775,3666789717468756055520180534594975302442822852179804280407148453794563,11240909647793338245559957897831933917141209861,4575714142308980684023291908871,957917872726526151593719225228767336236571685521855240,4991683760158820886940388954892,34887794776707664004217072038155021,265862395022569459364706778965074809615,37321971167507623768772758745551632,341258444614200906683808091031364788934652587824747282,40891873370475058111207019651011348,268524501917174453772020434195156177686,285803329839493228493781202322612228887,303081509101040877041981006692003091225,29856826164950110498593756398719770,29856826164950110480508988338770716,38944762048520955777469957113123613,38944762048520955777467757552997150,41378641290188386170687825192129312,16414829489969283978913743081716961676645405473,110287305129099290934127119003075736296968745430633042004546338,37484250253796350409202527539335972,6179746449874856632377844199900909518799882481691428524838,30506011840789780518643240049316647,10544766676478624438165159962418319496776630366195948196648,212692057483891333261871203593506689834,134470283546630348015702813886870229444198434116398,29856974723799896564157659196330800,14274088631969260120979044229685797069526143798,107672989922924603427946649144337168615704443799778809363174202,180786690877146625427060645501893612347,2931567750906282192812317610815,3248480404210543035688134415168,24015403015424558925480083706876738,697754600885477211883748728502318361937412927596475701243161383748,200727545010072261828227523482348884806,3248480403915305045320213467976,40891873370475057840984440107078473,14274088631969260665719811098101734046914876238,40891873363216485354801648857944911,43163374320168316665386566115464016,341258444614200919313745958197302217302307576102359891,26937228840794848972137423902774100,26611393006504373730557868005102421,26449272401930183902095358774317910,38944762012252443247225932884710231,3248480404358008888690196353881,1101591521132577405905987367026640840396003506485924698,6179674604279636614940588084365065518103939430009209230172,4575714142308998702820919317341,99062616926,2814859607507293618933214021940750292456287,446096283949101959950209890,353583896776798888393265819896591225700,26611551472501694385977413647635302,1030085803425866628615685378921,10740632773195657714445491073743964651038290835981585552234,244591987919657471765212080543328801643,754360656991438892249641469608227899271229415108776812,2337505251030925999026462626671,35537218121318102842157424604058480,116933334073062274364467678859900350938675508712305,4575734691981878789866722366323,41378651200962255605622572242146164,50623894319344840063404282119353595254617918167043626877457269,41378651200962698327495732555649911,354245183993966258135752028319805182841,1611651070329456825902422628406545120236411,26449272401930184010181749831209852,236968727547448260767086522290024252662352056466834517009813836673,289791500574969112473386972039515607938,29856974740725743914823576639247240,180791640716103037802978328794078909322,14274088631969260427988173972460105244508951436,180786690877151461277913056608269046670,269408099157023010857464874322448136472502234062623632,362234832558000212017263669949102101394,3644641772358171363418626855828,3307889435804919377075757355926,212692056859965925798992848436161450904,285803329829580036330057194135986017178,29856826164950110480566163481203612,269415772397458143863466829732639541073837354066744222,24015403000916416018380015402783648,121319087369427989526499044688662689905019254313890,186104251986539796595883853344057594788,29856905399158139304706844298580902,212692057483966287548203085933189698472,200727545634048443732645679314963469226,200727463880430218673145489740817437612,3644650234838908665820970750894,24015403004543193405155310282380207,993845963730354090201080174089524756296421469681980336,265862394982954168886535065768265520049,51227329934146511072095737753639636445397044492077889541215155,212692057483966287548203066141443101621,157129178440825475785569305188822543174088672089015,206045106109543777319787973784808133561,186112365584253710502917707556035236796,26611551471292030570492455897830334,25963385847163809301628271050363840,180786690857339584946068513695331816385,212692057483891333704665103561531364290,4199335634355046747838459712452,877110178063228910823677028420314276625794020487827351708916356041,904041075565377901303083763644125965554756691874288588,186112365584253710650491660146248520653,24016086405474498940258565040116687,1101598098692527218811876144030529353169053120180229072,24015403015424706445376282910921681,754352617260279466268284834290062411266404088234775507,186112365584253710650653767742064432084,3723869935610413561348873786328,1742373338559426193159471851272750301713369,24016086481643909323871688017056732,37484418605178179447921781963690973,29856964829951874786206165037913054,1287202962679106736687261877917840783126101621098419167,24014927634359181999515119844037601,1524632498866206437547954952149249011487715,353584464694173729691511836379152716773,134472424156832547780891244640526476868786043491302,11240925983341441521007394059237973753093755880,353584464743682867896637870471059149801,34401432944848993723440653826003947,34401432907372293315395946845311981,3723878398533908730527935534063,27098388727737259745465289083917297,3644650234838872628229469377523,29856974723800044570455812294874100,196739779833647096794409754901029819382,24014927625896258540359344638301176,22068856289649154070303106226590716,11280538133259982205459231384879490819300824061891489928189,206045106139284562441307294615890334719]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 628397074164044126312106179413792695072367319413117150430464419866367350260657459753014243136866927660545081126583605319150965885558785508650376761464247330426253436505896021037333413101621503180350574178397406028085603546404882370089545438818273175084565724528302970422469831229635726404941181025691448578392692073812228810442835099936753878871752672511177023581420383453549393474496029195803256698695276714498340190061082583450758193087811834769234352079413915095387214915297645066806696072900546382040986693834807888455696224575959959027953433080405646601482948492521831078576785546746982171859223351138208837123027546659456887729296138359816205111474369634379819440381290605915640456428884603951045818960102858318354606614010006873093201840529650105646243302706104213214731067243745518698042112191319221278402700686373481470511496712291575264515155550924256669397829810261924292114476226937468650689989837321242717950718931247795086611634333212312742127746447323782055301205143272381591679057080720541847938032444131704358264627440831654518226296062524440774843451999177990828894604979073448315889078445930174041093894561985632287869239645727298319098585445024389519963944202926006255893344467597207518148998763778309455935025181097343682815321711419591689391368680453195849272428157608308509142816211422976789821499742742991504478078000058359244341329153921007783443891666108066773376943915156837152776071118984938155012585000882307060682090042162536749383205917441467591964935253042651394576602331876045602699480960304796811800119685513542773449881683335717822449294354467235876573636157132229029526565915344390995464969033107719225201247418853953874709101627401774773704994264603198215650709356810357253483332618346316488733558473249574502064201822042794163686832369731363548679839083177371249165927624898839354222104347760613094482443217894857242621806550008959965792427773855253876651514832069170781692395747292270219332422586872608750982599071193776421834325894307080729460542759752330774201151295632250828976775587715551327015463403348874953820733262484985910513382204688486518882629977503201823334108864360120239158203616945361382720694102201015663353380846696717538717846629816370987954097552824194208323284743834779765163608812627509939275834942408520611253071087578691088539341055354516575796169419529097162597810544014954576073753186312532329837875222258560586560307263324641602765468155331450671115453690194515714092020570526560625420246908102050210788490111759064445445459689390361278596032670556530591026907772762385863862598278153474315923819067623151597382794611884133212009468879779550986002408270333521924479123404449276308925291756384047044068415305980609216092669171617314733560422171323960233962290984648618024645239790637591685257682062371790062640148566404712029871370163218220841317235022602168592454525923446727510024356374251830024084037595744770572432550893620514731414231679134060175657308896420328760778868024732442403926093450763211711663372645825650976500941688374822808827817869059853457302966908332177747089317701032485122401933919968246735529508422003693038862322956216125469152832343282320474739046840939472107297063960711501752471284901929332096450594770060430959717347282796540058670718699706041651994788695572288307352014992871913959202525608071365970060807222334285098372767913889262650526350613680117870833006848084169485349957769439610003231380121376635583040989602553808458116710647496328632813103668139490280048815151486756480064448247287104464996899102852522431078207968268918668060856221441427359005925040381699713352198588763694578094970461957203959120087108103030269693089842536361000275956539721861335270037624628510761678617573685284668086299544286042681453229727296030209891814116471119175687344501095687954269089951220151573664273220541667408531397267318336506659459500039170635610640985082510927492033585334754274846625729423262429108231394965976372833470792187009355586660789833270795181462752532801991073759776029425573464648569754732254139650106401748192878605783955678576182866188351012318134256508426974746789470690295546414)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [212692057483959033993285373962979152896,212692057929549747847329938333034877954,40891873370475058345392004472247301,212692057414624720386747183531369600010,186112365584253710650473645747202167823,37321961263987309521768161523143697,37484418648699361344060452782937107,317041323822775228606991939378731684884,32453885800303577860326058170487832,309730570083692253662864297964523623449,289786957275600183955413381805773591579,350936555684355638941192705867319153694,85175122178402979966277920959755659419814730821667806757032992,24015403004542750683297541253534756,12489789430711962809576680876328945417437353001,186112365584253710650491638155479389228,1524632498866206397653403066996072831915055,354245183993957794326849152608494523441,180789044280397931634582743388680098867,1524632498866206396442411031896805045703734,41378651200962255605622568215614523,212692057474045842272445438925550818364,22717804256813466701143979221193789,27098200556015585089220392424805441,206045106109574001941288112178397484098,212692057483949362586764518720271717443,3723869935315211557992236618822,4555904683533627465186666746952,305742318060122840006759277675078358090,29856826167367962083766625080087628,29856974733472189069193388112516174,106266036593361150919302106088747426917494918754504456542458961,10544455382109076673905891772342315600013887060792345629778,32689002921395632641715080909346901385372881898038893614646134302807528533,3307908780684068547398826660951,29856974723800044570455812831876187,353583896776796470836774495817057768541,1742373338559426193159471977393331077387358,157130338433517982908890793244296364134971775292514,40891873370475058345392004471755875,289791500574969112473224703885473125477,6253336173601333798580968969486533119197025778808425124966,34401432944848993723449451261203559,200727545634117359588183657859957331048,1524632498866206396442411049915598380471403,1101598098692772232085675073997324750437239440982709358,4199393661761154389335370634355,3054544022498634303661103000930409452016757,5001582437684888402318904398970,212692056859962299464381969707792602237,24015403004542750683273349849846911,2693930422095688636439908979842,521084219304177479263851654,167502038204720104756529083238304879752,4268721926163225460608420025485,40891873370475058345429388673913998,212692057483891332376283350872844178578,186112365584253710503440175699204248724,2931567749135250637747737105557,206045106109574001498440136028421133462,29857420400348812579478538015904919,341261002554293024030921568975839101802558325117785240,22901638208919703165839847367634271512112975082692690523034777,28315135193648142646317009315632282,22068687851210498055109441380160668,40891873363218994166102640828257437,38944762012252443193167342312887454,92083256755770595812883541092527299330994591372448,396258745804447006292667968722012533611632607879777255232276740675461762520232,26449272401929003310474641363014825,26286993318060046896767398479762606,92083792115220801366359102228858259138560774771887,40891873370475057822970041060332720,196739780002075849433127916062397174962,180786691213873569667601768049503638707,3644784443313814243617940182197,87588030217655070753096994788083910013857191719993383797265594,40891873363218994328232227413595323,4991683760158820860555331114173,24014927624687332720740317417149631,24015571418791378817263514471896256,904040344814216246511890287541567807235314452946588865,92083792142456683973587307149743086726520095249603,30506011840789780482614431218177221,5051103673118321141768980501707,890269192840706615316910423501282210260344936968121248753152562381,29856974723800044570442618959860943,36997413005813749779671864846849233,124973288054772129314044995106315892746641192981718,227315350190566762419493051415436924120,1742373338559495512965968572126225486583001,50624654580822107107359796601112949257838827659213738451277019,27748455833809861944499745350948061,334986226650931677227887804461715559649,38133366589275865827034436898886882,38944752108732128964166139625084132,8337745602109650680704092812631174513895288694544621737192,157130338433517982908890793244296363937059412677865,30506011840787713996911622384948458,265862394982954168886372903193915430131,34888101777375073651259213396514036,50624482917374825577117008678594443123362216453069227345974517,265862475835275876673440246468148991224,26611551471292030678585444024489209,196734181581598239523011006544671970562,16414960158396883624308122157462081696673568005,354244615838900884223001227105633670406,4753998060147964961446329062669,4753998063689829862592607720720,10544838510015920517367606911927889308295622031623174133018,3248491284542811467755845096732,216672439516622949071969156922716820766,41378651200962255371417799433360671,34401264547527393171484336630306081,40891863459698680045163639941600546,16415090839457098117784571186990484716367156520,265863855514566812976890215390985590062,35537218121317955232211248051066161,40891863459698680045196625021539634,40891863459698680045163639673099571,4753999269073820598275452966199,351586728002387962581041538487933834553,40891873363221060687869446086890810,37484418617267437644061476641084733,212692056859963508242483509958655382848,206050380169896251489713039212083451201,3248491284690277327364642051397,269853729784238993444178462045403747654,5051104882929962807292138591559,42269383506330724808859309045880146,37321971167507623768772767603922259,3049095516132774056459739129932759820211540,29856974740725743986883362989512021,36997581370494795833821169830860119,186104251986504738041974677508349728088,343610791803286033674377261040223229274,36997581374122901314107782398743900,4516285765982884989921915049310,1524632498866206394024559392667546696291680,22068687892318255800852101250422113,305742886036893412206410317690699126114,4536115777825355249546074101091,309730570083692253662900326761542587750,21905774902143333542426947486848360,21905774882800077508576728058008937,32291636405231357677767748917237098,22392612161006119100650665973749099,23853123972658047252902510973785453,23853123972658047144816119916893550,23853123972656866553195402505590127,21905457970150020451226353882207600,36835133924361464179372770690438513,36835133924361464071286379633546610,36835133924360283479665662222243187,36672854840491327065958419338990964,3288105366537777359709937374582,37321862227575093261714969347921271,4199373111055454801342875604344,24016086405474351366305971874010490,23853846944154740722340325673244028,3644650234838854558846250685821,186112365584253710650491660146248914302,186112365584253710650491660145711650175,186112365584253710650491638155479094656,186112365584253705927692809721606313345,186112365584253710650437616950720075138,186112365584253710503440175699203462531,4991682551232965217132359685509,3723877189607836879129082041734,32453915507237153225034192329905543,5239044458524485725745940960648,5467047891128386208109370938761,32453905642403350847595833983243658,5546266388730122256313482352011,5506652307472990087516710376844,5427397541800995218319548552590,5189555874714732338171133433231,5556111869978225804651614344592,5149944211604387308210647143825,5229172374118651645804191094162,5159874335076400882013458011539,4753998063689829893392087127444,4991682551232749028954397742485,5051103673118555368540612793751,4753998063689829904389082453400,32453905642403350847562831451166105,92085041136650255401567562208035560173265143862682,29856905399158139304706844298483099,212692057483891333704665096964461598108,2693952182761000181303219721629,24502874146737336648951355551454622,2931508511032147689380639905184,4199393669877974005338281743777,24015571384941455814010702051972515,29856905399157844589160423312758180,24015403025097441167866622859056549,184769669206811952199750694872654386598,24015571384942783979584009139951015,34401432944849288853340232105465256,1617136797513395243755622209810845401191849,265862475855098636879760462186579236266,265863855375866753692341680591165986219,20447085624778303561417033802192300,20446610168748161147707222080230829,20445896999212123640973902074779054,92084773527703884619599043608176150817565013054895,92084862730686008700551246006777682009431264335280,92084862730672714473234492934260305258058386118065,92084773527703885187783811078189758132948563793330,35374988619123491063346348387079603,16415090839457098117784575761783014996336186804,1524632498866206394024559410681945205773749,265862476172011286936547585587996530102,180786690877146625427060645501893744055,14274088631969260427988175005441735774836397496,38944752137747086576750978258146745,65041908008317137881781279712488697998692856206778,16414829489969284127477428128339126327112668604,41657524977319446616675792362226858838780171883965,754363580306989335007061059558211771195289048732014014,754354810092729078972239756392219911877909099294102975,1611651070329456825902275018425158424860096,168093117077052328071880808247320090990790454646209,7258737057122080703489258609868433478887656885885727774146,116933334073092181426079129646202085038728600098243,13471261792859105785240637401434445707944924613,110356576607101797108096330946540970069349691233734,41657524977319448158416254658033963592196535981513,134471621232004077869383223513994243210203210651082,32886730854124797821054468377034102546341315057099,32887667528986589827083353238847600211146114700748,32886730854128785505061630166314469766647735489997,32886730854130114733037608041558843518106111940046,32887310717063413337113088666322112093838343509455,957909103716947191410707977176834039758159244750788048,112692709998329668448637718838053950148885878452369658799986130,1287202963437332084736957993318950218541094544068842963,9024291662491080369175492068733470661752793429391205995988,526620921916757884517782683504805310370414234925238880529748858325,447606166683197760683615782468577704922341420401486074406953391576,6647326245212231130,40288301559726196495835,27422946905149825990960751887619548,37159692092101738298115086899844573,26773830569670458128924066040616414,43162017529416284924488251405866463,3644641772358171295239509677536,44461359499843887198057044671305185,219331625674938512720687923119402358242,5546251880586926886283386459619,25963385923326578695254068902139364,4728297049178066305686955455784187424462181861,4728297049179121278206568344148675895746467302,6179773386811445075262088781458794800256097912710598890983,14274088631965609663631308454577677358383535592,993845969037969559076463646693601009167681156938831337,134472424723075037735335410661342324211491171243498,1604372926958157698836743419768482128931013011853153771,107068426675780922542468668416746737300568774969794954109490668,862311481966456641026256861575338835238032302225819112693119129069,4753999269073820613670762747375,1524632498866206396444181937342273229657588,26611363294734209913816903898600951,37159692092102476203906832300873208,6228162395072093629940694199987681410137760250008317896439607144093177,304671740017608549830268410,1524632498866206394024559572811529912358395,29856964820279139541230102888486396,24989711405600417246976269611570687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20921476754867579111109276529230382531352386137229427134879329463185212055392687333685506320147025758349926951425843891764588448777127540357714501200657754349662686038684175291961250341935745488219576892500740924854747449570719097429930565585349357838273378016781121015860727835990738093651459867644973405662745987516922652737710234519295760120303324498176548011511510050074539771300766941062907790674771367163042134858000953960239131687061134537545688178945988640285225974414712703704812079549719968281581549030904651431710152444504609149026390759949872345291692778918503618587418775793900354042584934974377962509250650919306845346597462455762406059175963174623384631490236302301256916535186217550101270088928083825270498081157491614154024631244841906384687132186006821677227962986211651079795486477909059918795976240312105513694870986192512907002530148266952907028380803301052223553582264954905240596832458500234878358816440648083008025499715050768469451485050761418044881046176036827670390418570925446353991634564730260938718083713649444098684790730624483923478416655316175195366318805162579325405256419851106208660246743533733193954861665173771978877410238575907450336146268111829174922088689136190155232547868413948781819775959419529308296308278509936046976632634295511573852069338457335454145946964621486675177308762180726433638512720126578547477806478776983141381622099346652531784841942200220769759093952154418516770411866656074381813097330635069140246476403779155615020538131513766051706713865183202750068037503244326292182052056273349911063499233570758297258850060060023247680089712848067823236748113706652125488885351425409908630179713200576893232135192139690352841363272739645938347632150203436823598963984299576847665791807336631159764985230496444529320622166052527081419710093020776687071030923525788229084453197773042613738210316094443080521508097260188290633039184396547341840692272550409182135070529220411911614945517413152274081864035928012829236639577410081289393677197903144678654305644028105897349439687493785438723781477660841584965895056460032287302335192772573685698975427356078051353637273342686891420282462670087574508286200675195356940047278836977252554374541418866141301586378012715483262254405872548749375181902754984254486763419629546419543301799238939173418423361188506981051673632365263477477569850310537589559275503500024101802261232236610147701871335045082764454452697974607461881399497261168824873235794217600304715121550781772141458715041899734664988013121029479831712770960768960758375540787717174803142630557584025313362931402713537547173746871804408683396708541205734760717113197334191122589779525915459754928938018048571914562902516278289390239849742041116786976329572819009905099492673722725821111878955261975064341606429454264854481817695282864906936024458777245509102939816000014061406904126922088509216269031334005601626488250306795417607604097640589003142183552893194072081253787495495886490643903539898427794073899932247477803853336704556941594680944749519174411650008227580529192159335125594036442705399818137153065944276380419996729487786094793577480478260354583021489071529194997748217659953425816844473943676643029487299349136891617325645463023880713540945640797094533838858396435806457555107952912874903067436615303247931165042853326339958640455365474159419175155751790940849408116094854800040696937156127902253246185349306413757362484669319572373915143128916651741797018434491672722485734843914743063027309314753240981697731170336668971556205348081327288926206133865513609996448399978530635042430930989771309692872784871171384817334025822002562481707222274074212455138403980524279794532968391238967251472521792170278492296704159883451948740185083606512450611575237542178099146685644457963667824773600940146214945465815624065817275287683993842656616000586400602271601035797068208263953973255100916134380289961387005625969965408960436830852785995345392775634363392901323956338074950553595079800338575478292551500021523727373636331910175732902519766099448210197921495222412050261834398534120852246561811061088078025037244445523004401562790212370509254494096877262750150)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3644649025912530536666133599745,26773880087272767395863820668868098,206045106109547404097246817672332252675,309405621601275018423744031834766581426106224663329696858245243766698917598729,47371851284030664316429,26936159162678652884555691091957263,30506011840789337598651277476894225,890303139406834701552771751472047923181427151014498729300128601621,999834466600130817667909504981141722675341968474740249,244591987919674398055284646012853327386,212692057483891333409246967007078290971,24015571384942783979584009139688988,36997581365657911747542756737947166,180786691213866316260023812696817538591,1524632498866206437545889078891999907812898,212692057414624720386747161535230547491,304680153228277177519576612,304680743416115494377625125,304674839449082445487805990,1742373338559495512965968373952445229602345,107070094150657060350528996536728050064334949978764607647716906,2613538739583402997709335349766056466322988,304682514447683748802991661,304682514663882919195842094,304682514663746579753997871,304682514663869725056308784,304682514447547409361147442,304682514447670554663458355,304681628967930617632527926,304681924043765008807892535,304684285227006443630499384,304679267604408858273257017,37159692092101738279995128829875770,304683990151172052455134779,4714380351523042100796253967932,304667607748874417678489149,304684285695328028318897728,304684285803414419375789633,36672854840491326939714692990801474,304678972456486086734386755,304683104599356929200232004,304683104815529711314015813,2515536753295877701611893962308399749535302,17841968310929617843360738850124920045288560199,2177974647817043542611947248798174491842124,2482867651986213768310643004801319013062222,2177974647330245900247975314054124210230863,2177974647817043542609733261086001481160272,3005541365629554954867992271770982812096081,2177974647817043542611947248771773325907538,12132977521493746355425041868187851863735146067,92084773527703884619529689950133077192996951594580,372204285786550513659723744197178955349,2177974645302004910865046447649219955627607,2515536753296194613051696908370048096540248,307072114052502294407260610101258884699,2482867651986213782816719768465545846199902,17841968314917301830715486468944454018352420447,303084430005719170462489519218013640288,2613538739826821623515131243633750286145121,7185240484478954024699622166926231015307130064562773208846592857183842,30506011840787713942824443169248868,2177945402042579981707936028535229224818279,3054542026466140383046218087987725807261289,34401264526974473574346326309705324,4516285767311230720409042425454,4516285765540217175348414256752,24015403004543193477223899436586610,957917872726771166196340265089409001712146944822089332,194388282193152994547390525596022648594693477373558,29856905399157253806930513155888759,99389828180382568542418608468330082004716763584126,4516285765835365080527230211712,29856974723799896546138862640338561,29856974723800044570458016686970498,303084430005730052565807525152231396995,29856964829951874786137994779203206,38944762048520955777467745472910983,3941850151993125098955074541194,11329572009006953638640625573733392176037178083540849792652,212692057483891333261871188200075466382,268524501917168408700146433696177460879,32454083870705731396463146419361425,12489789430711962809550080080646434338296272530,40891873370475057822970041866032787,9171381261204932511828412091348095080017296630266249025173,40891873370475058345429388405020310,40891873363218994112033057020745367,12489789430711962799670738430743983875718125209,12489789430711962799656231320908608325621651099,29856826167368552865978945466013340,204715715834702798374653448307358865053,51227329934149068833760071572769325316176123674322328413378207,38944762048520955777487551448225440,2482867650606851451682711780999315868489377,4199393661761154384929804752546,40891873363220765341770690435192483,212692057473987812062000308673651185317,186112365673419248715227056313089660582,11062487351322253089309488979098320861083539111,168818069696512337560787184824859945304771413546664,1524632498866206397651336869530230776370858,50358538697723125897090443200653995094640246057456646780096857106515105453,108675438579187818717323767465488035768119790342804965926246063,167500578049527070769899166919892047536,20447006362761438534693826219873969,20447006377269433813784914374825650,20447006377269433921871305431717555,167500983806663910856501515074179339956,20447006383314800871693001177831093,20447006368806953184568901208774326,1372175370179237800528963481608037043934903,1372181352435643098929260732647992895870649,167501795112952788819752311604031919802,20447006377269286239832324698412731,1370957237054382751711597798307469018393708814160762556,167501876242591202540990276461815797437,2613538739583165305968680361026623908484799,167501876391144008141093971546650056384,269415041646639487052476478322663701749358368716330691,319035490671773108048405071107593737926,167500983747235533644998143027856185032,54455238902939144787659,304680891188065929563772621,134469391152020434022850906368064383060078037079759,304686056654878271123756752,4516266421989107466531909113553,20446332821815833616573721490265811,539749802534864178065166094441533040934784957773570086776877455060,167501876123741705214676082296451634902,50624482917374825577117013332839787276895869747377621529138903,24989711411647997950219589423765210,25151990495518135063633940775212763,30506011840787713978833449515783900,40891873370475058327346811852461790,12489789430711962799635679138838955297178031839,11240942316894404649329824191149957957310027488,2613538739826821623514098226055782504732386,334986226650934096555464726796526425828,11770930726238455742492128213157137795812541453980384270059,12132547385307178685761299984929150615064680175,461387378545776087923487855782956666086668218558594220863776865232116894242549,1611692277777005360974625877465970197632760,204621648580040768356577621184374288500163381466875,38944762012252443229196140943808252,1524632498866335186943836163378334034564861,281815159173344406336611280158658565887,1372169388653326091840809323926851637647105,11419353714359808061744604094665748332825450244,13462195190891717681207636539852358947789666102692882028296,2297891170954439507351533885195,167499928735060728198413509519644825358,167500983747235533054558217481074677520,13756434334738458920286540386274510658540712426056661735188,186112365584253715520990592539583321877,4071238286630619837700772660960512985102521443266493937070279432967958,2613538739826821623514983831916300311336740,2991094064390740015298436863783,1955781342419169693100459608663012210001389156283741245454972813427161213587858709386735556401,16414829489969284058152785928357830932761712434,92084862730686008700551252054948627002323409704755,319035409542134692260915478464971937588,167500091311286483508987324590247679803,319035490671773107753040889792034117438,1372175370422814910469214024124880583530303,307072114052502294405927399461793273665,5051103673118429267748898936643,304674101200973144989669188,38944454997077333360948881503819589,414714558708472822572178566376978109125200013246543505658426562374,186112365584253710503440175699203757896,167500091311250207468509961512334661450,304680594454737533545387851,186112365584253710207769802377219282769,167500983747235533054666303872131569491,2297891166231496493352251135828,1897365581362217275594136602065860454435047312755798552059554784339177156825880432,34401264547526212615892416237639538,38133366589275718217158603318204275,36997254528935653899748888864331636,16458891953818143886143477998843833996336535418,341258444614200906684619427034428554374291904668997499,3723878398533656491556548155260,37970849813664483375029323817424766,319035409542163709137169577758471624576,38944762041267400769710189517477761,2613538739583402997710368241333394634839939,108163253709872121097180694791625973284947055875973,289791500822561956476607513468725761926,20339651794435860019868413085127870869737445256,6253336172870672166554119499419330143194882737910092928935,1372155425592685835857123173661532743800768,14274088631969260596406049230316813130532427771,1889954887098862317087630904243212829814156081341168052611276826783293597869512700,7871735273467499463063166494274090951056366017488569341951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 377182841688838831819855565398642242877917592916783887339562828974440098375535744952931990453569884722697381304007768887776559333102904219149842157924633795315740852548237480542137889040167487054593851360788305313614889330557867085979410380645074254899719137893563574172467932581007766609870386682070811855339971014057077137253626337686381165257181484132795978231518860253747186526065602926982872604643174430430531681411476142777363467686890585884578976726912730801821035091625588975031466062626608464984142458813214136537938673832817255405245424133936397480301673151135432486821283613899986464020808501318462687991053951371745544562326607531695717943307825799637470709357755927917106698446949896653597058016078205986729975881571284886683690725117409932832881197394011826683142825804051225748715648194737838489877991752003730925584459387130603548759667593821495701331275074226282414293164822861834471143398369067138877548322626695980734338192534647101013695328692377873411527890040624015886347117802743696609129699019369782726693759877854408277645957661489076880120576319117593948968866125163800719537802479562760764494800112554511504402812492158583055355093832366456675720567689349980401193340963420376026171238190875709375268188433056397678252560420436861764826923639884497372729748742082580265808188421909842981617326920909924168745457683296394831600316385308024228400942496197730343083952469823207485402448359683206435623874782438098894058646376503713295182004697084112403552368174444261466596685947947602143641480669984705870686861872122889561247362034675721566615186087086902697108289088918198491903416870434486753150896469825012017717286520275663962678574595670072134960748624348672545341825659038194041603715343044730141997649227396009863481745716593784501431508705802783847301861717396905156222083498784503513417968989736423415585766847899024203390468770785596094805263190719408407904496443986196958866625689901764132828480313312307396820986283966404619991111537461479032056114733523273687848668614743174792965749156470858345602425620881893304471370368714870072906518561877512719720373996208532271578472374346189950422788730168603857486978882060481900320979913964881378894441243308060137971951086224870329726456562864879654477540530021313531239730076178422663263784279396331494908550328354791226462814620586183169594523915560841384354133744981334968257877167373416475012885582865056763271692892753292146506666870726741493051724185225491066262732245841067572542590379508165343777576618669009186475208492178947480043973545714731856380459692180082669705863382791935848758389581354298239972096576075466730954032402781890791742432462979032708111417994563775998075071157780266942008986049477664718006000737642169039059647577611423288741718221901653939561077344726868831072009904894383117826442521597115835441743374202138557256520715099749224810768103593245235220719786514808392555895826404694110179519837778154878194032724333248859877764769949484740016188165073827933120457897287220306693037405880455039338397897864225709039266418891670568825665479045261178291240922385058775702075488207373187947648807415439893622295700960293800220281708875689727225122684603482861243865419870903037942418438492691137266919024807899599536307625396904107469502118099291319075769897574467204556054595943999720870442919390915092598158695832162719701531854065231283325400871467185585910124769599029192324828787678701350568355956228985481658428242369912816621358404840957799829048823755575114946675440027190383397462048251811625825897143453257385358115287651173388371633677335241675654677688909480097468148861072351689859122609196725366012914185927317455032819824252516949390903856895334694524224749738185928845717433701124238)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [186357873496673804788804269283377441332107205416986,40891863459698680045196625021933595,94017302630269764809122482385141823472071073857359371620194334,1677079001518416738743609779890046857156639,230707383679060341441336659466445931479882324631154736584415842914075123226757,3049097510542655390854740217764165666085000,225985959915699186073219292574439839881,2341312181026748590427299748861601165777035,37484250264677715803402317576214668,3397326853389605946939757946251864333835241509071621106318349232969871,3437807917633423879621280656129613355633301604733772661740564803066003,28234342353514140914921465812195476,5782635116757096597,41378651200962698039232371055106198,41378651200962255371417797554313367,230707384002619201190799981999550573560276781856392459848018864029881969547420,338973829469033928835085290077565065373,1101588595408257930235398505713491330103924671014607010,2983765290179079103261901674205319075338404,41378651200961074779814674208364710,11240517564073024765137354732142637399952365740,372204204785663910277423659664050034861,13732465152881297704364014811889153839608921599601142274222,7549502557413825754196012407359303937154911717409645678198562391234737,175391437340344183031025179668301106379249116649651,285800165773683075890510620397005117621,116933334073092183373576692515796943227318895679670,304676168137035910117038264,204621470119635331038024953763649609888793142630585,3231290451474459904075212954222348925131565412578299646838144553389862267691604154,754359925303803793582209452897437080531963395002898627,67092360857275411147232019793269655183595722899982614530201798,1372146123917421951762215368805030793582792,11328961400199411147937812636850540363298375968209881176270,167499604176902663021371621829169912015,34401264525765105032823350836500690,16815458853089688723569809985718076696085141719,20446659697231835538518614219430104,59747663660373788904085234847154844309035800605287173839746858086211918044,64284927363562485859329108781756411326968907968652582282795233,1132574708316795968929658889488231364565219,6179710529452275984589442523676134346615384280576974788837,574749044193796362384590872877490440861471169744836853,13045727517036719139707844584805412741384391044381335656731,126832725528918880955168512196484664238900332204673133017653597300348221287684393889012079,957920064979232636976704988621959197162641915411634545,28272950371536869937094103533927627941825406507292937063652536907172583795,47371689178634676967797,14318450536991473897276667328686802958179998070,154931306425714159255205630526505072828148500273547,131243588474138086271317926106865143444223509109025105266554669542431259397754407059544637002366425555,1269189954731459762017644236573248623642522737280719317,153121702675710309117195078437789473360275827078521170451887878000930029114040763899025927874360547802,2515536753295768761678625171182875675662811,41522631658007481543918844205331461800080171135341917232161929112766749158,31072203006431858904716032805930960184657665589797485685516473401230489035927183580814027979077835430393564816826368440506879]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 90642109406276666928990830965513088864042449976482726894759963512530872581178183608051163371200262350175820878084756119229262937883915912448500499501661503102418546781038260612737420501981428455558062417963984066411053579343222988298539377496752274488830189149833375576890800937386423684920701963608391580711752233627970405302392485140605994909005409496169485004181695272568673933867167507564428985053169997355927258431109574219527096606412583199409010312479374381870634407725540385865528231893599777663915170989108226728243578907752895117703489045345848954965327235827129176148548214794824672082663545290559868461220609020052184213726594804419369711126996024699464779858366286218640572737728637449575953122275765818886349151334571573594107098857039781925779259420290797984716844226487599483546656860241740652145318125677055790989431172042875619585976033839701060628015610232532092563970012192316194570341716268956967285004093578999436212739700951827340456002228746133127134227859634861522408018484137630741069254978713911483987745242538552250777153267376418267790613821419894997782364696941782618314230000877766751834468028498672677300062345096916145238871265215186003249300762281166945532362994321558506212437251380777304185946438219610910030540225401994095759459688163535678179487194801088954890898543622697017043423746477472914778501068959241488277375675082576613305689330654378219400955241074371294486732114248702160988415771763401404088059202858297384070332999689615040184747783079846561469362628994593716403064982007381889658125620923279160941010585207937343662657113601829232473707172448417972235245917354286010190911359388698425586095715129888915340675647972661528329449282557798147478141317006435873488651352540525018976437345226533891792491041027958102287356581495428018690889890224223371472728389445875008339267081730406922403427905323869760458613723376787994498198691687461214218509187724098692320812159138298124624730749318681999905696817624484872768208045794952026545574475529072654974194732962680837761167767515410812623144675395573912979480573723679863295754994186597575587676117869096046446744816323950611694196808071297113582246021733640672645166914815270583731652486814780462842060422494998635816459901162228044314765039511621131873773861820440296647409022268276082189770170259794425784831441501254827511677330306803797721962138372953402371605910811131343593073536245149280972275935554951375462238634574204201504347899163576509499507769807231907022936035886328581912779825058926472109784376173967694731600153328549715625760385290864832429603933059625957423437658462632696935175104066578586254482381451189608678449236601154934793376788563690945436299650971520512310866260973367137176597502400779160232341278633144070887914841877461451045253397191167907209229444826151094292670752984018038971520219533912313860235839610903935908931545347299671865369252461800509581603066985019631675594817242136015513661646923942551066140182655980625631499857169117)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [304680594959296848234060303,763346700789876973456313415456461199120372324777597456,1747857736597251198555360511725677142186516,11240697266397677963499835107559735097828088356,6228498084832083103495631497451179572433720267886837710057379132218075,230707383746432237545434237338297958264924489894813371251753118592077843012457,3049097510542655390855478087527114048150483,206045106198705684769835491971134430164,94017302630269764809122482385141823472071073551099193056730069,134472424156832547294113414154952728294873352903640,16020941783095451272687324509325946659212317218581302810755459506227871601701455273878577578351577,92083792104331097927598438152770391669792987683804,16020941783095451272687324509325946659212317218581302230897972053911091860169561472594098738273245,213864474166656940828449014554359004567080563272877639692403386087095802976155153003355105,281816781587845704559879936404241193954,204715715834702798374779566687769107427,167497332031996840728812539438984633319,28162522431633323150764132354847972980921317062135254731870319892673076220,618777411997544515102810166666717092904095623545147820469209832447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24071455018610758072418350588913239262975438394668405125966651740564736433879784742323997522313263234560883148325352665967074056404750955334163065830529077093565759135387261060595239987736624640469085246825446628157251267765173827753048362443677143672767773042531245355234346235496835097417772088280761920795619306307196327582291910244678853915443685181364298849033150433816925842328640322546676167535940411924157129624760872648883084499606716047098801927094413885635204816481712783914417056732102049205577597545855340554919904741509740112493487818516642376139895929482666950729474090042871483850181615680701134205878151748117607286399145688595364193145692304371681031191120991038354057486930763382359254144788815036807773913707771228074386004508136605054891259453825694410351953373779670201696696709552322829995472422822944149863162200480445433167312841705398263580774428381343481611981307695415397339172015332991460762118655063510162626821855114883585126216465148505375802809468560813142594260936889984519457490234697934731241975535262205832619515611207253390886059362913534156704375470012344933004337634102375768116512791336166827739199333014407155353601144902716891058176365773700539868955086730099096013556240001791977582090354466415841676920721403806146230709495305610817672744000615065957168147174478564468015699727166627668233350790828044451704099635988723572991673415271523614158726758317790756381190665567531913101762283037304004356851415990648055998842110739084458584307067593157305086726743842601732490580284836935616509020395494588985124899304000889273689615479383524514170146429923004570854159822152620926820810516926751113368064406663179965479594869784997094415027653096569961414008996251359619256091463271380418393558216819407398767123210116174646364774202950789475259667927336974036401869926568197082570066305816174359335972776068796149107202224476345539262798623613743626108452637067007045506241703602455531491265740917058099219498979626583232079325713009884521060662774760165914911187605573534671609358146175270537673594879768764661367231304728704266242782844066575297612956637909325418421156085974190109220319989494086507326640184113463206906567514513816380423680512154943324644347833822202710803631958893901588963889590684906526047882347620799922293120273350305656990570107504903183395353140158681378935024907477027417838285426521505833960362199773799252106231370608810738109647154587694725630784308594318403532095928499510953764712485217520804937355917677863685179340067109890002803542761423214368818111547898451251143531638509056482430266849434039990639856230056979491638838113388235780624332569839416476351810572698212082257366940442742152650370938993558886175586056623951826286152699343557886350740681989831992906117658005332929443297748323389)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [167497332031990796099714466293111102504,304683694895006758133308457,2776874275948862211473670412623072525524011,289508496084134856525073182176620122234321934499003876618252194967039953607750,27685996219694289926349373975778607610862529293103257519974845391971260259251117366350,212692057414624720386621060747543485582,61956222734884658484920856824994789140993356895936514651321448075593522374,338973910638288843731310175021873175751,754345308815368934676827892364710067679011753893338331,1955681370006768954185464417642327473048378566721350369982662604237193830587104671947521367308,38944762048520955777485350545693969,167499441600669648104825535275225849107,27098388727738292781167619154058520,1075147476780139214670515719172874358106892763301927894563029048125624570926594714618965850839424258121061,1592496034482283723989679660303898511427812724248223079,227989310123527991388123639572762872008295419245470934150712038724380672499110,116931371607522691373267877690311566079624774983142,27830874614793461931050800124152656710930595190599185120692475102436564472,591068576146895015595134518950581189002359583580526063979468937717196885130552981491624186380006207833037992349507071]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11484755394826658271653387757749124391626350644571407993327770061929595479284947409202584659705371370921629354951467792153575856569836426232245146384428849677105560125222465852118617498068776739045105254033594440059345746346911969063068534021499559334285734975600974930516963286992426047278820021684858068354129269314492790550308616943994786904831066563455385195567248612477334724140128397715999255772137264350609238696950000857908186449983165289188254608309285217580040258310432339202342287915966427218630650749268557390092957698434569403342652508736398518759197761358960712486725611611849848989330652808856100457062770648637563043618232004699713454778157176286690679857189774746704309598009265829950128862608382125828487321419016033024262123452183997476550133212594357810579739460388806466582691802508553857864976156454937344849680748993503427607113636525581349045432688913729753945596311174023413585233388947791849210467865499929909998211490719449243978039375744482743044730426731177000439205100298205452033297679091739610940810268465761991465833236129466024676617372078836304992501618704384419371870049664098290032746050533579561417221673004006611795101034005235216295179410319783103716995353278985290495825635990182330418866148167511371483527226336451532624780793795019960583020607591505867229548073717724435454799801061877411147591467712924135341178098998150766321487596786488037598412680850819686217170432374484456036091438305665668363352247125622575282857698323300095831228737207207126256460395891008448436165748927861365367801423608053891061235201924817064424557349553053892010358133358877548273834645530467972006156426374656889366311857450594441591353725485300987657042961655577305022667639731103788124795488484493262589863470483831785171500378684875518763234834060292202081739048572902927896620397714073157743676447628317580079617583325500712921527617162474970682785726689741633917101627626880671538226461305539896896644511284648500789434227495370265911069773141420944933496633927867255427267393363844099853631210565835998853188738773885051087469633787542171549862701111812946533832543055669551140616913490998085246965824565051811686306327706740787289367221089500315606724878576269450037399697335406264922898089931783003747197456132131238466454515714874961289366448415697878610271280429682211560516232540787220010968881892289246868620139754441069432792623003412569108126677427442228303605916489772415567191265841656737852100829943787443697025718323777495313005758268856249022507617113282381771684358682430196381659857221683380941852495024743894246349271086705151575524871592545422410433795662736405672157366858276248372717874994653013016509230991712851414346416135294524926127854773125523753776991441463841662252872887835280288587910497939397999219911923451578141)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [14318020414761881342623731065165552328932171400,281815158925743098524559968990955740821,92083167579989791896111603771786477932704933912215,92083167580016376780743973303392270412075019837080,1897368297448191128818872583424174549993894468163725388096274715591307474799992503,754345308815494169886617310164947369259754514725772984,789909283455382809852722913853262174096151990444022759852188573389,6179773388273035921034254428839485014780879925783895613136,7549686854526921097561453216298613966445788292733955284977495597522642,15482510456825118134345308755154858996697853392287454275304231391089589998244153368546,28162522421760295586100666438775138120102822830951505930714824574471610339,1043089252608919187537200951449337208481036339702111927406145348630469596207311017613518282726,4277314376244757173188067976013001225611847182781267792264005100573760041467147559901719711840622192109073845843205922796,29683135738250283749644610973820716015942387613165713746089976133792476094003049588372649427520378207488857991874145503681978557491947655129998392685108804749061152062153269247]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1202916825601958673524198333567306992348617834294744339874882822651698889516013906206739229728308752910215364868129686920004678081062348837172864409653095863406882626486093533689179721702940559548158434519122799056125694035335299065120021702929076303492938196759057364503453189809293145699489805271762873515712218052053202973366611270990671266440870308191081674755611559026798679866594857449910972651780568137478210109215782868686684049539410041975894686294462135683757647697742140071565892408598310111167367075863601425365436962753839837093204472675209982585175448607576762060851544626495175318193726039091689325989875265535798074624878376397484451941978803152281933598541638989081975505260185701396862537874703996709690771057636299910252842555291274433377050659561643232731052723573511065503170274828324415990565769723361663653181552347287791947320651963016357835365929721050274726557119609351021086998024097675777530190883054365333772466694007333279728193325319247748194788666749954296669720842062628343218220511858619447947796087432707943338544354097465341046275473405490238262042625537051918898792427702160823836705277657463993013315583794098234821017212888947422330169865388236195770620303433728242681756860452357747073001777195829055722066547600260204868880102029374019158572510388692109868825061446920728288791470623689983113159562031666004672737751126882464797848574828488600421217453325310039928299345505985322568403778858792957902060768873125850097103180160593709867729135361686139027013452755235590806284879286852040839812946046215241633335515323058913265437512239119613454443337028696289891595375510936512083088075281224056410553504577344653339319272235573513534526001736875247550444383211877518197568872657420625051742205498506549077738755194722583313612217438215179696704521994715301389811239297871116306626775508802177479484348963442321285043849118775708763689866274900284961718036604600841762345843449375158899049201909767438670923715816507532647490512988516481593728658660414233066473750063471873497162374812008401380075317175071673657215123253184118787940869802587111298617669720257219172320216395894143958978447120296477223368497168379425670120796252921101830263056560382653960374622091099387884096871330127724654277212297498542448760323919960430480688750801896086877342532952739478270202549619805102309603460618291599184762987962318871385902775005460877677391471106369115549256486465558028021106100007316350573947666129675357489093343843982939414941717395984502473146960968549897945390673474343840669308469335702246208706682153627781115195375071930334890681529817637820340561694359593915977050078001873330682833834773511922416748558068727040339491085130409267268287549272802616493886979842190192808144191348259404375037209928238003604)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4679301660927343176203800287456315418868910221647396734951231358233652457151816803584118420451219543838269500,7847131514542211077665646434730769981043285311915374878806,2572473293030581756667403388099818318625367705419797399136372752031795312325978250158114264804450334253906143165569671317,658266106629894450562192181329224237869237897322149738427975147955,15482510456825780728994041234076015826590895576050305821342360496184619761377545920957,8807608129782900446580864771545717040286896722161659980217170400967360234362504392555078697948230042775560668,8807608129782900446580864771501248353897173847404261042531897807866508784485943498418395966823682063349162481,82378067897983267213064683465768762908834253916287784949984581122977707105137443292770496785306757209873626636799]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5194250126418551266530246012891634416903337550720768708822080317162671440868134645465693363428247891681366829805633752651417459186234696300368878582054061054628078221891981283904570264662224832943048036961716105370633128457883347893765569590336552798163017933558323792459995542165406616281168534120064292411381068950987182535912821288240877025551056085598055890548470578008921738775267329044467171612963526583321540619303367841337354234058044829455088574187003365634330400497814252155811718290928611692519781717929249184704928586994008497437821015223503203022814153231799421074056511134369865006145153831343749627705340796591117361505589871783257248314278464428524017853278288394388828466375447971734524268243355074480509430973614694324790408534932883431422046000122745893123380019134281512604701262647659279370603497112177237360902024764827982148204638646940288439475682912590106959420660588692480791901764867390560720190766659223806645971840777092569448694854195341741630190505132940789380844805054246128939493978101026027116684843251726359214983813062156486400966812270445372026289240643452212322125536335783346817906322696771911233707475642838492323210862468934530920288704515335476578706704826042107616067267237402094528056822255181783399210617043092318310719765328356298795426282686045317836584796738545119340305559537512871200107917504277630730881993376534431529339306383086904121657507091934478478238725273855348721171265464349586956381312059157075549326931084742966601155767799476050650321440277461657434359933711680419289279448968557783617614729151321456015656992712595703057193638655970130931987599657832011070259366062643786180368180469149348007317208209992982393360801378076262736342482694024614328126032604489739231080394106855788283380537572324454955799840223056898773234326650652868477590116852144932668468447540164564783690277539218242808962310060361964441089271558009487727683136863304501518837032761447470535348571067015112590060916274194225075487968869161060036082277547725177223493234578978224756636185984103067882341842543178432632691774032728181632957431830631974250161263033835084896036574066643981121502185869019686959084160184657852892066952482108416421012619665692129190686653786026606208432660966177119154671553480413334990930800415476565363174024419259477302369497835898494928709540819021498582013799256305141333195477008007567413194769647825569536394814576273890277805966739330548782877120069729125514947048729332030287856944594269747755368746822383603609570208646738051387019250286725799350676077354303434708780031665618730021705092751073054929525593911785511420433856060801993053818112169364944198112983828182554695006279874593651863537073075133658768218084662937523234211411455008417100031988262054465443177431932)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6179695560021175623720869036019778352313041474902670025337,1889954889749159928508948822650737431233968624602488939577909820004940007707091859,1524632498866206396444181937346674497430422,353584464723875827563219733036420637593,180786690877116401986188172019386983323,3268295909090913988742438036381,44461359549411616743750903688962974,25963385923326578767318260009837472,3248457433439234608620227503009,4516306319640423952865722377122,4991683760158262372412042159011,319035490671773108638754924661827838884,34401264547526065005911029542265765,92084728811869970424893821847490753507712086975398,4991682551232622875379682812839,1524632498866206397650156259844530878260137,20690553754882764001783997689242538,1481023850745505210664221135494759848354731,1372133491708132905895981060886555957699500,2003779316210487748726800763223324309595053,2776873611010325941390536565597665102635950,112692709998329668448637718838054049192551502020094054952870831,999834471996911155712320305232785544656245452922004400,92083167580001090334244193431816479085612950660017,4549891071638355204385110300131858758770992050,419654286820486313430332111322678970355410197840164430358102516660,1101598098692527218811876144030529353151034323624240053,12971560111766982753822650405266178350776450064780777071542,921570136403054901635255415353776506279674632604580816748855862199,7847281172309873762125135349335499429561616254719530312632,1592405421380752873125748561815830251067470930804253625,105258708695825956097131514980273238888610954925605628286411706,4842287437783944506046247850013192870421537734322057000090320162287709791759232162940214979002534718556555862245516616635,304671740017731697280590780,92085799378327206898660772506985697694961473823677,4549891071638355204385111628441567045143864254,167500578039616293506353412195017466816,204715715834671364975213941032007902145,41378651200960041708103350944768963,220665883638975654828929671084488696772,285804709508811731431063030512051758021,38944762048520955651366955906540487,36835133924360283479665666785649608,167499928180405556846685500115184264138,21294430418506025786934206514259845263562551551954648928953291,27503838809502075829359119264195533,23853094228247181346479905446142926,30506011840787713996916020431528911,1862167348761360615526361766260890915251152,20446481443539504272839624808145873,4575734694490635975088954450899,1023782637246374174374468139226923248000985138565587926,341258444614200913996833975057638725687079334980985815,26936109643867417779956117622105049,167492788742525393209352847591224157147,36997403091412955420031421109248989,3288235933625348744044010316766,66690969631197032296141588486259545276733544048763995127129060,102811864990569310522513104695243180733693124467496749560494334375049757084044421798631285394803860455,167498305627275521092014799797378622440,36541956938209240966662420811063165305217582474217,36541956938209240966662420811506031286971317461994,6147282553865634363733002776644993074685568397365117330044148783129579,4516266421989107334573065413612,36672904358092898354925688955773934,32291636445128713828308099138692079,1287202962679106736687261877935975113142374541087384560,43161948170923571590077688670430193,3142362124841841000560648350729050214459677792030283356439454252935093891775243256,341258444614200919314232775647920908999312860864685049,754361387653027355641740855976785427084043787098661884,2613536078936574456484675789777963216937981,227991739740487741222183929115502697327354571873092379934710276827788979086335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15795002999875159855322329403680611440075827509200240286873303276630986171777302945549190396421776283183012085749101334097002987783473421263689496471941771887751700051977016149488845827411361467038220713284860729243714789120498010894340738649589224677862016950255735358014932144507097849228770155907226120833088273486348023545224261029902366552967588598282194100286701743567792309444881905748012118304962540890451616751644370288306569368117729581627070622665571405356669527176863492343603455946063066695255461029006442367823037434781786380779396255649055523232818881263752753114657665504347735021952257422903052605023083953597763343333922186226007967948152257064931939823316807509697266321106666562538166288439491461145414998623195517505147728076831112409341095054942151710964733509149073833378275625718890386342905240510408601152539013656411166470882659135595648320500553783912026230515675170582348569117895147568286824746556298314637644375430102131491830142316751957075759087905426071202548802552323749238374550952918687960831439576151749864458464728806191445722260726401903238122115789187486827939969272965436785320123275194410259847358147898549639805818632059199556306845987903742488808271893071285084081456400836016267834654310789119161437958636402516045682006658755960750041645341561350699922292948646401849322401336332572200742651990846021200095595206629201194874386636309368789840740293870747117591960522254743311233208545719952792001143927288591328492566611829790385758568696327681878855575142367628111797849477249100790843095399408180544682202692347204166362121808003390065115485176631868700615223998268601362384306263885996887719152062038462009471062270158722942423874613659462167456903314757950938830509457286727768758833486936631956327333868626274476890288908355909172125527459848554272642621838284176896005266067103404048372888015698269783376236087577985963309436141905650394953338497163324287891909379588063981828555801027137567105278387317354021165395135035170779927230133654512803087932600925495681779334181168825591875979178758544548089668358138765692866766527192762255343772431236915581244950772634259291846416084401007618951734440078410025025144645148546695939050960403485046969753826519470030824810704369504680836598013658032821565616076275097521979465758180249096637885665096494745131184010974483362387280919142555036022295325166357658263405878140511580152189000125460799849632628244486044563828244621813690343973138291080886402620063155102376112188205576433708287279371866490541621352184096765138056843140251231882877607232788478243833233974700069769758948167698015816807715996279526774393789654835843869291078667464871820354474197413266728201591751478852428373478636038800361252485946799342450611859120444078868580219848585203708861906612708286379604247474781727676342912536555948096364315105331981112449111684084945290828714136542755316945980532747313822507899370861452279698705756596446139271622323485998127035729641897789786093971384449368408996428717367431856195363904511926935706914885527380090413584780371538074195336406691555141641194462733)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25742230526704361476592831289172379356853680472309421258447791929938110085614481613827,877104551327997317468215596548612184485733650459322886075220861956,1524632498866206397651336869530227555148806,372204042496676520563914927684375880711,24015393153007870083274670648599561,1287202963437326636231403270948787185835954454936429578,285804709479109633116561196507926569995,17841968326880353792779729324970604768652698637,41657524960963959850114272443703956408225908237326,285804709201811064316636008327815832591,30965020893748689158068341271415403671409183151716660528370798923931940208161996416025,620653752711887066379901084018394803334035745206115748043008618086223208880459771681808393764261037313832500403282978,4991682551232749028954397647908,213873276907315967047689465507152410459850292593260723183727935549818269588423851730445359,1752049884424732386675703938800837758003627693448991317635059126153903491806032650533572453429,308711654306175596327951958662933390767292058745078686201614864779511283791133579906863518078698383789683140829925251925827855427,184170617501954002920087623404388832790412966241349,2281752857593019813236871744412028643606979362566460356982967074523073669155132696889166537806,167499441600669652384740437931504215120,346276468897224991648956782154887570514,1664378537034692266002733321218156656981604348470568022,3288099321908715335158465963096,180786691213871151520742576019911255129,94414476434603799143502822391094818466889960202537009571701850,21905626349338176376777806958404699,291121621600898582041264754659084149853,23853213104339695100575195242538078,27684921669106388487935649525743600136871643541461607710907229755448111508091683316835,291121297022968533017237208294028420197,217842877925319512153520780480593096276887293924602531994960093601931229358562042460185704,546329209269126762632302446688593689638892361587204096438724306028,750430433181945815379398576720712732711729806218020373497479963758,27748455833808976500777612638626928,1524632498866454029182737619469056238167153,83235503719086902579236669465573961788670983411051816688167494836418854888567,289791906777763158809924318839562708090,50624654580822107107359796601112949257839860748950455340377212,591098638904758628183764104940030476291250981328935174375998907745809165086005971788963035938163262284963715257312384,121319087369427323371008308165183199401885728613506,1882420186910139507052724153143393609313949912425228211916399608706165516299120911712870868106,13757116782929259704826330349470969826015031374474239157391,37484418624523058615119703857112208,3307908780684068553995091125393,3248459852176353591022632314003,2177945404801116462586411520497713007830165,10160583959959087443368128678880018529743009270915102437458343067499209880,4991682551232622906165469422745,4991682551232622901767962272923,34014232583080550222812712390285434417471441739973202957039753156702086304,226803681031720243887473781914055117240502630124788765561194103146579330498039875837109410,12358966026938541713626438874015780826848525415259273569444,3387302585072822131430645245095,43161977915333256796793185729881256,227315350190563135494370182953205277874,3347538578714815561094660203700,24015571418791378817272311907099829,7401255760835104158152962063052049562621053392588234060848732660212922,285804709439495551859429021114890134716,200728275761249002707384825279825781956,6179674599529399421802280532147655670729726334352127567045,30506011840787713978870835596469446,26592652152127376476177845979302411215010751094416239000249201499065733863042277713098,37769240918123789222070383228768874468960889879380042881515430380340094159,4991683760158820860556136326353,6179620722732460997910316655545600883088721411684173751506,4549891071639085450359005602841166739734111443,40891873370475058327414990164370644,6179746449874856632365214262033743581371514826703150916821,26936753373896624423361109497652439,26936753373896624423361113792881881,3666789717468731568519159015458832804502605575670756263333218981356762,167499604147192101635728553459038299356,92082453956170691011157785760246791178052979664099,167499604176918381270671903249442284774,46826839702953614233502444655312309893438445278008956491268987098609657065,1047163324561410301249540534476021421927635274695414610135823798043341920674990531746598069537,11240708154767750829592368510764855525950924072,249134149172480068723161319004302122013148696718161878636813436511106146537411014943433582050797853957983148940372560733630735677,2964505474999882843412623192369115124714302461422992008291701333807626982649242944,172635760365621458949000477486702195339028222268562332894975100852854446607872500489095709234562937165592348475385305650567751038,3437807912410360212507162108347983730154670278521758400100791041303954,3437807912410360212499487217472567168894976937537828512262321384564160,244591987919674398055284643812219463105,6179596769815814517860835652240712066678657590105663972833,6179596769815814517860835652240712066678657590103248053756,198948723120519914378480677580662493087167329437454317391659424336425684407197138757887487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2221099549959807614163860691329022889846087335952769840176424465019120929343427318903630571833143271876208629668780463506828375170793126748578029141326547879223251471815591216826144144575975020022844203829512806574017468691044932225251052914888533070540327145462860687574439410731248072855126973344549883903992002381783570480656475179713377771076474426876135159937364398471253557352899616364447536358729621249971770590461071904834371206810651170888109120183354197440506213123099347001698368028868816385564302865660994132386197593552182292765238496050171719170450067398185693977463993392691129131426076858827204061484721777748378233584199719499099427677250622523341323592102642771793445985358247544747576600033793736607116594018716432129472500276836747843942891715186230736772621418069822276439404200291043458166992794669743026527194333555749765951675337332815084131692665394944260586534058895156587428904146689691661711055604487783001215038052227216412680042873427555065106130927380975172960522522130557346097358396501253665105995268085967993947006469665520467961426981286256074348411077155501079774007922318496522170806888695693068656897054185048380224084604958104822609719947409147938199726497070685345533468294749161705390748206574966847892727787275849931202344445170280017947066763739272462961377542556911064698366667862118609075858598489576788181913604576291892824372315764373023185931713743197761078386794778388899989356416285315007862246312013097585911443228050192853158416137400181912696044523928592872938523329899370655617674736342078464625238875091073349968272630654622773233083763304295605704674118753802746811327178473695564972465524495143929447600086656735034082422961971065854325421330017085787445079837968651370797819640671089645306045302229248085173909797111378028628077190891757835380221603111306727164080543707054507923801367258771445280992778390942581396043171474687927810751807149737627441244981086151013112016480142881778218664151418568153084053587923765504137108736471382342021762514370908344008511297484841502487682038059991121833660070973718418680437681841094000812870677102546896455038832966292572657335184783037459283264506265653600195367811133824686865637114836349863645208363823709046474798189793851564438520285187173607955560838058477352668485453193653954815673593873947328031349366922574822774137490748303026181546930221161799824272764525579262089985053755540655875219965886579963000443909725728383062712560435151383444281830247156172356342307134097299469620156531291949159572275945410925256609141454696794365529904103789270054556045502998269899758161210696417444759412063040989042997885284561969710528427766456461203477210435933270779517741556011786957469212760480231556421823354925322263960756229369537276656938773078135358281710950387927963146618232039441862074959792899103869175631844673712359446555350246202210415636721521035945590520133253836949929563763080690446401936704590119145251253691783327876720152887288316175129638349794418180155686243484510831796744798247319425095760738034089759951197088625242609560609688242985331857064701986756)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [167500090439699311021559509900665333272,1889954889749159928507140551418423750522307162329102013297507269146963764268083164,1372146121645792076144964049923516408571886,716788044525213315648565181409994754129570921254016856341485768056017996474827799746344487891662437525503]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4300501397977896468713988100140375427633222433790815707562904386679070555603041609059966691601672634764111968624885326853778216030365291950081260545127282243013317771529486553279937500880563370777365248171356385931995022678684760672359521490070580133013115863349593313374863781534436445772574925843292990037642980245140252053170719473817695011202589871343664215698567856454529847887987257229675077269853891543687538668316033603326639915483845147507022542155191000893908427627639854598815572509118292849247341359493184038951756990290511041003651316792352901463038018021104371714180683012663945552208330116233445635997200564483905882127497409554085684226510795191313945880467243726112541967741400998237643913558139243715069387010192460634268287093920090552229422529031125835793780768568287881884335642921339116139620678274086610885568885238599726888115596988792489472221329797213933671793590397772272638344690224349195986010626343063671804256699348835438137750090762133564417756558397213596177255485313169800145366324766097818750091276892339844251776108885728521250476823830541217962820224212479312659356383511670110271391435916249479606542650052867512113347125847936630830580567618490619371630462580372438854359494465016728447842115833498336228631999252186586358828915051095487112834095935985304293845659924169785837926544311139106339537631459301543411591813447075955490486877527330748854959806579442023261808242003216356226687816073999309652919722464936606657219490503392719653788475905573487277536561538785364833155842986530169432852216028503060260699495778628123190986173723731183987636726213723607521812214132561046450363088323057521427985864595758301190989857131861578966198289210967814355406227875452971124526209400161665075973340504346193366985913371146300087951648502873728327137691874275534401287448483705453442667082315147251424285136021725619502310676509006142329029170455928875261611258308712234184932364112651349151220420288638291950384285688770964449311280820232408452211860342912951223389800119227819667534690605728027819500978631812719730905013693596548097317891092012050482996399953393640713324253885425052128517734935644734234982894798436639276626138066439107589096635078679511440773510962894556460897175663199243458143840457371911348936953617968594303014197317888016055661826190395052633599665026514404473917560857222048744160327408343174690593244576889481387597849418410378658158747339484110465655443011289606116066907743504402742209841169798618228789313635965003901540443073296186597546175264314603792887389764427202648058812825074468406982581860007426136970705599911860091417132350453507577144720708059918358693360492366669760237516475098639285002287431278452443512369483865426890012)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8511600137221363504420609611076769069518622000026786513765082296219979456001523790795618725767214,126832725662311367756435418294024006568172901869219340589122210386693171339048384756558062,8511600137221363504420609611076769069518523917315361855666762729717785240027241725455883697236250,38483200977826864436617589680041736206635513236767715552817906884928824074708928313421368274906398110898140064062,36175332589132110443996322810273393720908136425887,69727028324117409828213633933940892217495747930647444321845187633500408173366886672115369307604625916,112692710082146787617190284444093582188062853080167953271728639]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 944001753441807206335323976101722382014111180088646063621132051985359596230813210890459768698248498710764017111792691449300037595527495429240860534587843806345762047525827328853013392610500260253919675841525295655728411893667149118230135943101541202937279410640883629695322153995771305966570721045149952627555135778526605999612461311316277443205440339890388333999638711522894264868881978972128553014728359400624003531122331008563233117973824353693459712638399158534582401916299972701603868257508998349114931714665372585498967393656746666656099832500114465865388603046532637880055873735148930847815507049204723883583845284309082885522389584511338710600911346438860526952983121197556056749020711651100635608194768473037796935921687215375880522819994448739657961231411050614316594744174963085178226401714903570484593208591186755076639881552237148331504543800786412896511366279771827488532105430516919222636539200141155692678829929686939797362702729985117871023651032191935305402305152240125674728415399051345473690650315777701692994032614507382109292682145606333134491469196914868249426332876274316526590705068269598760705717358460127664535767571247572723339602819361817029419222750026740099926319594158623385448253428769930065799819485779649550910257889845408931601466896817394332855037928352495145350660552057641111040363656793089202945579726622806016081041056513374365328610416556696360636394143581762783239332328161843631779347708791780707882065268269668923451254110873962119545631163919500383878200156257973697475974677120934298402186256052329571087647118506545532502528549163776553914383647146834196752853264399539091247003157090544380935768801751815241489554568905400977275514872886221985969833083834518495750329968283417876904010358246802562557352692671344588337721080379950894170528875486119557951198204087761816220073750423543532144045345918402260194391703061186993473345492078741107879607415728507525348380495127005954327626341633694878625467144910825484933523277424865783031298595716421850955399877127424795037053533460902073937070493395393104038234874970032662380659008900628289134995263152686685966863320086536790285974617006788340409674385495480649585314715422573647445851446609507903192361499884273602107321714211579895805002663274993018655217933193912058779154565302103602490895819772477222029834085088439919142901255652763229333234668730392180233979728487702641727080647714239909700078839053699818043538510317953794925995502400219219450143096485696754677306007400843578583237851882584280912806804732795425928963469789584433024735904076096300043982109698722385068663839359458228981035533129237703390165232922875541503328244690897150381946430666044719666823060382319905544594605878883938077149667996077332)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4679301660928077429902006661191977539954510724253610753812684573866128877391139501436149603946908750971415135,4679301660927343176193852122722376748015469404495162844358289104606529148221352042790098722173622561659792074,1039013688625817761735261062651953250252392263563887808906655865705836458354558714775048563481,13438447504724198601336550973997826350341516847392604924710,10740944063547146400918624151740201834428445044349993200503,571203816031169821313636856049540252271781653839790660342286212509150749766304581370499078447024681626532,50624065952854721742372175363478721788167888654468093514886066,12489789430711962799656232649074181632709372851,102450147462025467946561258621536803776477040015620268182481848,8511600137221363504420609611076769069518523917315361855721215220396136037361257096384325309541308,1889954889749159928507140551418423750522307162328452837513100574305717602830363581,1039013688625654724662265193995438771174450547416844228717624549310509297763624868092892523458,66692759633883634346538835398830268372429485582612271716215747,1524632498866206397653403066996072831527877,180786691213871154472293705198686743494,1372138144005989349305321494051167874198473,29856964820279729855037263354244042,763346700789876973456394346985779760780047170963254225,37484250257424161011815332364725202,417973296122733561428490798124326078522433736650595630026361892033377635412948,51227329757525131605735798741569861237695289494583634913668068,34400779250852296246439084160199653,20446659671842179951615296856173543,283692426573610190594932846772870380469803317916017777871476455441014675608195620601720652333486630551124417515659059500175332651752461858334959660052185535809202538188982778113023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1118880306577300341810149381880868794221822462685594611771631098572214353230120322862953333854044564294616288794359103641091799843560238070569564674742785732255397161566373057359715936598651513875472406360752356430237621244197266099013513589545507269927496812221274758684826179618808127290320781924328799267888947788955555091805192488318055274464589582261368557212410067834613753598783580203005289833124913522685057717744397811546684983407107598462154403791165900450595055902373206399913672116048532221608626610389962577039145267852037104117262822401318037198601253388009794312663461994282580046333563778853305110559311340349633143797516027076234408525702711956855869636115079261060577090063604908119520751883318874699638865150934815505226788093585586992177703018691822430220972646274359364881875089037858998948585494888398738677717861208770296211879826767374305767625608128605586937441040323676901503431103524896105368198004416208432177971372556448235015094215093977719098779312079897526260955300262857666299368526871420869586536159498594775550814400658656331212847836047134367795736813967633021862832929095691925341654627308768671943989016273042305369070071158456749743794572078900177978214156197163643247332281126582121100310102147387440693356409446314623874576083841500868202825318306137337458212988658315446108832112523680419787777130353604255240732162469063728385242639856325800892725480845554181309575518701057225396306137375204029347030420656600428520258601609509188065681199128424773601464194460690383733208208796395241494280441837099916062515300286020456596490463776571031417836560375078211762692649625164127735147984660695655305099556956506767202022490632486637198007805902786723685759574651856076212510918528317230020712907554300508545033113602091154005804717867284964653572814683542945273018328878595666756696839083598014114248345405040329854275095953397739016448425055987228378759097884233475318171247660843038618767667667708445335087603559552666202181195692539693398739291536851134736576867186999053899433291279957356666045087689382518216540040957748285625527775715891468435664277266847867608717510491760665533834132278101397966307964454554310539314458572650892929413764783234593064658144013457192031468036126385544623205941077863751070632712774414150543026438423766922374974488757134475776382853360912542954953467165940105148567436388695432617767224199522620048411490375941546952700273065661321297767384693779319726695334399719821941787075089275366734812231601813362689508558186455009293808185412866123586025969234558591609786460257540983750817901027282206073114707474235856182918791412145764585597398345972522184837379134116760444970217251336964905253235232477273620813918695661407543534011453199500113133444824220005351830241405217126901746910645)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8511600137221363504434182089015427291726590573793170002715951779560012197924815185153765847182378,6179767401229883455205870770153128319693861732371068365875,1039013688625654724662375743288016026822093575902486594375233565405883463160468912386751966335,1039013688625654724662375743288016026822093575902486539925402478841791555736525014382797761740,167494411364960720381014771497918311630,1372184008619549178019807972448682385910994,34015108886659524287163225766193790239138767266062030926194500278346165459,526623734744713747084046100533599048389941773634815397773569207513,1889954889749443011244783833143770490028946582116286627367384393542641931788594394,126832725662316796173657951422923330437901942487530192529124802427101207787644367900093659,265863855068857623359001335084450589965,763346700789876973453878931999707407780855791566990609,169497016597721570488437243980875279684,8511600137221363504420609611076769069518622000026786513705185289131306371338090984722825708940736,571203816031169821312726089199508880372993623572814681591499807072650063199242733961895126939693412888040,332938478445526740800077446717498416771952582176055690476003675708863262338542,1536648625274794242124459589244011949531200850925699504351265469350068264961862337185568327976996516925966007510087428167059096621811447351062015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1527606020408719819278951521879110112653717138706373055720305137396443604818184663537163088006284655151922684673557496931777164350664033782900082120228746422637786138160761911106671305519363352199050368293858557030294035835241170277719543986175348939617443047372001594788463398639945012966491705184234230956689944389342877291316905932878276951434128027324035095780618584664214203903772460081174927089565223580050043188652032274564128522572974199485345494907579809717959185362751115650907598420200656576280634985942073181508422172476001297089789417871585631096925389693750746337411558745066417875209157375218414163481556070781073889535403160113865392386515631842799113957017790581166792857227908286406723904747264757804210502102683699574343421954512771374055220843946738132931662994519267842714854943906114049086277346803101169473568408274393109637599857264769542823385278507951871337070312075113222940000566035117295280140963869749493728224653641159788018510138978474553837617415256252157206571892162463804510130167586369370783754596940106516232615308694939004736384221836104489379985816547588846146131791067858321337817795837453539158993227373297776510664073779778815789687960116946267324649419007058698878351177092211186050459417924805065046322641178173637516337064033563626177744586491876275877377895777640943274196276480481648682267542922067031201562616895883432525130446401886755476047768117378168943365970452674058043751484058365598195506310158305408623660410445644663219412417113824646565299098015173386536377635115533498619069418887407615521854971745358702101784386914805519333555292601465705276221346740775237739575280080625001873563189977264746299898750689753563172208314540066364698769728740225356318190145831876899106695171758085657821125503656204365138848159276676852486906206498794139563007640986269225547302661185832508174412365555841643885588585104123688795296941730258965503730786547771123561814561844104531919167745727470777388291846061080708455336419573333742308775847858249238460368992210620747492252349251278402375511116549695702212382431105276794649670967050126369738934450756080450640760787405267906722103595653408061381413754664507659972220507668056525853393220462380802282139772896779091257531760250470126774984000891697287644646502389391380530639231314738489495294311861967325746706394901846136482910986618649502701821822359782027155611263830073231422619476353722171395979263586428395811133876808332155556461864666947851334939058468675141922488288741686866032346180744064890095927020721193959110002335156451676923264440483872242179762024932240067365015856672687686082806184700226078022996177348770962174935388952589222209368547871456263026949437208466185037732524952053717019491625806305252072480289006685789119806464407142033531939122404805116834288765380)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69727028324117409828213633935486923873656448190040854686462378793048103417861801269696065626708225626,20690553783892260729569485698838112,51227329928154717191842139477844174240982935685418008243875467,69727028324117409828213633935486923873653836744076436440553243190842443817883898292568388529473826674,571203816031169821312726089199508880372972230607474167323204911340772682643734674586322605114654669778920,2572473293030581756666035889035579374271612231401015928628893173303681744647527887450330223054841393621299839432600432639]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 348918646482676990595077622632076812915689039852530763567482057996854639518642564415798094606652627919688108666129528483006602739724677909548813364165806287296362829905899597387791230235530835241726424658525966212576486389495628671781947065036500313838086373106197083586777913718100877135046626578014438407138115583790460177397391121376746729916416488989272138065800780102663434986298281568778729921512391495469613128441286522307463341710709828822140434906251851732856108775213469056611826252982721138555109818789669713980054276854843614531524850682154638079005156454002162758766054178205473767829982153308079066990603477033377459882052133446906638094793066708211481415398888472831612487137806599176928747132616422218930513216060359641579466848565392971012539965389801756605016810101265807753333223198903038814282260452116952323135178753895903530439213195859650516770508125479989624739796051443974904565900668863883330833628198586483552908892939012174225228044411202648764945030845059133338433335411941055468305051922445904531889360453323333179708147378788415042829316177954373997141681755269184162205109581753423699139413403835695721746506358311290032116585648364664478810386530361230554360553883597839117060545657792062952010192483606210204788901746989733747995642952147525618010373354748199197969961073713708545891429121673211038586272897908215009051015393410576217480528979322087992264427285878010892772669793986281118928423435379483819364936142759281801453268243518845779177575348133221823412350256409075942591121535245651184819159958623333056548976981909290883726988483946879349729399023305798149608654713600815304734159774278369404286523885736432186355632416957464723851968479720777054289663134553554364977432631970196170903221599386975931190260631422222584476776464179102332688657119263311938621618483495515928798287853807997448084665736177261830138062961950575989117785918820043567429455276278666724125508159580718804758837601337938599426722432420554141194972455412870273897543846713980796187597891124534857972056963397980467548780337554387220277483807054096240153652622063376009191748073246978735542160745599932262009242818382601880756376108766995459330723604864526971008463398938324933418284455611685335492745866338569710381413765450975585726439138099279097391379465598472362794522782208053197971750335035066350423167071536139172071880153747650265030740755348061511394535265898066143211426990796648899229363663423231565809980185541235277884190938009680563647224063885488552718347800062099688499393239306838625112562820356780841804979161054371040083924655647869345543959698100738622393385464302590982135646457509653156540507876296032294762807358715072389491100480260782437920021039180773970085762920095580)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1406902870136670511203869236477306541285468280962953431,1039013688625654724660718946664644661806460439125410322874813316583103155678340496263802368267,8511600137221363504420609611076769069518523917315361364941468034770172246085500328573096566042908,34400779250852296318503275804766493,1904778991159379365325980905728491777676068387853982419786514634824102040842645874,2613538739583165309595310335853574861762971,69727028324117409828213633933940892217495747930647442129369664287487561532922912752796123008619098567,69727028324117409828324811529484705351577819158398688434389368631321497844853023519389115698856964578,2116467730261594924516255944491921626206620964499870039827620493237917909986367170059729588247367660774103692121311686447800860230924975393015066978086158127338924384613677367465980415]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17129840401754806931156545518637137497086360053728848511196478654598605833386103007788102751950868451569643943205607650830517050481975074658285074825521202655764529215092430569599679171517606321137157896845251505979000730542328423870084833501324326062029606092183476485303665520333454497804529540703480880748209939513373054006363254100976716374450122313258756471389922187229483186241630833422092969147475437723186594357126684684887537228628345320167299540956440843678310183373268529887684121042653880398293576868745569371527818671666362402104919191448920904195560371563058793832661068929642665975835895704761164169877854303816549187581803104655617424521193511965960758623312202655594947369680905260408147087955588268276487456206805848308395269993754725348361989993967960767280405091034999838508456176402294617477756872697032346127750380782037627664874762832620753567853635618480302454010537566103849976049281904882311336747040089870136171126615954764436740779127003716616904623782913612970790424907208956490232263279722808762835121320464440829805857831669807559629639362264951476754013449926793935187009136881574441755941783485116015507060588609128565970810808923195436929734355744519617929736220173514237596301273725151595721518468787963577715834234095917087052664059269215975224373498883103897511017207452985054555539687491622186502225538717737579347203106636089767255474267625443393373237184066903028253193801445353825778394400335844264180738865651149114200402525329277029548023215579233599015614022379333261426456986155473484872277828602928547965224484048905350868211823548882634178551707860524622458140038494169671765571271281981702132899294993668775342296494925874307807054343133205287461347819056308035118126107030680863883679082759490400941527769516334054100193965137009495581133920471740168436969079166288274274802810254213763439884308875669894608712055560959742617872752683856243159844561280484976120706134730033835902309845324781176226114673861643598316260266971872303244937926509237811174521786174169164983608065642793277752172325217218018711721824504045307892892182211240530585334189144939508057407330571594499628686138643643472867594180938622135883772328897192686258229268769329000446763379755469034832477954115072877518833229879266862858518996813666451115808641731690624547994648118819997112241921036647359365726511436512204277379954798531656607220829894810440715172973435226260202198793801079326940752015565011880287188441075509238510641748216022412871771688396716912580351603044734888199047905260724500592765401894309877125979002041197147189692936564722633734721913953032091553350384102886217757452594695940487874792087413879149388159163303754383071168632427273515157497673665208531851795580325853)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [231612340997093648073898871203169143809916768278913675119287981856978899579474,15482510456825118134330495397219727364278740273794685644907311439279988061013777953510,69727028324117409828213641173265739441217330273186139505907911833954859635137046836655892416690238325,10544838512208931323937250023285540027105758307361641378687,421300394004156905530312809271995163572776852379573541162023957401,1039013688625654724662596477820084718236208502120968706706085366842207155359309224942021751772,1039013688625654724660718973654211014105587993856801116116157939286048009105323503984580867054,139453255490034989368461485561527803686736103294175247066496198974027492300828542162341626297291387903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 25719569378620180078091568922164785686691626637695988183507295194843210253174794678229030868069221364311866334168252717074862520116747485481169646885235556019071385946923237063748277890895924152689210549199968047136221109975005453096251411265919941208790337073864628368792845458861988250027987923861114122717908075538334318994338678269503291311520238159690264914828061229307794039732987603602073933919872568681120070874139839760211812511444183016051238398259758293884571499552514134082046510349163227315008929442394236388605835372774552335137630307181849574092710658441157064213552412493047901477793281378068713857777542864333789772466378114155771240804229109681534049673698844999916651074225826215502284407856744795751755276130696773374331669807784745842462426911113014850269309754745078921453802576108556015598922979922707946000399953366169162969237401469847561498906740910113565523370814537909662129043275027614518462743878593345040742899982807762626306217967603005795945900083924192084680387078141652775856778255308199659982943075526824753103909298745827649133048163101512569508287701586340458895096631828121995013160682560788283058525400439887415063217027301963724080833173777706485233831923485629620948357389315409595333658468502666101811696471516573610572022621464928450312238547172758419655029928121460529634868516332190422361692849130784021944672536166246509540950607924630514348054814916836654516479078351951079037802848169032837494961147510102590182448378508367088995812233128756762678191562324022809073425840526715067227330666154069568838419609756300201071356349286376858955873898594404435602086190992808364028635848696437109553420176273567717828374764271154303336149396768651668085694348148974782592252469049493669909929614160524061055496991329709536655596957575088563813764999604211763488205498917295117642182629000320311958052845627265601273212293225778908270973524597798933891008047509467346043054372216377190295455753557616103035706495854985510496426747633619381632998349641175441049738249306471439607867470923119262484947205299248755690584090702310918443606782541170652922467821043018716177595444449033093300575252782707837022196714619974424249164715383348945105091094024776761834777303852509333941335305995938576130411783388328025971391243695897385754175410702902332662709759322667935330777352616478980899276066330332360205554854534180739842261181181283184663941073497221694638387659401621095756241741047828722721611219429139613163222868957239866958243767330647618081409663927245302381907230342754590038985236240797748184367285574255878441938158043228603173549212624204664808448270633074783035098354356649048255940810995358457820109432032471427007972361995301031815482106851687499565948)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1142363334427361269376597385592053118648108048301554750692603355183084782324646692327335518533375213286570,15482510456825118134330495397219727364278740273794685644877600878337138934416198972883,40891873363218994328232226607904212,2559086914167899050189838049148368012916181,38944762048520955651369154661365207,1372146123917382334053000186165028526536153,92081026441664704099595593753800112533345063548382,425725467508400062884450861493345510897515755131280357473479926540234773993070887898022057943668927514875189362107344688616246952109912880476347173545909151866053309951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2028493215092631505643438327963639952472281426134990120447565850807492154637263178931786288143125957135984309626225163622776352647864020244700769270251006994480773555333717039150236735405638513426648493800237572173968407749493076455538132880833665625333644635781548221215036843455707855819973132897320252722282728710285769586882590507041316978196216916767059113038176530468306821822773604932306952563749454514313906699298087898241346346749619534417398897582692891562626121504460764205575394697040124445806042434005469791760811927018175332885407667528847692844820403874344749554524920938390295603351435500699737460004836140616575105031796049638872287984791976039608343619453452914992320959757228653540603313020559884725095227856237310979780429103057170406983588983228875008279290354020266928808470440984528939014094329199415433908620066457919670138386296952982413918813111988658452502786629810086209865548060298811918285158682549383226700578165403464692532274897217276002463087788560138302314513830890440877368237644101752728083001402968120135769004847938072385704761545623470244886426092210623913192907364821158226559029180362365052832378930700110951169111101960060084101464022099066606859656800271717613617087440405239557547871791311551775694785640949038021982467034679450512870012257588170175792377051318333933973176139176333157387960302913009701003076944737918887370572855416977934972565466982111796042636309150572034927855816351796699997245994988055836778372046333265356663219093191204863433722429275574797871716309861931090164921153245832111316248485435615534957186116108810947771805101878754390200572908395814747975704683409065449878465125531859502488014430103948629174048986565868308323837962441023224836637102283743622167600326362228774086230668518585922843772681410709520136075078710445286163035060846068657116867820237935233421982807869168831687343796248602687692895691558072826010101851894755409166412749084073757854091912205241836242262467553293772371127156681325433563872927640378158499374605077456242151916946604932145652611154986254603716838460249439769058888074245530427444176241420522085336697594593792035903162855447076597989711197787128061213856469999091614744966401466625141591947835117526086516028012294577959327870533989041720016197937981805784637834971698967921765563639208726817615405280553614696405606108520075601518643697851325374146853606162976557284506080389034123827882914640598268472440244132770145953314174459830322059814260084220057834250602404785988936339028788350240713421412693081662798057209202910536642260549988645345611781560497576564837510546628855379544136765873231020308153314385691909353279921340867778720773054046821490608148949401746859300884901220201288190731482972469016428734477337202141954268)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [12550276488106605273567706829459027081431130161862872898839729541027692772525736102221125976929855,27685492292520051756864543901482174821526362534860714269974805122165126779371033572930,15482510456825118134330495397563015352571954951005669718478578543570327786524382443338,4697656369363630896376757804726646181345002795197119834366760562277766973802465873828974982726642081551660915,763346700789882417974265062139751261263812432202479539,68340321279638189369075811887779883989203781926754113085406455428968298125120881203256727270861911549625648470984096041388316729789565125420364542883839]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26386344103913156740101859210076958421853153625172782340021222369369692069811423987665648134936350072220032273664209310853449657078555116864086991388117553657562212504551126761059390639173380004633666107876387748276954124138463003213189848353294727579727575277631777354322754974618934783340641356675556997189276759797237017585120525849155117567707060084764355387423887168075262866934453983781119102655685918039988055661237908111659582786529015906303597746169014473214914325084373294442579484020233699439337884496908018485392875547326391224165450806225408420217647151180575532858713280535679708127919324928183915258756824355738975761499133158543799789223798085110224866541239470130294504125922869402397151242704773218597018434640093834973130485401128979061436983572876560620977692099137799465105139400320880252958181267236651757190204209170467959816442892131260994567742660323769204517330070637025283780750559644861816045753704498719996273426668752815033627519259834276798436208647749350881861739459025359964404427720182556623676700802333481286348558081796345273846705831939875193941980253611673021675910727184574105084013342778697190016112137197623334141559383177579829050462559895806202471022140417373657583374769874484799677196291413894817339602848155845377126865706125786018639754791747660448322929354802169850850085550462999087868180312988228086559500479381559032591051213725197898197579739202283635620249458816780152574351426695864115064643849772614141320632764888635212521749306108262058627754157023949588583792849861866856467527167161731413151350164196555155983057283068673851921040489734318209484402462545823138072427332961483328277851385451199023719598523635026900944393668653107094884852188788028979619235288428308779949292897600278651726676828583705005837462468744704767676527718843184684902569916583231640531019868136262937921556912975523292991262739039107505020091251390697469485171172684571791101440739657343979150218946525110473176216579172654003288112994073028323671836018154727596583354425193581081906757193554518063039398430398989232945146693283527224687929705972233349869980407068786435846628456613467104164946962564657403986498161695481485797864650593809919247910636174482327259540509875793651258848092127971198071499942058034655106005666446665858918594648178871276702456434175312002015687443461325622377233250183421159556051143456176175723136045047636844926222377660908474518355968895529643748702214292940636649123473203742504185750521176398014246823062317585115313336515776891299153056016577960634584576147515045261006285741683549886510424946165568047303070892586781881301821897435407564610804245944033724804329255560041815731549811764880711909068792388140263993703922652892169248476)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126832725662311367756435418294024006610078172940998987236154151909943999666428893689133467,6471137617292096751133777456745589411463418167251852678410321908873633,126832725662311367756556769322228457772394868176662026412427361067876049155893172996520355,1039013688625743654798148978056013958575617019428309569699912889938419539726535963025917196779,126832725662311367756435418294024006610078172940998992554202286719191928644979245191379437,24296389416942341698269008521676267708409509999084557727846360447392041727843785210812706041722383210017004035586373240076799]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7909418580931907477176927443914199380712043903795007370101835643378056368544082643348182213036672563433897556847112101399614711203041422134480591793150923674901054666643383917029779430024368692215778015712883496154191086191069870451235984201172569717798888044286574127181713197400692028897153381617718488222224045726820051248461617524112432678886461790462378103703268686736400314414828646741552709290106027242380977886634369685847806259486831679900446730427347327704185691041686950674844114205548267404819528991697251671269740177656320149034042445823399520102665724302358592638183979321615926277716653069253048251364651398525734761668966946082442500040546539052356144864052444976942256968071515831613707107902024652960587582163981054491833160409559127501700913422294040270381817319975510522969089909727437894004652903457489115116552817125002322439571596147106731580661030470352469723230567634430545286139232176071043830257156347643470033376463476360917893487358154676247845601200212644377934206980543185787228662705389745834503922576403575410411651223281813108570643669373056766994296050873608577560357337571617566212397840235821588422783873474111339426075010070683376793341509568264685299495310423159784333322749238007719121979054514945686456419022759625491134884336374289330494920762736983161932696496031108421498143960774648036427414897198851652381386305508033790507757794640241293660979030039574831881562302847167450917766269435988882214278743208122933532009420413744325716770722601196992842956755093465351600107980605328645513663926740719415040815001337130373474226355862311628433594680500010286838211394322740985211584805242920960456697990256416693109680774413439094854589406133328093238175830062408903008649434355027067800551114139819236483136583016990368475086758084899681314194742422882579698297771567585647661132234154434575662165326876958247905331989704640330672622457735811726187994302768716623172082345842600455011629852488012764580971061758669934949830587154209892205409389974511500864380666566754627053923073006273481523605817543035701868934290834485138131494838858087626215596532370359609999965906543766579433359517626462625419629446238659367729596889873703445194185582433839541214473023168448775816235479808870638707399942403227598564086129470741286648947194671604146598483456601664384451969197379935173696049258315329548206010687313100462642321408402165260339979775959094354718158259187077230568792469080220416246155028849680069902434184835863462981683070091736295190890869340280159527422664971198643488828560028785908283757682002280627328462097797651042808393383603998438210607139579029612450513738160209082687737536337937454518754175965988958932898382424748056540253925774584560476298319280534642499420)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [29856826164950110480574959842736642,126832725662311367756435418296635354512742196742142243177023172603697805284313422717107199]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 94090000796266947261089796355074900941102829185854670857014754266407835230628056548436309016545571586505554844151719148384375244972851940975767497328447941788017056190495515460844502236607354851633752075662873197303313836737278322299803707576269165099196385423909443604342026335545398062153756048738816886923771146949370610474254160128555206135873156907425256905359868898046505554831473486645772689611180050022994468530189751023466554292991843702751460917165769306045694402601603999282171448829525274971780107067558353130764804281272547058403817691160144744699361367638156705866581850480162449161043971537108986425727129030293083884928275576497214715803571513988467842453011371253192944835737955705011395807870679504784709925680676972383301836570373474212031598744516417545831654719358100063215591809906524815101070971499591517515006742639639163594517988437555955788536454453926539182091555314875258789547456242516688913042355454828059900839400013456392895842061421424584976495578964033787970500411925856094301958057134381165030805728136751214617416875395158007197138525613883609532853914819959164135760625288503581252952905196233507312018474517843011479417931309176964317771399206728349826204817232982532244271605702300108695713713593072100121567966403826103476801146779068655493666995254485366136628567989742517610565169260683655901928402618219603511246560808086461037654766433261674540695906167379842087391760260537719784990925138737255353061747121347274441859170385755604850137086448317734462010231307417903929941108740277193851929908688891447470959975276828066574628266046499384670693090007286005053695486476502122919112451485256798073072454650505269165611110552494448297893782619294588126661112205992536525294228519814912440607368648818513061869244043638011427082270560372471657563991487371558878299800619419584157315324188561888572283973565845212804339087192302285315920943033300177735514492263444265168336204692523525756358621861967703474873966151176277209695765332144021459966355103806010070953223837565146869370982342138110680990995650957812614249535776917925939966999304919693483315897517405632416684213060216290685336395755086382398320126179142419774190557915429263343930246518111107068315228011002012750550948023292472806160864733977706072072903475735670435381487362259251662028161710606033767987402620592406560885006639660260047106251683494985701531035615264959355997860262068931265467135809182397170150458883628021823799566550848193630448353460912954554770592625334672345010015127468361999984319769214260118126797542190002260423944918151082020297383303201428604736890303175273951266030702392848860313098515054427688272701798883870000034088059747828410696441796550331955938332)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1889954889749159928507140551418423750522307162328452837499798405198722026877074438,167499928180405555666039827393266596955,2003750069219148959219023051684461569031260,15482510456825118134330495397219727364278740273794685644798350955158283663084095651214,4679301660927343176201313124757834651788326132048221999555000293478047641052126926151225034162981571246800292,15482510456825118134355181782498768272921600787838933496052120359538703152013931298229,8511600137222031311703555368309023166330788074587821123042021638173036319392574360428698446970336,45945962304215308429095131490312433076162059041486723565410734383892418474537023261170513555074478920711168408032502226206207]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4973561285810408429119024323099217717155564732552627186281711654648292492790199935723914848298330022906351968447082086263346711662802398293105200506602877552445115987636566059892135150631465600519716684591192088600721240787602541897286886894180359006206842986676209071930852299836729783257036876197938278212186357172557830913516727295199959536587700060312606259286604163426667569396565387843035226743246268760503300498307112436528489543534292343370112132244550171906489211728362614972208855328442239231939699794314150834709589534754550668290944737326547313511083192156947785703689151529681571096866881472397296060799048502966559415976654077656060662913109666139188515535444780795849085119555719729091591173172081696482610340850825007325373983912958952825580149118969515765754503511770019206375359708014219559738740741519594378338740142430504034408922736977411630094825879595037112636627877482689611577024383113099967045266050758474290698753526746591549502199813081494011171413285689958636252185973253057997185423800864627613681028871362512418480032178422244957957380039798510969568802061362636603577631540135673699616952470098476963748656892617190750320833162866491580336137856968474725240549566192021510910988440134701712716880104094585217662258907235779005768176150874676852292681206203431583990499375287447322197771066815919424379861038294336742620153517798121516989085771617725172053386944691256078389585309030672365330932280503440356332743984340395635855465021976553877950870340066931555193593302005391365161819514701582193281763342027564260596588715243674008708560055399989273800404540771155273180108307925861594793410460433540324722752743834508787844162100414590084909281925192642987713918033241449485236107204977377422978608289914665223099272846954881431765427021962477487246509164849742479934530401830984405069351821452438822933322611313001380981078067617970351279470697310763384361618409220823124398470259923534465770493041801223137043828301925769163915804335715183438704152187100061056187753449213468244482249697230553856295900925093814389928533517010176139763019172299542035577688007809120738426007905613672689520474313865043915829495678135266646185002914311690796997922332146142453098492819707209235359721048000738025102444044059951186127887351966710074812500063560391156524570870190662874605693271151333390403636355167942054929231935767339165362080367153220552083207975486054834046647176822773783044067047831253432345519325562473533943080405626030594016533467370342470373210684330658293480586758238391296201041859654515317816905314616717462948093152861676141679307667197900007496614579819684888106545003793227708127740969914701688163485378929419246325277848055153525502188449566834400017369313371119805839898893608)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1889954889749159928507140551418423750522307162328452837499798405360851613462413021,6179393204922288886552984727037808376326283809913328221955,1889954889749159928507140551418423750522323496547490475513039479991467326736285642,6179695556732796738279176252974855833611692028325949489112,69727028324117409828317408979724277179961090259067352395106529986255032402508551587054366042974437375]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 18569430246424684354379440617748693619542269139152543379891439461087586026441309472725881846342961300597959019255272399412995549103638373466209562677985088323642501984644649392254042499252775527130389514119256525128232193800574186254547629665252525468349052257921251362305406358307350510943872431944683337166378835897893423560768596975704628340276043646919013932455287924263134539320209520573549202435726244366724426227159130580653877696222205121506417107592035237030563380562715763563954870950011553227063737836033749059023912739769492087828012275435378161181065177776923263368664518139237574226361804207486487386483806912130148215356934983519259158644214745653425871199427044972213706692971744002258977471309097396310181699104283549445383040066026790463044319032196099682850965730083472414112759117005814469024357694676510250867215187102018605011615057588317299488620122421124367102961566684302187156587561336838551249373583751821083112599724960662514802693206157760074199568156969415011715847174005217231801169132924017865928823864720736294243613082328360323506473502601582386679453450397506885952715416015620544573492609556865441962912031261681601524969001321985865906634095165395022506746126204193325191041634023415880003267639509347653631073400006835802924040438518813646928765669596204996418597091598481408631345600514320736224304883412784347645232121214483425540842533369553298135253488304854629989599402941113332425317886146135043460637037878003930883451920772289217315286863940009829427195710220768878488270385256397753737670803789657417353439508544808758316263978827059451834360175815526968410301014310965872958755753095511220194700877787484841583896889930547412082231871619886917104393676899706357173115946014209018246092439004461478742190329455766505785352270802925988661737131577079443359938182437369361117270750579007676554891110363991505475306382539993561950321049587992477540544522740718397988909562799352022232430062724581131056614230964721879114430587117139032752510337069609018264831398538068245284086449056761285530862012253043703682931989646769098037913071543268238512836272772383620435889923033319419796100085103273523682825486569167885793673892269916210531700612420605338301762298952738370977199431801597244740719392903440942789466590945592148201538902970860727952461312122294944065655499562043288280998130024761960911862981115456614868421116600380929950201245933660145894132938569517598010322125688160950014649827497531367007850544329631100371569854014933981270429632389793209496495606042708264838474519265994846087128181505745476825472917278781673594856089779653929256086656229717050808244064512645731580254565154549677991331934825290409727102996146042411387323702045917476994388932186157512213212180999164522695691879416)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1039013688625654724661713054287695526071416853370597247448172111790465047030115920690341331052,1039013688625654724662486049878536069215609546027172274298846635995348130324294123403406852254,1039013688625699190635881848636971307317331776539075841103368454013003440296082118757704646916,55319003832161879622126712244497656514022402751302535212305339856365434702009065661926823554198944415241724051863,4679301660927343176204297064242992328366850394794025331201691103554629249749472977516987059805187855039447516,11374752235261752805951711099473962860603490791,3364822251185499830906018740411550212567472286632058365643602708253668923040023031,82376673365694207137018971601656750605807152963024163111943997558270967091687595305662297387110740492219098743295]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 21658880309049728424865466323788973563898463980140999239022657897822988807149081667179951658783715159323453232473394276022336493512638538187737458283660499534225092087941886702797196714925293480893208891585943198933106021641092694123796701451068878014678326853779658463261178705248242949096725836245956786828733394067499990439367818204861099311728192532448591271738150694303172912720600992423879533609975436061544910137522881943865871237189318363197255697997990554868337979126240432992979414571187483970367842929984365385568796969210427797027996542021366090314772119535448945871846456675951525445072018133950722928340325355806113825227608066623119719424310702750688192807296669964731591801577120993509997363758360716178218512919805491660576634472972747513317312380343581514275858802378579732596670656224824036386130003814050425788415635290473305118392402031708885049653306805723566703044013391593376555397583285810692757349681874101870585673856291614076223724003805133653869736054272457710638969726374368104425269987848615557711966286558853829600209760203142407711780737297609397201035334009793941014624953657935476082464435528454997406240223522202720778118705507044159122964818065569928651828000423513664400298932024984283477863833115487954330420533262201670702901833549119903692042211528638536461359797068827526272887001249489472641460672249421241501660931042950380056276562412870558158340029016741817539087447619105680478041945766116508079244045475065819203881542073952342765776386437199416886876204608332102993780444245589765509299482036591087280164960365432284283560957365819694244038561805341347935648229163424837837223248403482183619632430461037843459159353937235786395781112851579888493219254197617565677980846828872181344895615143736267707006028683249856592019619758117768033564219402199780352407040115803750107445161938823788669919523064040656727184896104294034864731957369474172918747341537038080654857163683981278214156875559608355399224730968886496729142375271662506201674101946342088341646390300123749926548339023879682936916679821496492940630784262717769697357766286160684618667845056867711698599446319885344456091459287668657750805309507594116098648923608404802615309372824701393420171228583239394167016955348759404574133907675613249730226768111668426999863373155347562671406121248779740422379778578159547614668394764128837586539269219711752876093935552063972327304351052896601905862541241543003524003509903888472916277829480120798547217880702191393232618231413549037839433635551554809254673277205103891327133435286426959084543511757333127873793904405108163557589711374411631142962923468518185591755919012483751394391771838880781632732563621502666328971033325399077067062548783258391441105332996060)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1889954889749159928507140551418423750522307162328452837499798553006861797176754897,1889954889749159928510154026183931673940625096171744811529799848576471062747923271,1039013688625654724660718946664644661806460439125767211035864101282407684016180191653313758028,126832725662311367756745488948898634859582830241006229104455289173906025569304172315132927]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 19822195213857976724189392503200035455473327214482433152826538965447013491885399574262499733269513010884300989117832542248755116589815978985179187548678826514636145306961851722219706494033130179351314097229689597156122000131324812155138246330074611458567808034259150654531777080088063729625104824694669786692199275953470949566419630631584098358077511422057110245174743471662257503146755384966794340384456232038405891442018364197831511405514475144549535072819364537149919774630490451263654130357402346818680120789475364434149342186029967821734872015548815299784827856583894590869611242728869346841834755269239191041076447125487651184369919732516917920219344591997553534710744534116697416907003609021176537196286387158866862881541448453478178966045927983064480175331416207780672276548212639423904623269995791633487315671257928922791627078687118889190110021988888741786827221685379461505755299226731506852849453721075110085276089296643497579470629441886191046102128357056069896997928840344076638222069247180805271791817555857492286008849839208653384143967332211959844769940775054618059880724164343834253843820638276007700490680372377596821542679942566124973955831968879817580428929566800547074303482695489325794217223146629396469635373099947149206348285663929029714566653899010754682095453667248292711060603225917710579413727882999256957186155543656959380732726850450177280492222421547167991111009248184113179969466702523114698186026403683813460057144514872438833471594539330080248816856451990921310246594926013917065571728681029239599281109825867317398812604713489046628103422597601024127417118857888970763327800717614790358204857432752596209847646537922916298861738411908975534208123453984499914466759688103132562142096014654495281984243340261347623675791781784362321989600534294620755305044879929663934296493295956082438273378774283526449341416314209190875427017248317721538873551415973658560187863472431912961795227339392727144535356459182181624654452618123538918827538818908996072480794708433069052809228321002784647231669831179318175943384170838352534382858405390729044250432552830037999980276899784845251220859969159240786969072947698047001710767927348053235717510830709448864700285917683405528748822075524434378652433624281206134171175197356416805943704056774733038673643235962618411434181337300260797222363811532556971632049508140932474529299622947120330581618784388821115574595005485690572678860344608615424095473214231525305866129497685010840328953242839553483130404346442135902865426786029954799081936242800867155946195517685489020894921893085319761825464461741367789375534733444758140327444991909541450361935828264379327717135443408232977677521750056216880570783894397506269107686214812)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [28162522461252807505535193553841467954550790225393367372450208740064478587]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 380 s26 17408 (Replay.Compact.unpack 380 17408 157342787951448930759644628074301198203080353201652730502055178320758882084653727074925854864281089475034231888531312034964643281146688906136657826946875833421347095096424566395656235685237862279787147520697307043419554359973682316813014450990931399977401127865866555896629091432417469101824765269024872824387084566457286658864081150115896920450073770289183307001440483820270387719993201750548506636424349186635083271608358457151190878339232442988448753394585453712253736551139247760717895676397007493298513653310307487176484716068223605608656393681100653831699682514719604616804428900274649473788246284320633315533770133936954296919093778116201244921885413264710565746838311381817866659270201723409481673075206439710939286868325544598029913657640750010742281315882916500291330700884081630866378436107117963041433943052495825833840960375753726604175127435131480140101344799506665652442376993574134092389642555545608963635588641233040170342533826400307354184125052423668458368174747104951479498434019881117044409218210125448408533310077771904486360189717527335356027274313385539794936257905050095432054088312524131959301133027983649328637089227031139891039726205065497323337589868797051405832665123887307595937745226076347710759037322922735041019420213185393415951512263563918595723135422858940044672460839566389171404800090932377497694433226638100188727702942180069579285533383358723617321634291649775361119532922643172262641337918011939451978031803906047850371970153661756248240642688952744197590500676229960501010454292614770564031828399337293486521646213241999988623584564244056652700176337513897545066845197572890101900575355325905519685162079995400650806968153143515464475206155036408489570158685457547807185272467138396793931655244948043166923698353854463699874658632411445333122667521291034061986242400821980784980499750293422701966726079162188725658734876597279363592740353624068172137999284693101945478184465540122680491120904186055916282952244543845383850723934877518871753170157028209151802739996)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553254255957710528784003638070856359440827601331505089653120481538080776 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17787
  rw [show get s27 17787 = 68751553254255957710528784003638070856359440827601331505089653120481538080776 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553254255957710528784003638070856359440827601331505089653120481538080776)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553254255957710528784003638070856359440827601331505089653120481538080776 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553254255957710528784003638070856359440827601331505089653120481538080776 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=65 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b32,b49,b56,b61,b62,b65,b76,b77,b86,b96,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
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
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b32 b49 b56 b61 b62 b65 b76 b77 b86 b96 b112 b113 b125 b126 b127
