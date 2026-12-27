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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 31338833059849)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 663578176264681548157429039108) (leaf 4292877))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 18143082831881) (leaf 79720028971023))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4260119) (leaf 4325655))) (.fork (.fork (leaf 48932092846101) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4374809) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 85216110813211) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 703197093815532109814848192524) (leaf 4227357)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54428308889603)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4292909)) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96214716899367)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4358451)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 34638307680295) (.fork (leaf 30239992635415) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 68723570860077)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))))) (.fork (.fork (.fork (leaf 4358463) (leaf 4374847)) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 802244386511814691661852196868)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 48934106505287) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 62129454063689) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 827006209981051255601953849358)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (leaf 4227409))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348761) (leaf 48934106505241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4325725) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 67627683438675) (leaf 68727329415253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727329300565)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076)) (.fork (leaf 4325749) (.fork (leaf 926053502972490749277473914934) (leaf 4358519))))) (.fork (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552763)) (.fork (leaf 70926889607261) (leaf 70926889607229))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 30] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4456839) (leaf 110510650499207)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480)) (.fork (leaf 114912455172233) (leaf 4456841))) (.fork (.fork (leaf 4571529) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 4505999) (leaf 88520417992841)) (.fork (leaf 79724190703633) (.fork (leaf 97317584773257) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4506001) (leaf 4538769)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 88] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855))) (.fork (.fork (leaf 4571543) (leaf 87421711769627)) (.fork (leaf 86322065793051) (.fork (leaf 102814874558491) (leaf 120409073868827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4489629))) (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 122606218076303) (leaf 106113677910161)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (leaf 4489633))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487))) (.fork (.fork (leaf 4456871) (leaf 4571559)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 101717107974323) (leaf 134702322573365)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4571573) (leaf 135802505322675)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 135802505322647) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 138001528610971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 141300197744829)) (.fork (leaf 106115691323553) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 119310502109321)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4587977))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4440525)) (.fork (leaf 122609439695047) (leaf 113813078204559))) (.fork (.fork (leaf 122609439694991) (leaf 122609439662223)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))) (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (.fork (leaf 4587987) (leaf 134705007206597)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669))) (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733373595)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (.fork (leaf 1178595087991454503742496538716) (leaf 141304224555229)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4587997)) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (.fork (leaf 123710025097375) (leaf 122610245099727)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 1183547452611514839356069363806) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4587999) (leaf 123710025212065)) (.fork (leaf 123710025179297) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 131407411798191)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4489711)) (.fork (leaf 4530727) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 136905775554793) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 138004481400955))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 16912769148)) (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 123156980039726) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 13087703092) (leaf 109963242962996)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 16 0 62 0 (by decide)),⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 113263120072776) (leaf 116561655005256)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 138551887888456)) (.fork (leaf 139651399532616) (leaf 139651667968076))) (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 117661971955796) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 139653010145376) (leaf 139654889193596))) (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2465803) (leaf 2482187)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩,⟨(jointC h 47 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2727947) (leaf 2891787))) (.fork (.fork (leaf 2891915) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3285131) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3596427)) (.fork (leaf 3678219) (leaf 3743883))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 23690608656)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 32280543248)) (.fork (leaf 2236451) (leaf 2302115))) (.fork (.fork (leaf 2433059) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 2891811))))) (.fork (.fork (.fork (leaf 2891939) (leaf 3022883)) (.fork (leaf 3023011) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3793059)) (.fork (leaf 3940515) (leaf 4137123))) (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 24764596270) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 22080290868) (.fork (leaf 24764645428) (leaf 28925394996)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 38 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 34159886388) (leaf 22348824640))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25570050112) (.fork (leaf 30670323776) (leaf 31475630144))))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33891549248)) (.fork (leaf 2236483) (leaf 2302147))) (.fork (.fork (leaf 2433091) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2728003)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3596483) (.fork (leaf 3678403) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20335624264) (leaf 24764809288)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32281002056) (leaf 34160050248))) (.fork (.fork (leaf 30133567566) (leaf 34160099406)) (.fork (leaf 18859327572) (.fork (leaf 19933069396) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 33891713108) (leaf 34160148564)) (.fork (leaf 21543780448) (leaf 24765005920))) (.fork (.fork (leaf 28925755488) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 21544009852)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 11 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691493500) (leaf 26912718972)) (.fork (leaf 30133944444) (leaf 32281428092))) (.fork (.fork (leaf 33892040828) (leaf 17517494398)) (.fork (leaf 18322800766) (.fork (leaf 18859671678) (leaf 19128107134))))) (.fork (.fork (.fork (leaf 19262324862) (leaf 19933413502)) (.fork (leaf 20201848958) (leaf 20336066686))) (.fork (.fork (leaf 20738719870) (leaf 21544026238)) (.fork (leaf 22080897150) (.fork (leaf 22349332606) (leaf 22886203518)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 62 0 1 0 (by decide))⟩,⟨(endpointC h 62 0 7 0 (by decide)),⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 14 0 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩,⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩,⟨(endpointC h 62 0 35 0 (by decide)),⟨(endpointC h 62 0 37 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 23959945342) (leaf 24094163070))) (.fork (.fork (leaf 24765251710) (leaf 25570558078)) (.fork (leaf 26912735358) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (leaf 31610355838)) (.fork (leaf 32281444478) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 49 0 (by decide)),(endpointC h 62 0 50 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩,⟨(endpointC h 62 0 7 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩,⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 42 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 31338833059849)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 663578176264681548157429039108) (leaf 4292877))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 18143082831881) (leaf 79720028971023))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4260119) (leaf 4325655))) (.fork (.fork (leaf 48932092846101) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4374809) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 85216110813211) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 703197093815532109814848192524) (leaf 4227357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4292909)) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96214716899367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4358451)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 34638307680295) (.fork (leaf 30239992635415) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 68723570860077)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))))) (.fork (.fork (.fork (leaf 4358463) (leaf 4374847)) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 802244386511814691661852196868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 48934106505287) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 62129454063689) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 827006209981051255601953849358)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (leaf 4227409))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348761) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4325725) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 67627683438675) (leaf 68727329415253)))))) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727329300565)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076)) (.fork (leaf 4325749) (.fork (leaf 926053502972490749277473914934) (leaf 4358519))))) (.fork (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552763)) (.fork (leaf 70926889607261) (leaf 70926889607229))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4456839) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480)) (.fork (leaf 114912455172233) (leaf 4456841))) (.fork (.fork (leaf 4571529) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 4505999) (leaf 88520417992841)) (.fork (leaf 79724190703633) (.fork (leaf 97317584773257) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4506001) (leaf 4538769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855))) (.fork (.fork (leaf 4571543) (leaf 87421711769627)) (.fork (leaf 86322065793051) (.fork (leaf 102814874558491) (leaf 120409073868827)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4489629))) (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 122606218076303) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (leaf 4489633))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487))) (.fork (.fork (leaf 4456871) (leaf 4571559)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 101717107974323) (leaf 134702322573365)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4571573) (leaf 135802505322675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 135802505322647) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 141300197744829)) (.fork (leaf 106115691323553) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 119310502109321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4587977))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4440525)) (.fork (leaf 122609439695047) (leaf 113813078204559))) (.fork (.fork (leaf 122609439694991) (leaf 122609439662223)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))) (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (.fork (leaf 4587987) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669))) (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733373595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (.fork (leaf 1178595087991454503742496538716) (leaf 141304224555229)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4587997)) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (.fork (leaf 123710025097375) (leaf 122610245099727)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 1183547452611514839356069363806) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4587999) (leaf 123710025212065)) (.fork (leaf 123710025179297) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 131407411798191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4489711)) (.fork (leaf 4530727) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 136905775554793) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 138004481400955))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 16912769148)) (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 123156980039726) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 13087801408)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 113263120072776) (leaf 116561655005256)))))) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 138551887888456)) (.fork (leaf 139651399532616) (leaf 139651667968076))) (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 117661971955796) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 139653010145376) (leaf 139654889193596))) (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2465803) (leaf 2482187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2727947) (leaf 2891787))) (.fork (.fork (leaf 2891915) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3285131) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3596427)) (.fork (leaf 3678219) (leaf 3743883))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 23690608656)))))) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 32280543248)) (.fork (leaf 2236451) (leaf 2302115))) (.fork (.fork (leaf 2433059) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 2891811))))) (.fork (.fork (.fork (leaf 2891939) (leaf 3022883)) (.fork (leaf 3023011) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3793059)) (.fork (leaf 3940515) (leaf 4137123))) (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 24764596270) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 22080290868) (.fork (leaf 24764645428) (leaf 28925394996)))))) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 34159886388) (leaf 22348824640))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25570050112) (.fork (leaf 30670323776) (leaf 31475630144))))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33891549248)) (.fork (leaf 2236483) (leaf 2302147))) (.fork (.fork (leaf 2433091) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2728003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3596483) (.fork (leaf 3678403) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20335624264) (leaf 24764809288)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32281002056) (leaf 34160050248))) (.fork (.fork (leaf 30133567566) (leaf 34160099406)) (.fork (leaf 18859327572) (.fork (leaf 19933069396) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 33891713108) (leaf 34160148564)) (.fork (leaf 21543780448) (leaf 24765005920))) (.fork (.fork (leaf 28925755488) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 21544009852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691493500) (leaf 26912718972)) (.fork (leaf 30133944444) (leaf 32281428092))) (.fork (.fork (leaf 33892040828) (leaf 17517494398)) (.fork (leaf 18322800766) (.fork (leaf 18859671678) (leaf 19128107134))))) (.fork (.fork (.fork (leaf 19262324862) (leaf 19933413502)) (.fork (leaf 20201848958) (leaf 20336066686))) (.fork (.fork (leaf 20738719870) (leaf 21544026238)) (.fork (leaf 22080897150) (.fork (leaf 22349332606) (leaf 22886203518)))))) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 23959945342) (leaf 24094163070))) (.fork (.fork (leaf 24765251710) (leaf 25570558078)) (.fork (leaf 26912735358) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 29462872190)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (leaf 31610355838)) (.fork (leaf 32281444478) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,29856945013238511299420266272559108,36348583872420101510567642270797831,204715715923834479875035254791665913871,22717804197570936019325552790081556,2795589178279578608743152335584827031729545696354209435672,38944762041267400733681391961640987,42512821916204311943080085215842332,180786690887057399296261342489443831838,3763488851832612090560235606052,180786690887057399296261375476134842408,32886730854116157514563312765433374896712696565805,29856974738307891843248747082846257,38944762046103104174287087970193462,22068687851214777970012097658523706,43567269502090665129625028923592765,186104251986542214742670987781759832127,4753999269073820604872522731585,180786691055414826934773596026428461124,180786691055417244786286724495748370502,3169205089899514502266808700999,2439314167801031911181859215795346656301133,3644650234838908665822849798225,147387617362,29856974738307892383682901658996819,146314006614,136650199128,3347527697054309484932488564825,146311647324,3644632100508856551023087980638,3288099320137791868688260272223,3288099321908733349556975439968,3268289863133344097525284802657,26854801702185222375792807223038051,47375869029293145198693,2206991148294064896001969964121238533673771585601999573098,26611640623527778859129845882032235,25962752021863400093065534578921584,25962752094399687139706233443356785,24015492156778941549673108508282997,1644360053834124851057981014944967000494202,186104252075675106644611919399380095100,265862232723678548598829126245079847040,265862476172014914599720371987679809665,26936109646286007343011323707789442,186104252075671479867369263687937560707,43162096766047774152942870219264132,24989711368122979023220606944546950,1677031141602618934544459755393754554142856,43242750948432238402841872903016588,180786690857339584946068513693184037005,3149471794041146863022618120334,265862476172014914599720371986606067862,29856945013239396743135804331036823,25962722349988821341376621411569825,51026217428439573146002515154119573955907957744179712616239267,1644360053834124907879560590187592115753127,265862395022569459364472591800288678056,2911758290802637286683556647081,760349891013496714025773096096321950924712764856275116,148459851949,760341120219373510069379499691123885335545539798700209,180786691213871151963536491380830638259,34887626399937359663776897543147701,38944762046103104066176506045403319,337644439194159096572332202881644892344,34887794776707811614253449079099578,22068687848796335998934887491473597,41657524977320113908159717963498964063937754140865,42594189297145527381072347183255747,35374632025900666463176820036079813,32778889669979767106101143234613449,32778889669976225331238991000703182,4575714140242945341170752360658,1644360048722908113336188652890461175058643,29856974723800339286011030179057876,370210605675735188022168430346980233431,44542568424457712653901311507501273,200727545010123037155373195676716568794,41945152189828673927506035142103259,3424329589804749168920475707445030308054542324329608958339328795054303,4555904682500627811459051950304,30830976061325863755319075577106659,30830976061325863755319076650914022,364893693692595524530553202105858855145,4476666848432088471460024291563,2674044785497858175912212893935,281152329958145824537613357308197146866,3486193907448872446047302979827,1101580559825538042718301262144090851154053824177017079,1481004570367263352856031381048371540398329,180786690887057403723516010550748516602,362235237938739197499084771006273753340,42513317113980395484144620070375682,42837340469862738669863241236418820,43486615319706200879726026239840519,364229079932416571308440481596694270220,366887535923986403054248095717254959373,45110475893359959425771834543509778,45434994447018386152554990564086035,138791063828,138791850261,138791981334,138792112407,41944676733798531495709248820711704,41944914447302065171209562179834137,139867361562,42269195287456958222492404841287963,145237971228,145238888733,359576781709455861038937973864737476894,359576781947169365753277156885713064223,146312368417,146312433954,362235237701025692784745587985298166051,140937826597,140938350886,140939399463,42593713841115384949275560861864232,142012092713,142013206826,142014452011,42918232394773811676058716882440492,42918707850803954107855503203832109,143087669550,143086883119,143085048112,143084982578,143086948659,143087014196,143087210805,43242988661935772078342186262139190,144159052087,144158789944,144159576377,144160297274,144160362811,147385389372,147386044733,147385913662,147384340799,148457951552,148459786561,148457886019,367552149684165356276360816226419544388,44867086978116139380684467528077637,44867007691916920606535985130705222,149531693383,149534314824,370210605913448692736507613367955820874,150606156107,150607008076,150606614861,150605435214,150605173071,150605566288,150605631825,372869061667305019767976044467540922706,372869061905018524482315227488516510035,42594367514562262008261894023057748,43243404621879115461828206064210261,168822665824880815809187060275447238998,41864438482336106327835994766053719,168824612936231784131209582632728138072,168824775195511031491360113047024111961,42513000181990477314493308056506714,8762595218031459531729805416698203,168822178868777292876783065939612930396,43163225779453746131677400647471453,168830454270226657116809349881002070366,168830616529505904476959880295298044255,43811946032154885476094455557788000,44866631331544772338139712624660833,45191149885203199064922868645237090,44136484395272087592125245222490467,44461220852975272587126889360789860,44217831937731452542039522345357669,19148456740462739700920832449974630,45110416416619516040888584421904743,168831103921424778598484417481879261544,45435014256477161523720047385776489,25963197756440607443559670334099818,32941148949223585481769405296611691,26936753373896771997326899487871340,32778889631290599103570857410105709,37159692081219635016118158491750766,2537314159353602726922352380637617653879151,2931508511770125558515583160688,2931578632419250345192301826417,3644646608061341711345616720242,2931520601028285667213412929907,37159692081219339868212979138924916,32291636424574613711617968346075509,3169281252668908119266956415350,3169281252668872081673844429175,4437086614293784211702045217144,4437010451524426632295009489273,4437086614293820249297304686970,3486193907448908483642562449787,30830500677841897104213320446415228,5070913132336882679712627822973,3763492480381300689683561189758,3486156430305742534773857849727,3486193907448908483642564022656,3486193907448908474844321943937,3644650234838872628229737812354,3486193907448908483640414966147,2674044787859293618926168248708,3327698894432680633322242052485,216680227991626147812073671582868935046,4753961791930654664802058637703,4753999269073784576075503767944,4516285764802221305012859179401,4516285765982939033117443494282,4516285765982939033116906623371,3941811461496542637806823084428,3307908778618033211142551572877,3307908780684086572792720855438,2753282622960706511864854679951,4991683760158784831759117455760,4991683760158820860556136419729,4952064842608042356492755145106,2931567749578026538715247284627,2931509719957967308410813944212,3248480404358026903089242706325,3248480404358026903088705835414,216680227991626146631373964474400739735,3684254645279851767947855532440,4714380351965818014969986159001,5031297842006212819711761977754,3882383085170482968103345066395,4991675297235325671585865273756,4991683760158820886948710453661,4991683760158820886944415486366,4991683760158820886948711502239,4516285765982812925730270482848,4516285765982939033117445460385,4575694797429831507103957062050,4575714142308998702820923478435,4516266421989107470946063880612,215350837716757361801984392577199215013,3704068939906147500674023887270,3288099321908733349558586053031,3288099321908679299764377227688,4555885338949590164649665761705,4555904681762703998716461060522,4555904683533645479585176228267,4753999269073820613670764810668,4753999269073820613670763237805,4575714142308998702820921643438,4575714142308998702819847901615,4575714142308980677426222141872,4753999269073820613668615754161,4120135278462438790265752261042,4120135278462438794664872776115,280485769175762097949789580204547707316,3446574990340905884941785371061,4892646137836059539611007259062,4734189810298395324043813130679,4734189810446059357424277459384,4120135278462438794663798772153,4437086614293820240499064181178,4437086614293820249297305211323,4437086614293820249295157203388,3169281252668908119269104423357,3644650234838908665829292249534,3149471793893482829642153791935,4555904683533591429792578015680,4555904683533645479586786841025,4555904683533645479586788676034,2931567749577900431328611144131,2931567749578026538715785073092,2931567749578026538715784155589,2931567748397308810611199840710,3248480403177309174984658391495,4496476307207549781085215986120,4476666848432160529054062219721,41216362206317068411627154429088202,24014927634359034497631122274652619,3486193907448908468247252177356,25962603507745050016945417319616973,36348613611995264012428742509990350,24015492156778941549673108507726287,26936159182022499016046890506031568,29856974723800339592255804840251857,36348613544294680262278551577203154,29856974723799454148540266781774291,265862394982951749853871815225852301780,25962722369331634563314672255537621,4555904684271605314527447880150,40891843652658051479112226904379863,40891873368057206489992163032306136,28559851261624356414445016544874969,40891873368057206489992155247579610,2341313509524280540927540774751361975095771,40891873363220765035519318435795420,16414829489969283978913743081716961672618578397,168093117060717444663871542176585149239248220918238,4549711394572603867728902718383357571207631328,35374939035030261663501614721929698,354244615838900883189965544579389297124,36997412994932974555177245632369125,38944771949623418457329287430148582,265862394982955378107340423002442961383,265862476172014914599450145013847560680,220660853759855111717377115745044271593,37321971167508361692587715123876330,24015403025096113002293316307948012,372202987712335879953086845153663128045,36347989618887365047954577283879407,10544766670267242386942714080437423178983288814222006817264,24487601269128945234103818266224774041730748913,1481023850745019859579198114395175669469682,108163253709872121097190598311940256327146248868340,22068687928581750510445708561355253,36347989610424589072672802137444854,1644360053833649465157786344317817163551223,30830976061325863755319075576910329,265862395022569459364706811967606886908,28558900489820572638091760171454973,36997412993724048735567014506140159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37647459406227226664881138699911514298376579306863024063921230206520166279459725510833912763050997931999164556264067278323515155355642285373530314945439289300486203911605066847531726495991884415371095165695760979923953968048810674342227659673291237227241511244172398888071604764884583861183153858829680687028239840778345227186812190447569629647676484869592062198401522957402576324446951636489879621421561213506259131114118384575113721543767547933750030194102259760144958986381983836315938749167968864260465618118659657986007050807242074927497144827499008496111390023600806591560318688197620576424818394545786541918178702368168778572303830893489021974040634282497349318268182841067626276154907310247363270026639030796595349270220931141347629143710552916703886648158688959888102574743213957474418738903501333700172829092086065659670862297963275042488872786504801636378924264862886428132460941426376810824085717188041585977447729828763548029333693627421480798487786265342437962389744594126060000011907203500193991953049575730952967188907222646044416085494727165850659322030220920230594635076366872297641584436342286755642715928728657688497951572514841225313113491899406547646841494058704106735194739305037286724333634295561279644065444178262159822840848592149326716332511909610560561679083538488296805951068456848543231931668501274070011029814117525215056927252141085538318721759952315114828237019076988628818302576311324480590793864496133995737808338144607831786329631297969844318242740337618363509554040469686802066013008187282216988807370041271347457896980062012375445622855241071090572270558345243949079249304592402586434338442884184112755441977903791387636917272025437552888803123428674236345578554686914191124744725562427271508626146394087755410405607384745583850508815291497069596495205313653867464159371386400420596687724532468766307631615989100929675770886285409420355164290410796558822847940142893842618728045189315688222887333826696485579063925903893261807504030228978939001823255029581170156970005790424423309422027143548334183507113692698027931928878076667916474700391657366096966729154149016354484921906160783622059432368416643139029037153581093988361573421974777238380127699402793340186742591171462517797007038045301246685942595342833334034274837289523892502218329536774611272488671474366595194680750549908318487914996662905245388606387791510865137630126146487672400633696916050462079965610650771612563933949568044143240254033854612356771889602359815576446352275837076445156938228620177123265649380216516814944937237801941928405646159576404675197758158025303934715198180571090903677781621954183564254105295842459266172511583391534175345205847709369999452173768475800824683777788712664375425138956988238846069263594415684650521811778684288982082309146431086531368844809684928859544710673701768538932663181349192632613318895074298254321918597709671582400497539052892138943979664987968647816532475745396315111961781220213624011576734088785089417818388104186794598451747827526696650336421187013614346027808522924460100996817523905133674072802333056114583406628277720440637738643014531306503668238854304566334828385970130019427225651756050983239081186073002504836525508806129182496745031133910049048776867864962983427591247601565134196901868030075048395375620287702136431571893716981131170541854506343144778592095593196966098928292066203477425784980109910750378162790084859950599792036341017695313685822043702626106811197275802170227552681067230290484752270597501894295052981190448576705877292492538166690766822364291657603617662697307770074605668931882191476892475827537618547077347209709875138949671019152903371198862636646493773896255240361494617089851484688582471257256512499604269790892613591572564168895383129417609065188628188273622897198806370045445267315026099157243939188919366882931091564263619126978693863459895499687282683035212771862973084583257112339961519564106701504062648688415233425963151433951630742296731541913587363821329820043642292811104099618471986955886734182005821544849304859562344019049477149374984084591724178583637815616159063481071414517134392552703681990364759543242223482898301407261876654642597843682022417637558769632586690290201218671572139107422492297115290311967915216866532371396551397587303215636074782033003091382879050316505675271280058406362265101767647515238915720329575338858459135903880641415111746300334805649303354434645936432510910682253091822638615629366)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37321812696675042520708286523019777,51026438107797457833998108786881445888919152082764960601412104,30830530399283615249872336041447946,265863855375867962913309200399693517323,37321812696675042628810070742700557,3479275619725248328983523385117586881175982607,305741587804218826545941785975734964753,38944762012251852933385782236811794,163707363415856724000925370810305104239307542401557,212690516020761455292052988652118086167,25962752094399687247816819930993176,2989209139297966947522438753201266093920793,2983764625646537728249396515536126483567131,3054543353746787132507406677828165590520349,38944762046103104012139907586724382,25962752094399687139712835882324511,1341079759528382104999911124498852189135359725388960291,3644650234838800511252675727910,26773880095735248403402004212552231,372204367015233805325378681560091398698,2068999877609126981555367684919829447741996,3486193907448872443848279724590,40891873368057206489985562741314095,26286993318060046824709804441834032,4516285765982921018718397141555,60668581112232381681842144953609831217031139583101666813415989,3288099320875715681430851162678,43486476661956663344217073532375607,41216391921715633288841700593537593,37322139533397595678552304642298428,1341090720299871455868478214488672755377476238050759233,28558900523671823897003079251268162,92815613478567410360157761855444102863691320332868,36997581374121130480728698708562502,372204042546194121397460360335843201608,32453905642403350847595833979310668,92815345891393793824637510284065707906182535909966,265862476172013705378482625205320028752,37322139518890485843187749662102098,751327671079381300143742187551609514912241527158018643,180786690887019922300633359198328099416,5031294214637899650934769095259,1644360053834124851057981014944960557257308,40891873368057206490011954241606237,269408099156990343750078204944663368059641247310123614,3666789717468756055520180534594975302442822852179804280407148453794402,4575714142308980684023291908709,28558593474646643631701001491190374,904041075565377917918433631717740013201130757940318824,4991683760158820886940388954732,34887794776707664004217072038154861,341258444614200906683808091031364788934652587824747120,2931567749430452586125570871922,168821191800840131848027118312841203506587338117749,268524664176451282985383825773166531191,5796994133755034577786113395244497461675590118990002115650786989183611,29856826164950110498593756398719612,29856826164950110480508988338770558,16414829489969283978913743081716961676645405312,16414992826172372786782687032019830715854656132,3248617029061636549418909176462,36348613616830967308897256181633680,24487601273116629221458566622823972569463329427,38944762046103104048166506657518229,28558900489820572764194761377583768,45191318289781158529746954191278746,6228786307182565075845311304769719412675682133601303859868,4555925234239507208155616023198,4516285765835455165716335202976,41216391921714895220887385137386146,36348613544294532688325962169225892,29856974723799896564157659196330662,108163253709872121097190618865302575331717933470375,40891873363221060201438896029602474,2931643918988211984657721594539,2931567750906282192812317610668,36348613611995263976402144514282158,22068687851214777970012093631697583,200727545010072261828227523482348884657,3248480403915305045320213467827,40891873363220765053538114991788724,341258444614200919313745958197302217302307576102359734,40891873363220617479517355325952696,1101591521132577405905987367026640840396003506485924539,6228714461587345058408055189233875411979739081919084565181,19148842992262549350840910433325761,28558870798603771284565122683507394,29858202820766044518222501761290949,2989205819798077798507227785252851453858505,353583896776798888393265819896591225547,1030085803425866628615685378766,1101589333251067489066889520813367703064002036593365714,92816594765811295166535952710590408283449515250387,52093929536524157817559,138253991962742876746046859520825103065,2337505251030925999026462626524,14274088589428934525289160130143254015496196829,86177518302,1611651070329456825902422628406545120236256,29856974723800044570495402229895905,26449272401930184010181749831209698,289791500574969112473386972039515607781,446104400660633770826765030,289791500535351403996074101564446773992,79197344489,7258713083013303670230472422430194903333420135508447859436,128983942544662694295178733459481759675131256476401,180791640716103037802978328794078909171,34238985495088146722386423364817652,337644682622696886934710375181049500405,3836087548218650282393803440915119821295817463,25962128096455789640779783964758777,285803329829580036330057194135986017019,29856826164950110480566163481203453,269415772397458143863466829732639541073837354066744063,24015403000916416018380015402783489,121319087369427989526499044688662689905019254313731,186104251986539796595883853344057594629,289786957275600186021736869247859725064,200727545634048443732645679314963469067,3644650234838908665820970750733,186112527843532957567920328392394937104,24015403000916416018380011912565521,26611551471292030570492455897830163,180786690857339584946068513695331816212,29856974738307892383735677410906903,22068687852419423748623281525494553,24014917728420868575359661779751706,307089591692813817902043931,25962752021863695313034909334672156,186112527843532957715494280982608220957,24016086405474498940258565040116511,24015403015424706445376282910921504,760338927966786844621247127364868306514914787930870562,289786957275600183955413390601866613539,30830530399283615249872344632398630,1287202962679106736687261877917840783126101621098418983,37322139546697403061859105378800425,25962752021862366931282223063634732,168093117060717443690197038956795666505882535039789,3644650234838872628229469377327,29856974723800044570455812294873904,24014927625896258540359344638300980,29856974738307892383735677411693365,252563705030939839788697532302248219446,25963197680277837977869680838185784,37321961263987309521768161523143482,32453885800303577860326058170487614,186112527843532957715061913427611226943,5427436234807343818367428924224,24989711416483701102559725712347970,36348613611995264102518327780741955,24015403004542750683297541253534533,41216391921714895004714603023602502,180789044280397931634582743388680098632,372202663164052316589805480618274984778,40891804034951787901624815785349963,289791906767859638938543304787067802445,24014897915335315691232747059417935,40891873368057206742160748763059025,180786690887050145888953636101090939731,4555904683533627465186666746709,348267877318712142683245419468543038296,2983764622806425916699480968589982935487322,29856826167367962137818616701555547,29856826167367962137818615895331676,289791500574969112473224703885473125214,51026487198542791141874726225649425525028707017680995911308127,180781498580257865239828013289903985504,180786691055417244786286724494137725793,28558900489821015504066916299674468,2703702151933648721566110946149,220660610242190476886619678899851105126,24015403004542750683273349849846631,4328145468409266096091802047338,4268724344014864689867306308463,162184233775764140360870569237741704049,25962752021862366931282220647486323,24015403000915973224453653729416052,186112527843532957273078714172829602678,196739779833645886687998519554443842424,2373971972710146969382724467216177908061049,337644682622688420911333418336500749178,2931567749135250637747737105275,24015492194255199235868844431807356,4991680133381361948492717265791,1524633828094222000489941549310446278022017,28558900489820572638091759902823298,318370714077836973693259138017022382979,22068687851210498055109441380160389,40891804034951787901631408023180166,36997412994932974555168432090944391,38944762012252443247195142530569097,28558900523671824005089457423029131,40891873363218994166107038874833804,40891873363218994166107041290752909,92814007574436047271985383508885440840822557709199,59463573977930395829502273920745970164684408445163981651415955,40891804034951640327678826399929236,26449272401929003310474641363014549,36348613544294975410161736666747799,6228714463779597514417037719306912500573328946035108549529,180786691213873569667601768049503638426,40891873363218994328232227413595036,4991683760158820860555331113887,760345506196178250000300498251129994219714480401486752,24014927624687332720740317417149346,38944762012252295673268945161786275,40891804034950016888066559675470756,116933333969600480352173641170382078465030152786853,51026487198544618018921389854297180131069602371455565826986918,28558900489821015504082323689706408,25962603507745050016945417319388073,5189536527178963755671484502954,2896650335486922270927977336381814061732779,3644646608061341673967591003052,265862394982954168886372903193915429805,30830530399281401352353118770598831,3169277630613869768457377846194,34888101777375073651259213396513715,2341300877396022094652780702639967132095412,265862475835275876673440246468148990902,289792231296310772607553017854593471415,26611551471292030678585444024488888,24015403025097441221909818387502010,354244615838900884223001227105633670075,923208409788094064445799510613870426216897841039440450599480988608,5620277838513471104152997434859958932336874433,4753995645838190659735691203522,40891804032532165068693313815286723,3486193907448872446047034545093,108524213413721979672592350405842613943800015459278,3005542694289365972313261200399108604367824,180786691055414826935007816193742738385,37321971167507623768772767603921877,36348613616830967290882857672152023,36673023200336669877675822262916056,3049095516132774056459739129932759820211161,3005542694289365978359956351844898689717211,36997581374121425610610668426499036,36997581370494795833821169830859742,36997581374122901314107782398743520,24309178997251255822705718412284461816783934435,22068687892318255800852101250421732,13536521233394418216491072895223402778407764811940005614566,4753995645838190642141626110951,305743048296170241419773709269246284776,265862476172035466043487901105787507691,303082807254484881893733984622384092140,4536115777825355249546074100717,54455112777958980424686,27422946905149826026989546490663919,309730732342969082876263718339552941040,1426203646406363384273394832369,21905774902143333542426947486847986,21905774882800077508576728058008563,23853123972658047252902510973785076,203386325559850936588295129537867518965,36672854840491326993900825301062646,26773830558788354846927137632523255,3288105366537777359709937374200,3169277632975053047279622984697,71783180026113715598324720848911569914,3644650234838854561045811729403,4437086614293694133112160031740,3644646608061449760358647895037,24016086405474351366305971874010110,367551906622095302360655764483307836415]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25236209021042368562992870796486202790565217963067055918933113482094054754286416854768173575613319355350633122608021470540805184684145610675029278988044898367867697970107220312859581700556773556815668847711872230311956116761947347139539845682830415939842781169166898755430964851540012317801100044669752839519387194546967175553439067004048194955255313345908976931042705020615804164421653548366824535131778605745585539624127143155884363872035386026582520825365622408638205984873302578293186564907216632065041336506015213885890223620887475636536443041885865897537195393359285083775172351473002648538189482509487192804555776049354792691845531720777232244715475228529735528949781778377630060394922836213540574682193000176535280335440322504320940122165736191607386933830883975092243586315719486023395793097913735259876389653763832248041127503642031281674183268828938349141416297893751849897890931733610372719100562917652831060236405801438863522393017032329421788119284261717706794181702208294049084225720150912830496714771338579195302066439546620984096700077516163227026990450810012915339580343474970146312095784237756315491606600411996723069209146216088370493756940668451778771674114635735325991331003412690121217161711345078960541975640671611356734355666114488412939525020833742289064869781475138306791444280174665846566056287526863400119719622748790550863690288526026663892398079208042704478073374641714040636641018112539279031916845231449051071779606884688507957751091768657964172043882187848909065753771019669854278056326193207592046166037888748060549292409988448650963497611586793617202855201835348439970370717641107719127716779699947176039672705967742554907119646865611935221520047869041505991942384165531031347567332669774067210796912857666798695983383466745181687586894052158599712648505637584704311599094076522586973761889559228617364287900498649281175345018710466386832073999403978238577138948958915799668475467961519690072254705824040406348714353423643298585662077308894109628466600819924720157921781824164602827227007725563990704028683997184170531321705036954641473427014003414683406388790299914023251798568749104127793141474588475169481261186656855999919346403507873968412141458082748958430535051514241980772870293862355485174538630099796824142470955229487164973056444985981724210143559692153503630560389274157064510640747676142254185528309497258994583442924672838228474792639565822454162653495407176623888729891924558504727315801098096076038940840055302720134908283804166559295662454153801404745800857160980086883266886202032158720213432664075995065428403613680632231673440301796111610760651952818340453361063825073311451638634772541380012862516046805146184985620045953095522536440930552054092354558912430617306706930982022564963687051053649647772064437332482616650603578163877715226514254939997833038895376973221921853416196158951778277914079121939794958052934889041736895879045070848260402948476420609095718259570506086956851425058576769162903931888813135902881762288250418939594559149580982275953154291061158371358552434717821196889906167842887745894995390214439693468618182170573346837320611732979430453692713839308510328739052086947000320695551148896044836617430652977750604008059094173469094658929982694226374789580292457739783168408582523735469577920493070525853545199547818787142883269620568074664974528596968728693964776021313402940319743342721176907017631367055675689417078091451645144648884839546616730146184883456224865478517499206925628467494869691650725050886742241581988307912144897675199789604980189974417548493195839771268015802271407101557960833796060378114432609249666236651251098676238351228479233074254753662213849895737905243604046456224867284117071965971034167709921273115683576882889043720722768276363289755334922700915879614969841852164406884169055788752490525113288900836172780697260563992784370136486255475383883883454438446748458962007247695313328065296352358354845587207515924255029045899997356108644922601420536067747791465825750663422217131845096530334055995517057511698997593774)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3169281252668745956693143196672,3644632100508784434046025896961,186112527843532957715494280982608614403,186112527843532957715494280982071350276,186112527843532952992695430557966013445,186112527843532957715440237787079775238,3486190283032686928783437370375,5268813058533514346204580942857,5199430377267353556949168985098,5387754442782237254898101228555,5546266388730122256313482351629,5110327712200468000577589482510,5427395123654208079483262866447,5348137943378281918468561474576,5476883707463961467058070393873,5397684562711358952885683885074,22068687852418981315028874801878037,4991680133381109799695511458838,25962752021863695313028312264905751,24502874146737336648951355551454233,24015403025097441167866622859056155,13247584645229733836846057142770467518093038620,1524633828094222000489941603380030085534749,1524633828094222000490384325211408151647262,265863855375866753692341680591165985823,20608176083081965570449878471054368,20608176141121031749943739532055585,20608176143539178537082575817741346,20608176112099727232273299628495907,20608176114517874019412135914181668,92815613549351460159653088423135823519259230671909,180786690887050145741343654714395563046,35374988619123491063346348387079207,22068687872975737888951016173573160,41657524977319446616675792362226858838780171883561,760349891013496713360023352633017666443799748428108842,760341120799236457325202049467025807126419798990197803,1611651070329456825902275018425158424859692,7258737057852831522156039296966060811118702202773974389806,14274088619335996136739946431877354068587582511,1652315302430981793917121879517798382528120207743849520,163706025333054456176746963439358066351512062792754,134471354156624449348985499728125682831998405088307,163707363317855402327695093332853109212567240610868,41657524977319448158416254658033963592196535981109,134471621232004077869383223513994243210203210650678,110356576607101796620902541725073395621210079106103,32886730854124797821054468377034102546341315056696,112692759038186976157081186305158818958779754252025966721766457,447606166683197760683615782468577704922341420401486074406953391163,7405832655301804404521746210157450099587636540951109178428,528338069369770433664980029,330041766593454182076879934,26773830569670458164952863059579968,8762595218031459423623622881809473,44867176101329992963947234995573826,42512683230651694453989080045818947,15745110173908939150254142969809128699843417158,6228813244119153518729555886327604694131897564620474225735,1742442454764274234044086929946928127185992,6669938462343471475432667843990904493600036108279608349769,26611640600556564756721445286188107,180784175838518508550489500568850273357,43242939167307185580800907216589903,28558900509164714061631926932870224,1393964742453347254779016643891742931063891,2373971973440353332822661843203198518170724,24989711405600417246976269611570279,26773880087272767395863820668867688,388070205934956382462776427,196746351809812287059853964296548029550,307104498373771494882153583,2901971893439123215611988925883110001841265,25962752021863399894898354881598578,2765985240126282349265616979947581249819765,307098004867506436405859446,289786876145961771415217476801295684727,307098595055344753263907960,947461096654867912561254950968505957323904,307092691088311704374088833,291121134763639718960558638954847081606,212690516020814654078954333288272794759,2613538739745662274538548713157635013481608,2613538739745701888621134155118281042039945,307098004867629581708170378,307100366086913007689274507,307099775971259828217975949,307104498373784689021686926,307100366302975838640280719,307099775863050291858773136,307104498373648349579842705,307104498445846681106125970,307100366303098983942591635,307104498661913910103643284,307100366086899813549741205,307098004759420045348967574,307098004759534394558256279,307099480607159876518810778,37159692092101738279995128829875355,307101841790401311341417628,307092691016236518150116509,307092691304484486487872670,307102137334557287205180577,307102137442643678262072482,307096824095715345620669603,307100956238586188086514852,17841979199965359313391569678112362259917837479,2613538739745701888620248441083411248321704,2177975977045039327527820152605235309057196,2613538739745701888620100975307372582278320,319035328422428814844518722590063596721,2482868981214209553226515908608379830277299,337644520363417635294140503757097931956,303084592264994792521082999766599996597,2177975977045039327527820152583231652762806,168831104307700759727837183830066074807,12132988410529487845262913324741374078703899832,372204448045827342873087135775726113979,2177975974530000695780919387485077254935740,2765985240126282343220987881874435376288957,307072276311779123620624001679806043328,1631362484073490260282625060924153344099692973367104705,2482868981214209567732592672272606663414979,36673023200336669751432079271695556,337644520363411592435929861687341356229,36997413005813306931700094663300294,180786691213895330036846605238414873800,13202983128245516506623520665225158532456879306,4437010450491282843585693619403,24015403004543193477223899436586189,33752148201164298551842643976754383,116933333969616434252208668891460359412122296521936,23728934877907250036687133182407866278515840210,7847263242607742227210763747446380634049648053007063192793,1481004569150229626816968326747570483336410,29856974723798420806612965607773404,244588336937369965121498335066463704285,25962752021863252519119547878773983,2613538739745424586424671273336281550427360,5239113378660911505415688721633,32454083870705731396463146419360995,25962722369331634455210688206869741,63214986371048822653423976866285168184505657791726,204720989895025047923078375341044831472,59460950016292130455031096337237048211141885675867758863160565,17841979199965359313391569678220470654631023863,265863855375867962913309200400767259900,40891873363220765341770689898255613,4991683760158784831759117423871,337644520363417637064811762051101103361,12177148849113675749581782675576498405100328196,34753566459996380427636555832741417969961038425321494710162700,36348613582981044431769426878960909,186112527843560768617714114994366584078,138253991913213185178547718289151759632,6228819238102832830536411898198665575206750208203872376081,366309541181893057318065428,156867321842132405853503949265734341910,3644646608061215570974169535768,168829806045311986642802978378218902809,20609265639590651898085404767032602,20609265654098647177176492921984283,20609265654097761733460954863506716,20609265654098647285262883978876189,1370957967671386052284644952889184934534479230693414174,20609265660144014235084579724989727,20609265645636166547960479755932960,1383064405920707831359791469045854163572001,168829806045304732054867622475435775266,20609434005480475819603176643237155,168832483491746767561028375376466154788,168832483372904524527501631934532293925,168832483432325647298643600667748734246,1370957967671386056936131691269840238911890657045255463,168831023108737704692656118664849134888,20609265654098499603223903245571369,168831104238376118413894083522633012522,2613538739745424582797893724418202455643440,110282352079558660798148320070601124607288627444309111663400250,24799811725169377294695226295236973199939212604,168831104386928924013997778607467271486,39025871835158922066182000131118400,168831104238376111624879770450149119309,11330134395358233668135687836175068881133901136,269415041646639487052476478322663701749358368716330322,16458891953818143569227199245614054489710499161,11329932899673703423316431524255264198911104353,40891873363220765215667701577127266,25022819157882094581301360818718439939806467430,138898966006805054834368676286135243112269265696613263428093892721186132608462561483735928243060381045,168830211743020449517901954486183040389,446097317110909466358945159,136925088326930760595301629074065331593,1640342681017776440533565915322139293612953625637623179,2765983910817117282836708986372251904775570,2618981927982515589787164376848038971708821,1383053771122908542917751762244712368838039,304680891188065929563772313,903433028235744549258564858826432927872223000880614962628423751066,1383073045334693716905390851447390205515164,200602429819953483517206547210033536046878400320926,13756446315397729483386849622775692888435250346410595259808,5546274849882225553863759467937,20608176126605804284194292234753442,2373971310124390039708249346681830655825316,1383053106914905528616403717160152161752485,168831104119526621087579889357268850087,40891873368057206688117553503114665,51026217428439573146002503855925077927526420495823320274834858,3424311485036062981489887864416223600185320218293290513146367787275691,8220875637869594420829404353978720524278179468349205930467601851694085819589226888416424094929093279106897330,171949692192564585669159339353959900390484687434548917705136800442921491176727185886277099831829741210881251958253788316557519260586999027144,2582562669242649691679171509072583932782426028775854267645754126792001094244466532739005459465675954987618720925813413375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 660725072676519837300375113925296403702848931292272528007245815024568658543750776176991671482395127241076940671441857908291336154153300568064521261651509547900912674970993824765656653181331377065482931729007903037573702180948218014208823397311698783436739304931045950754400284020266548233415588335877470356764788379850294052167986272266373192781261927885185082909545783792902505756863408085556621750493709517641964496294648057761237467993984744720339398664794168435633948738396142544524438902122695663603103759162571290001873749010942199692647413086120396739009873830123480552167641145763044928361384810900482240390792261088754733344233986106778436221323448798113462450740238015908323141387370765349670723966086895331275499692021825236710349934939610540720018474351369099829248107219115347883244437303305437932464366669240959187558945587164074194679986362825464803842516306002764264148134843230840231224227158614458943855294565916358734116541210382525904844628364077351305672848015831536404375930594557468089478084211891602486395392314614115360714876799580815836985261115791890515041758943734590375249265296730077649906302510886237761710287446932797933782741296324570308777404183680765598189367309306456859255572225252392133240336385287748147908939685130863760147476930090833633922858254999929475834154435027757300944838574136889681691380514159954561507277581141755279877032040971271821001500481640043039197760995014892392855934390860609353753516764162784295529815606762087456812090768408795759496801490021939549251393492532620633527255104312688328794627814757879745516300849469197785761546874883092236577953198878953534548305361988473324705852931839722563429759723650590044250101144007374293182098738840356540126581267520845088617586622096124011739529597848467690623059283398447250142764819440808318240688553388140558505218574723112340239371640191046647256625448804522676296557518494809529294874328235932241949883046594913299891698690350787082824966982958953751385470132949134406644752863572790925561142628678012111601778745494612811635799357053633685081934295227317555488889709706351838940485393641694144465752192440661797266630818670518095384934645937766143450613245911620264980935246219770491543756104908461397480191617614770693004374010927963465472001320929459304531772095222032411394750036916798889785604459236139488964943772486527136520645541708166917530576620909315847614523769358389522488257627462639861363207445543601186305637777902613019894777476747819756675129672484183383474052597973209634623524287618632705894794755955181209898053073343746461626717018537843875040551564541395995699795044854013661940028708504266250947587106257253645703008219173337066084316537896992990670616225916423733713820588097773991235011310173920201715741284890882508318296689665313225777414543399553712259510342987736234837236286390330515858126858457032576347852817914315101141156113309018427473775415194193861526928031099747207337736878368332550842978147601058281525684688462858081929229738478646145617900591534186835216548035652767507678656561602016473739074063308470573229196895630750028282215260689992278129915922314611679012101102945133213030992297548680599723658720725716409758481622668503981278553040705134080624609795492277363699162157649904035542440666681096855744499378127330463547264891152905286130330783002094934276994520718400010488269253404542044112278914599942716107671681596727151822261644794784292314932215528831970047497096589191248943808290121475538624341728513172430326160275834794258678166801279617161067401262374707051319983387860908963556320105742253030281619885064521682044400901369408423001743285755732700954945319226537952470852138840460108068229764192542354351410186528443214747017429381130404636983657899453342242902541960177110622295764763767840622878472341210085218834493398049273043499510626788068530)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [16227710442316818661999646230484489,4904524561950799055276848187408124258504580369226932524560,1643333277851200350167818181110087466559919368892454418,129132435034,69453588600576937228951773614180231328860843273852573143567921578071893455294024539253342340758214256,11770930726238544945472922335649703938685632051824454702710,1524633828094221989609609172778783705667192,107069505615490646057029528997785546517995098511407721356564092,12132547385307178685761299984929150615064680066,334985658515652789990601837771732260483,20608710943309769645166087969216358,11330134395357746939822801767500105142531004270,2562385147830997682066533950286525292348085782759675630277640882274359279564635067682504362146891331630909544818601465855]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7061755721623339079029018395633123061091554411414940960373852595844880905729850772216184521282189698708803057746874284909203037137440736011619914861420953726340266272587423073549021226843774320866784241500036145119716997129655098471390481973397349714447604747241307306943904306721501659744985959456649638597301816672332874263202303919883982233931482168377542398039836411177936155678867909537061767358940331795700614483679388925681297198567703784248200631895914942455897517034866013796709987491798144543981612029491850474310309463175203882244671537892048370630197433853050155313800526924648727783678025405340513640510734724733492747222020996333957324053364570362048955178299520252069638994734324018089621167625298673902865215123215260565298788929698874168433628291504120114830868224155483950427239421224915588571424730488532241951124250304667176641940185353353083882002387957247495641340209948943271356945998236046382413093937424116662705335839501876945405546336359828303916790598928869626710513212336173962494942347818401073376766515078175470844636637288668475076725418298541422529384938766332442695055647707871565450338524337775837620310154112903873674143952777657472516761789536436559625521876992703990933684785640860484239556573476766843637593750733186824570374029709856605125179072122109425142559457182202699072936647828556524260762602580765398341632550054389208030212521014734849860065064311006652089825971879441836257647740811345176303621597011444142548073118931725806446562465416087471600231139138526784386658529097771504406430664836864564198935470279308787862241825155905178735706292104595801902051283383191035646618412957754984768651177087960186050607822655644324057817769150809852924313237696336402386526537440703679371991981790109903894106721050904511841816440132396220122785344367870269879401972743908696042120099148678488790835167047053418003884139142854753556148625278329318826325687735039943819739952230416408624523128464210708789256745539967242290443357121054884448993318498833267295827555955549289351455097389982822206283794186803834275570410039529329328225429964333434979498855884381951093337118825915259408347352703405253405061516747498638041871596706675774042863832050607030487214395482370966895799213008565033259957679688461318957185387967173052813831397141703803634555611711678922289998099523833284197443938054158377588824496901935706047034846881284997461629407713231076615531126671296446046087030801269413561506831997501159037393719458839492168314707975902456971480827882014935207835938260928672900957105765609741422000856404883722032017285315744114494750622839217004247053051302857935458406212054119063804137760865024044326771071405584294823091710972883034871880487542288792043381740672041699756147945702490423722053595396375741763835682242849150552035701516036203119723362801149209420833395643253540259960)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [12383330310781893066297770686449015859912860092934087710723,40891873363218994328232229829515301,204621648590929804098047652015202275942378010744903,1383058424394796122671637311369066266925129,2297891170954439507351533885516,2765985240126282349266649871514919418337357,3027307474466250518573297273148168377276496,2765985240126282349267387741277867800402001,3451254975653107939204670666292831357406415496552819263724533907200099,44715231907040337172580,1436808116996716155927594369992978168182640068677474407,20609027921241969256234967634843877,38944762012251705233330202360158452,17201266103293869729780190409169179,102283123165,904041075565377921906117698301859367216473538402982368,36347989615260735199092076455139810,40891873363218994148061854039775716,225985959905795665316196373801070107109,8478221264718499905441101186417661482825241713744136995617977686404369915650145044760766768585190,40891804034950016671893775145671143,28052054048519168650697910955673011551181533745036931553310925332530371071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 354624197417270412098115180426859929739784998358477417140072450844743214022720557795356372812475252143250612080972572144066682416324451739505927105793628266096836018865925423427638921009570190948588549042173660787969010971688525508470158406399257437672008122503102801077708640907110262611844792021614680213223177899787938678269816890060208677989763517808929560962604341898713094161857281866741029212052633149124688227166494563432472844524280249261709769369538070013212206118962466926660113737262500906514767674678624319038545869305634419446704865575823422853441345267073709632310420035160459145727542570189582182407923893694594614432075473172907756484777335923202427504381535623757168270385347951662986855433361776524169207758752240043493256174953137975307639558184681139192608187589679746039408476968227594987981277634652924942828615197055729950292863474081114516472031333305756126979207723676184187228403988178770547856404308341812156107874514422100820400036513838914608783040414603531955515601902366186677841324378535742600333888578459645389435831051172202694675813756751900798310566576257499340397737759769807235048260924057024532081949553801533621926014788302497815997503701959696124819476951294208476977617567285464746883313953536572764252360276219013975054959788139118826266536709188716809686054780992702872993639849452700497267070300853715458198173936511985699239956278685004444269681804738685860461325553170580993177310107911370160286297662739057053576804135088280345012436646424703543738068377066537088662734249973157440697131886646915166906363549499049395807205553627524638781838141595075930558367554546000791939075345751354197084868401956514030619855577163359324732738919907597432239882475176761323412050940012893901640044319668451133713594197193092270775124474959995068135266789280349500591431210989066173930104482035832358890086205157746653574506580588976971639850513541860254194990118944384012681296901457687461682758574358618059763579734380599934073893924165496550878115716282706567541161662077006332989959082131146306195064357487186684395365347177472625092377497721274491125256774107744027311709233630703146360039226923385732643509743016480273850907102304028983525094398983322439250602289626830242074619329294316301396382165965432003998269062908029872286818972919614642032798127980763056929036154475708178513953236251651433292078859503426256970524847398634036915011774814860453849338446248283434390903927596400081166125798966672127190524371618877243291682927554830666639563999312416664971257782863465234620745090134572450873035146192702795905579947486320591672624506428645316437492136636231656532560299432921299783078010484662581325693158384691285508521259528157763158279493767890773846549559229558670989002642220432873788894616964338006658769692556508197956479614884494984702720936728569317344044963826809256716812911189460643289873161161619050238049680411560998820512128)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69453588600573953168116509130219232102905593172342038741512710051008530593191971531402508118991674075,45600675622578395650783,1383057094192898005207434021762363069700833,36997254528935653899748888864332514,134831242885678234715287371766528706132179909974760,36348544258338844324355649970379501,2613537410111780598554251632504372954798830,8478221264718500142592347305934954982681576024370207305942813643864755044554060183734664363612911,1034939119228332507988415672170124692727690638884782348097897666797406018526824585296607288048,37484250250169572950358640015121137,289791500822561956476607513468725762802,196739779833653141571081780636580092746,94017302636256075515629860738104116546876969105870071853095757,8478221264718500142583299944616474301756026952118798061100155457451223467170277302777411316849649,107677697782156332955455546982673157297491663838976164132887542,3479275619725654016804185228305548730739825655,20609394405902195605414496171596792,555406625929409567760572181243700776639481,168828669438000666394516100346337860603,20609394405906328288580967365745661,372204448214187186445011422085890055167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 28450561994941623207294402542489690507801177955366519387234597491462346673631596459260496387744392935104906423723299068230142851766229596389491192636798911769296333805073074278093673460740261826764869903277594169924762686164367362807847291455903858569533559595650163217541971687728829178012710977752834869158825331007998882383855512712475244436127536560803033976666480040112289043867206830477032797016963010954705107435416253599705088676842367276429981027647117978173036152639712352258731811552829470746646004022591278916809745347189592846607650808256840001474558993044410545418154018574075884208856898792697320470206921537877996319520558674803449664215480359088553202313755661330353766482503854827657306991835073494064077327901189915064271482326840785067343121618012620575876845255463920126553792810208798780776275748839183052861908028591100898805233038665656306211342307440630081260292481507457186150902244182068835821316626880569875880025503056036945900661343647910652386987106371157632936300874215775495869472426076587766436573810111643793575834520103604269753208486597557765262473649912910402487689880007805749095300619755048598477563698987912684975094407651130948009597068688737945065946964162380061772312582030867123304826630154565751978781849818816289935915838115440116759984294591064098806029028531914672303810839806907746546872485320155176050094909203300523196074654081175567484418823557792968221020963664763518688200491845252194600482332937311784695606635364717303859569962654269212093676864927241274771004655540910855976602006097904393827208889144004774576066945058064800581169511816312964205202597244523037124503203849535420346317966648706303437986764142659986821675606066878283941974295439918100747216291754540309713932012298072869316491618834915260326273786409216373633623587902005039805042117769861634551792191763047947819545587602499812554083655046364182531719097502733611698832273785048108463439383180203871672917999051847615707731076908150216159292453355860671403003656784326094006558198916601836513346601755050121877399283010526327485373100809907345778126368973730860762301326930910887866727811379263182117512092857603270166952848205862154309911415279437330346938438928620919405259524716175938371258925409378936731849102872986204583414590986786777826496376513550640086989159378356078441005642659060095128688313693407549317739489342973848738006912366756883811477275561979615274926875256038114431633294027909999883973450348767380706316852199719482104842558141463259869891561198202919653301171514024129513975342667342630033480172803077877777280469300206555656225606950414875010984098956281462547900893977156133259775813222011952188043058726881112801903433215277289745593949867306979729015996974930731731664270743016152368233086468759952418687831978921862897533394533012507493551196021640674711113773159773910710384435474666809973932151746293858338416900745349024477341715420406699693224415029421357885057861563536908077)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [350926332983410195683655685715863608321,1742442458415276322546730273846432054680595,2248360270018290800717692247067,20608195960251656454001572108049437,24621405751618486074931022498574361195305704484,1524633828094221989609609226821979234016369,310731423910997518626856200,15421794641440101518309501100724969082685184615718529779248488759672294850450923035968,20771703161648830886774516902993218,180786690877116401986188172019386981700,1524633828094221989609609172778783705963846,28558593473437275072209806731255111,167498305478698542584103664857034169673,15577920661409089415911617509563724,1023778252741565632822899702773044171239086309555412304,25111423198109535113332885581654124277511383157483258131881309,168831104119519360743647888509736721759,20609423996770627479161275710741857,2495884190785654172147868278117,1376740456090525047730421144934,28051959691997847932707913333988984038833169895290309834230566751283060073,3268295909090913988742438034794,5476950207681667727348360912235,1034939119228332536937542395744013059409372073287378821526222368437726472448048620554705542509,2416733410593332912086616513903,2248356640289046589891889732976,552514816676287322310942065,446099678294150901181554034,3169277632975053034082530237811,3169281252668854067275066940789,1486468365370321746775119793369729260952950,2009142084206316353665429595411869469875575,1034939119228332536936437981520565710663577508803564216442890070291543418568192311844103363961,1922010519275993548615007686744275989667195,4516306319640423952865722375548,3248491284247627533779473309053,3486193907448854429451112422783,29856974723800044444341828588969344,7716673140997170734060544051060190198744292737,4753999269073694484289868012931,4991675296792387605841491697028,16458891953818143886143477998843851591206935941,112692759038186976157081186305158918002445377819750362874649992,1511637000827867805944552085748170881337019054312856969,760349891013496713359049757315645183597843117794270603,4549891071638355204385110300131858758770990476,11230887671163994540315811454068202985920099186491110333838,110356576607101797107680383093341082296983585299855,921570136452094758942963858821243611148484526480416497455750094224,581530805432814117352054161,2060145019191591904061881326994,1034939119228332536937542395744014264686488998734474172712404130785192428494987478312929041811,2060145019929749903983484870036,16458891953820091007365321505732923084446473622,2009142084206554078047524597867788462300567,4415972265571236923769334239126186433024466328,4549891071638355204385111628441567045143862681,194748884720298308927348689736665649560902680288666,26936109643867417779956117622103452,8762912169371864912962428359253406,92810974248347523759699649386025763366454081723808,8032388858218151860399957738626467,36541956938209240966662420811063165305217582472612,1069699889406013868998261841319,180781498580257865092398186884493483432,38944762046103104174287089580907945,11329992833241945787864406443752662893932256682,4753995642296361760984998616491,15701532284777997408693951039669331935401221549,128626952476903349506499982482073733491803029904814,168831023039413062492674823270498180528,3496247336926187136262909500850,224648781046993419442196457792586489267,2983764622400728169544338669931029294620084,289788985546274739647263435732494720438,28051797922444214837916164869145319969879858926655715661174132634028481976,6228786308278691303830858555485959812455237087472497597882,25962752094399687247816819125558715,92816594765811295166535952711033166170015563455932,372204042496676520563914927684375879101,24015393153007870083274670648597951,22068687872975442687037827812203970,1383075706873869063407804656958639217974727,168831104367136389608814541307518524873,2482868979834847243853173791241119096774090,26611551471291883068604057329114571,3288099321908715335158465961421,180786691213871151520742576019911253454,43162116570670403235581058788662737,2727403084962364701915673881366354912489885886415628907795750871248656306146483675,28558870798603771284565109798116828,1508709613137665802145415503259554294069479680612376030,4991675294135714135077561867743,38734209426876690739063992791138856745017173712352,903462355100236601343061936721494538136095802498515486730455883237,121319087369427323371008308165183199401885728611815,180786690857339587454879779502661606889,265864829109788672645582608886605028843,41216391921714895130745019278204396,38944732330706457938608985564257776,30830530399282434243902862874025458,495787893498652666821268871981992328644898981651877479462565962623554940214775,4753999269073784576075235335672,4437049137593286079607744142842,12132988396572837278432913259115814247551507963,22068687851214777970012095779479037,30830530399281401352298141310164479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5458341596041164499781278658337260200900760688125833746308643531497997602804969499487033663727922118847637251117579996025848615080170702806791802957228242409130120418747050344444850776508476882212524349069995100933505991669589091975426854774653646474911556797144316493114021441645035766949512442531585798103895931890189787117396001949876111090784459108603857532772756066878452598998918678929447827901337467729152002837842952887664432477099247835913756576708990492366204400101822536575629588355720146520206825368707327890697837237134713809083207749987183952390346936124159800000849113595759045002694746088929415644171615902667879934912054395228482108426793862050737748090570060947890455374794478043171108849531650095393442655583841483959759174649137662012780262424246483793758047181095216702442468436179586661224795835256678787719232686016205454483457152402733961903836888006301994288273170512512448507707675701831139654709612980131310811655193169231778924381487544928467150646648533203816806377217172726135109267414069116847456360795547941716084426006292617700060892461354232288447884721291485625547601370685900710746879291208169233634649599246318380185100805760550617912299559436928006637671189508560950865900613094346560048870508762016097800751745340892409819259173558456355447236923141885958151258642136029974628070521558899814408638196134733221476723590553554882142162093006484124474193730908859850487120982909315170539232933470510655931225541886427604848809220278269984204117243670905908899948757304198133954215601815305143557485830234248631782334823616235085697410352135615881044031320206140105268886664263823680337853000373399977360977880921103542234887817578608158931323158392880841731710503822713255729440694326760053267935140272132074975644581200016503644315508578592173436466332505139249160607006776680687893358978135301393120277197752837881632229231640572229709293401508982976297928590278212015183548406942228560005784964382378018864228890760885353009386414964099321765778702793955899789578004826835485436109738019008796189228086619353791433085027308334711355072537764664433509014182712303758164424415683032921210041939956958886043595998397142711382816237605474803177473135627016168756692675587444711671040051666453780179276085834261199985459890082390631272300811702042982229457405617071032972231589880627581855068418017437870642797642977614372188134873177594035223379925803554143644209880248720139450385220229689294710284004592336925298301726766521247420401205203867157971075608681930724766808465197767809952068931448559001458596561389495180871097814759012759600475303672527400396422361074279108668044952522549853391603844412327069118811621832001797913069109308658599208557395770452019469779296171275182580712333359170213455384251497677640534332441485007031303273918164217700449214003574176516519253681954397359839340402525704714696569245017850157762449643069257561062973832044318968517645938302783849162820537188523729195826021513814900162424299205088134621043518875735489957310667617738348358971210409914163578598899118048787128675862372299194091056532515327385406455647047834370310812601013290321281644431193028654769623031565682294798261299653942828178541108188073883569763484573735375478334206715907718546932687821135026742097681597941191938698603336634952925294098428860335127099581242314590427894333956292138849325548579237638187589715048898850159257884227155000493226809424807303276415281621919815872472011520885778)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3763492480381030438511077400064,25962752060549764190503218990456322,40891804034950016725963358684749319,4549891071639085450359005602841166739734109704,94017302636254249307643664690470201294815519887578705156513289,26936753373896624423361109497650699,40891804034950016707948960175267347,412537369867630944446187895933322910433873514185861956538360382855331113279000,289786876145964189709578563828674338329,289791500535351403258168309819045748252,29858074032689555026017121912397341,29856826167367962137818615896120862,28558900509164714043599923620650527,40891804031323239267119471429131811,173930024993113671326719123782242882980912279461419,941986671073048572063879070445656477572660,1328608593064991692509823165238138918018619,30830530399281401442425111318011452,252563705030939839641123597313348869696,29856974723799896870402433857527361,923179082040848667708503894229706420090056096976757762829675142724,3268310416200443119517873315399,28558593468601128945779536491978312,5516518345920857878089835912780,19447632882838534075670616261987366379078688333,1383075706711253235668760873902485536382545,168822178918348088364852939138190679635,348267877170094058631378020885573541461,20608176126606247060095259744935510,20608176068576627000864955311595095,20608176126606247060095260282723928,168825992140099338964572189810940452441,20608176126605066342367155697491546,20608176137489088283901736799477340,168822178918310611664444885633237556829,20608176079457697319223757910580830,14273859919679580668589723920556265703164124767,20608176126607575315749356815261280,168822178829154749138913592540132056673,904025729798185958062708030123768974765115960650374754,11329464643885861060105426778591578393927753315,168822178324069168038586445271788691046,168822178353779728981435571869367574119,20608176126605804284194292234755689,838176311981888970907776382196517500353720112434486891,168822178918348087922131081369161080428,116931460707018428451869002229988062451187973365357,168822178829178930164063079147588329070,168822178353778520055615952842146422383,904025729798185958063194807965137242451791734156566128,168822178829158375916372436424165858929,14273859949587372981579964988356820737792188018,168822178819306840592978487195377868404,168822178829154749138913592536641838709,25962752094399687247810222055792249,29856945013239396743133605307784826,4991675297235325671585865571965,307095643360067401065307776,168822178829178928393229700064435019393,3644632099622890358545768160898,337644520323760029755662765191688756867,2515536087546064879812092440171549861224068,20608582197542584246071572969037447,307100366303098983944167048,506618442399923464735015644513714764201400087763635661734215286526249351388812,6228807263289345776633975582950323549933944080154906009230,25962752060549764136460023461879439,168822178829178930164207203133099384465,29856826167367962119804217386638994,29856974723795764439373782738968212,212690516020800142246590349681066221207,3169263123504034410500541161113,310731423910927149884645018,168832483372903315601682017305357590172,25962603507745050016921226989837981,3424120581195049630320086401939529819936626903860734409295422172536479,40891843652659822492663888360480417,1595382863628683746732840535666752228087485845148376738,289791906470754029510015992413751484067,2482868981214209553226515908744719272124068,980516218044207988565208047313,26936278030309866492907713909137120,1034939616673148789562723847724506285506037573745171847692106228880520321927334384336545881925,2341300878207387803441047933241014785318726,310731423478581585657077593,20609037850156662087422207643230042,307102136325647616044310363,307103908510236331661467484,4991683760158766782167377420125,307099775862982121600982878,126335341702677308104054647481704674405235673691990032726794148778980226870950266759389023,15421794641440101086920733335169027637357870323729252041844970726159450887357426933600,126335341702677311637748777041084681477487488867622585015001229283635671211937538066456417,1069691426925276478632840240994,2177975977126149143183106119928233918472035,1481077686832242582297137764856648096292708,180795615781165130086607510028566929253,2177975977045296819056729201299365636349798,180795615781165130528824955840820846439,265866208135380777286110816674767183720,180795615781165135399341860848539017065,180795615781165130381827477201077706603,2177975979479423655979078262290652374507372,3763492480380742175149576855405,180795615781165133038158619416132886382,180795615781165130086607554010105552751,180795615781165135399702148816849510256,180795615781165130528878979239771381617,265866208145285504607391823870806204274,265866208145285501951060677256630771571,265866208145285504607427861463918190452,180795615781165130528878979240308383605,1481077684479304749297151660751038913453942,1481077684479304749297151660751033544744823,2177975978505689734060567851308713360498552,2177975977045296821475761882531316109942649,2177975977126485881012253902192330083409786,1481077684479304789191703708033801678757755,180795615781165133038194654805926059900,2177975977126485902772918997538023001300861,1481077684479304789194360003107633001406334,1481077684479304748083651012548743569514367,4753995645838190659735422771072,1481077684479304789191408884387797913083778,19224625406929070972027598499573694479083249540,180795615781165130528878963847145594757,6228579746574764620938231585319486142548700747031252148102,3486190283032686928780483108743,1481077684479304769848890612170148095991688,116931460707019759465103073186242461055262417756041,35537247895951966520913191889477515,92815613549338165283239806911879294948379153342348,1524633828094222000489941603353641806372749,11329464629925234794331211850185091446995001231,3479275619725248328994404160306048305324990352,4460688102808745235149595802857950492928090001,3479275611749555806009808925782865945187950482,10544766676114587078988863859841422913843910680896625713043,110285932019071850749885490322448063737315348997152132089520020,15701532284778240906555173642831264095823863701,60668581351695772720982289159885376467027296483698683603722135,184168653947468969988454040925238543268977158266777,307100366086899813547777947,3644646608061215557779493003165,135287342098103406767782267832999534924718450144149493373150218090041160777638928216858526,669741501215052879916647627000404743659424,3666970739643613052415107700845123199182043863111889180930722026856353,901787925658172615753561432047012768406698027111642876317965655970,418004362619582039682807994919200539140098309342470826775886045091,2177975977126178853743753803146270494695333,2765985240126242700120788442152336494043046,9078979841783096182715779793616340501326180709014508746447639237375189320062642482824921059794855,28558900523671823842948875721416616,517868495747633739316068673828434169394259583096168361,25962752094399687247799226938990509,168822178442911411219633093709824008110,4475894228336155276334567800140446351199366220506645356078262772670383,307103908510306700405645232,28558900489820129916229593095511986,168822178918348087922131081365670862771,2967431069600146355046753874205892707033012,180784175838539060289296848475253907382,36997412994932236667391087615385527,2177975977045296821475761612308741397946297,3486190283032686928780482879419,20771703161649568810587267012698044,20608839766454406722777650705670077,170161792300235685547916077430778273726,20771703161649864030567636884463551,20771703161649864030550040403451840,170161792854836449777687389276884377537,168827615366788454801174612262313205698,146161493867485650216345417017027002715701225463747,1287149617869262490963416604776840096980065598876065732,170161792894450531182357453274984947653,170161792300232058770637412725340184518,170161792854836449482557498496041033671,170161792854836450515701271814878470088,170161792894450531034783500685308534729,20608839757990892805670935092731850,168827615337079103079293005473261756363,168832158973174973033452199710103117772,20609156682730503315163572961484749,170161792617151962382486343483633115086,219335195448358231547054783704747581391,180782877794034987967816578432097329104,28558900509164714061614321861697489,1383022527611693784798070598900594583510994,1382991289699097647246516900580583544233941,28558900523671823842946676698161110,1480962036369759653480730837909009407909847,402582038136814802204467162,607245823773771212188392309888367528268703195403926119391579709405,1382991289699107591870308906391789776248799,307095052920141854283800544,319035328145097603719424473507422937057,15701532284778403056886023629779492359094280162,307103317637965220652392419,15745709113416425623530898255427199928396521449,168829724965197218974504329679434325995,29856974723799454148540271345180652,6228813244119153518723571763990166960690552828405149966317,2177975978505689735269788818837317981052910,168832158973174973033398127923245817839,38944762046106646003205631482798064,20608176079459025755046030674501617,168825992159932977289641647120147554290,5070913132336666471737549823987,310731423910997518628823028,4952056379684330959547406393333,20608176126610970003109259564556278,20608176126610970003109259027685367,307100366303112178083700728,307100366302975838641856505,307099774854175805069991930,4714346501600092891179363770363,337644682632591943587376195696091602940,307095052775991481835855869,307104203189646202951802878,307104203478010720059006975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 481226867817748590464322233274863870311164949665351573561068455852344893834560396656389593116973423116092416676203525804559307795219831906089501709370868496372825920241854107424482057302835342597321069129607879909803607721045766701775430128153675935821088639063695826092662979013737709648469252328450559419841088884893124844778367958600337854234933197392957647261018105177288949055486156113905230919140859343830836504029020262947478846597472459974895470939104836833340988866364479944312674001742028950130895412540075199765196143745795319932430205699106058233892062179630733287493783220106894684917989330845166657900392017045369516066179534595654156782455446313952061596599220869826782134823009966260679777666647253380271293522668029208329591379483559712661687799966552221827719844347591107676728604474726466777790937973177890249187113849339056056367312676160129333772107920101476103912134438163963384753487592804301288426318802230853409386387875233108998698297268509722256234914459039316802399374020637474977385854196384018593124882395835625268956190079644747096667941757613701849213209869459533712575604475401538905565817581845060312119404083521853943666544626875510404452455805459337987502480566124192408070661855480586592073338779654812289222535860208277848902205488172324672912475441591024603433553400379357638309002801838221490489720766797740181401197707905165065189299995957424505891072132139032722604365256744702220125140789143467179083798006610196317145056979683054404224104066340807795027735393103398254399464385644041533447049804206120740720407945588085083665746884347110746807951625804072738159112744016392678044946066243551670942659457183182702775971941944421352064077004737949131555421702575276493845048901310483303519165405993121053390707069754114040467036301474699919780250291627065441417791807169359967251641412691100863678751372758278721554122868697054352103684941906177519194740629403853586326047537746342984684887278444748687867536134916783915137299951155750455672014835237194957258485444904488742066945364105077260255328046173239512814947551455863747210520722112399525868591141906648047640602398444526270578364602428273811021775208566776945734233168689944193559191042446578488043478279102150771532008373253184392576418602105501764717449056983331298463159871213446789095751736694947439061891159359459336700246327466043989568798013904597366362752274414636031692329863564707841405149142671093286020538676543797564855443817008871475534410868244738056594358988828439347941721935279532173122258261641891254379841311694075363121173630349499113713245542331862115480196217985584103495860323557771188967331313377807375280644660670949664812284082989156904048126651186630905538034518511447912347839951250895395987285404631389496073136197111049480645586881264505969963383268877261878377976132791472587704314092375711818713013108619952502094648448867328385468579561911874892885490784619214961515058262025386177350025995362464242414285684749740301426319157819280985093780096497885979091880134602671355485114265567297556198471335523082290696331098328788525653516472777220905486162122406167845863322695998426725345591543617868233297867626076267890297449567588462210201039277608175934250635633817865947279448563577359141471716946895092080103294952485737144678449395973992096230574355610259436587646100267598737250186157585050560308046055512491596228107992667316950721710772115908432252683969939305309412295147105781216064295420817872086409566757305916750626651211305982465027841757308497015368774187060419369342798594208076237534296661501923374322210418141334384372717524168785906019284087158123785034911004700944404845609507217292697881382724161210063796336056242772959393494965455591827348704849136388807536268900400861503829220173648611691536449711446600763291810207547949866894235503038605169493236848992046062484316124733873626827955870527391625039842352)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2744205839009490307674677727966426711334912,2744207168643302652971407589272222521237505,20608176152002101293591043488784386,343626045086539456030560903396578107395,356253711046496156823147070469241380868,353595255054926325077339456348680691717,348942957069679119522176131637699485703,2983764625484199120498679054606510600364040,351601413061152224214249216136198594570,348942957069582392468441602015637905419,354259869052722055960056830256759283724,346284501078012560722633987895077216270,2613538739745424575543158088905566338293775,2744207168643302652970965173665825222959120,24978217690749282104798729103309200132855963665,6228813206115516428318190507457458707338423374938097655828,760307502113160066226074689418498050457677654216777749,2765985240126242719469357084355943376756758,92815345907744629510405947224286238669395466297367,22658951087114342696417313383865929538234884120,168822178829195857339651439732462493721,6228439048541149770619054581268643792586766318427955109914,2896652329409956463497373729284106960838684,2744207168643302669894155436573787311448094,168825992140052191743249101990615064607,168822341306396070434471527001673474080,20608195960244571913355597045571617,334986064332230093742854463468311814178,168822341306323533114263102988877602851,11329720546194995574215612685420878713369927716,20608176151999740110312221243645989,170161792300227221443631076374145277990,307104203477876579103514663,1652315302430970900228432941470400241123204817993211944,168822341306323534147226719123111714857,20608176137490859603739949795156010,20608176152002101293577846396035115,20608195960244572021466178969313324,2744207168643302666267377995748696343322669,20608176152002101996229548218818606,92810974313708989005184663060406084701482274365487,92810974313708989005184663061734394409768647237680,1614424943633318060511052996657,127616029919377287749315835185279180850,92810974226566793820768011846666573115059318399027,760307501042462914639459527770323053570053829772288052,3496093803347096078357721817141,1383022527774170997105293861869373964722230,11329720547526008808286568939819482787814318135,319035328382785717596936458008040185912,417983469899142690917182318765521688584947288761849536179060449338,2902096847279968426412012474067656141545531,2765985240126193182518036399291826097791037,1383022527774171003154645686722160061358143,168822178829195857192149551333893775424,92810974313708989735430636955708794009463237484609,173930024905993409540107294689255032271229065502787,1383073042900685713759610497512796564627524,13069882280005119743001106027832771724129721710467921059909,2744205839009609158382258333597701045624902,1034939119228332536936437981499173548620436891056848568850671502201703053734676235803183652935,168822178918339627212551434815595651144,417983469384161331825736396314764811033331297569042650573452714057,168822341306396070434579630990285905994,168822341306362220511468280791691993163,1383022527774170988642813322738552854782028,168829238127938351761133066326330712141,20608176137492630274954264406958159,168822341306362220511522323987220570192,3298179350409077466809254387794,2613538739745662274539876968908487766450259,19447632886161604065132905944246884029779550293,760307502113160066226156353838544343637126606863048791,1383074375049546552006281383595742274658394,941976700889217476400050606509265858928733,1393965402523471301581522167944983444496480,170161792854836450368127321424225312865,1383022527611693784798070598900599146913890,134834855764333954036826785464169226870548611571812,28558900489821163078034898870378598,417983469850057935182691926622460972989450019379888495639469858923,20609394405905148075365978385358956,2744205839009490293165354445438215123771502,20609156682730503170982401571430511,168822179037201213796791550496555704432,92816460966771327545055995103257893028516684374135,26936159154215434277492537510371448,20608988302330026630411814737289340,168828832142977017508632364917365153917,20608988302327370299265200561856638,20608988302330026666449407849275519,168825992318389304531473313592840036480,168822178591464214605334802639930794114,168823639380556304545369207983657197699,168823639380556304545369207978288488580,168823639380576856284320627092839735429,20608354416571371689749830440067206,168828751290652891131713736049083031687,11330134395358395976933745398700750107971166347,20608354416571813907195642693984396,20608354416576684424100650412155024,168826235994529615321899921760701620370,168823639380596199097416490746422501523,20608354416574323276894607799197844,168828832479736607321509974706447982741,1383022528828856267482584420665419450556566,168823639380596201753711564577745150103,168823639380555091044721005688313258136,20608354416571666909717002950844569,168831185417489813480774727335821189274,20608354416574323240859218006024347,13462201168067369856668034848506476322915622875259474550940,20608354416571371689793811978690719,51024525283940471239459107721365461868919674963802157479993504,20608354416576684784388618722648225,20608354416571813961203649018732706,1034939119228332536937542395744014264686488998734474172712404130755485494920145227332190314659,168828751290655310164124745424844628133,168828832172687578156315582953941377190,74126246032822890299627815074828526629242696434766179071008936,11329464623280799003302975170260316043904000169,1382991288400795651644400243265737643532458,134469480109985960991435352986992376489434554867883,12873722867948759015879602922486427826207916425012324704430,186112527843532959044182318031059853490,1383045793158785392066285140920559464882355,127616029919384541304215508561817936052,168822178918348094415889457843326427318,1383022527611782966049514387904567601569977,168826154864909335930858261658084974778,128988849100663501673904672624473657025350789603517,307072276311779122882754238731424047294,51024525283940471239431872503777919366239565637170020323795135,307098003750571934491222208,417992911126040340393649010464724301594361762223149653880972878017,20608661482532877578846217941033154,3486190283032686908975314673861,2482868981214209553226368334653591130611912,307096824131748540686213321,168823639380556299527746704954421027020,168829724915638504922364432193813881041,3005542694289365975941809600739258006446290,5001584849780512965636925628629,4991675295168767875983320195286,1034939119228332536031812284332640771873788570676385031311722078007253092014078921896703926490,307092986236221281773494491,36664408835248551948159162307660655202126579214719224344081459831610908895,11329464643885860891726237737060164219726962913,20608651522178586121360400470974691,6228445048007066159216595914772018118090128000389833597157,33998588155431978111721334023611676822704359545947422796152298306491991656819444818152,168822178710341522095945004882739208427,51025383619145676458550065178484277366401796136118355826843891,20608829785553541257845260398928116,92810974183002010872915291406917188879526226141430,105464627487692934836000157299251268680362300440429781463408889,20608176152002101293591040535339259,1382991289698840155716722011783749943369980,2341311511787885936939712423726665669255421,1287149617869436726833636959803503657491328589296574721,2765983910492311488401770792047566874091783,28559841361732590477657974749569288,13069882297180395736371962336514520817151763975161382019343,1383057094111788195597219964451046793158928,307099480534932944805306641,126335341702677311637748777038473333571830675177827064381761635483611109383784654061019412,319035490691580149414894858296334164245,168830211366652825142773414531143573782,126335341702677311637883593230470344166178364311618117428909031741971720376208033407148359,36997413005813306931700097079222600,168823639380556299970540613720418296139,20609265654096875280908301063561548,8478221264718499905441101186417661482825241713744136995617966385613626417963233677314903247003981,24978217695401985777859347374249598188702146894,168822178829158375916372436422018376015,20609037816302606725262097200193874,11329720547526008808286567316433926914247500115,20609394367218046000085551873401173,168827615198400797522782963014339928406,307098003750571934491091293,168826154864909334602512438811173593439,36541956938209240966414832804239251042351003574625,6228439048539856234840736164900355426563493060235902427491,229801874760579128464057144975998966177741142998875442350210122196542950875493,291120323348465313965660352435650765160,1137491847307127220128697395330153242758312934004433258,20608661482529335803984065707123051,37078760484187058052609312118743406,51026070278929518838568622659318386497773141843033869747888497,496993401694581466598937964389612001542409205867354724868857274739,8656295139486635824299925494470059635448371591348335255927,168832159161389010063418160995292094841,168823639380556299970306422137990259067,26936109645075900823669787070734716,2373978620878396568515714134302272540778877,30923247796990458093039034787730562305445120201778555804278058311756128638,8032477999572977350579135126282623,35618426992724137782085110026150274,2248326416552882041053756662147,417993111993295871671351723244404500169139276976819382959218991495,2814984561348931232266163823500482590089622,417989295074022173672672475948474057014638115073699631250312110487,23071653675281710767188875357653997093898273547072276007230600259594170672914710503836,2727365079750083884460456141108529402886955728496069168042823388911388625010270625,22342574803887075531931009216813315538286681546869238535096285926900989541920952295883,57123308461466027502371366341540752860311280450848726984693315747686392632167593858756945805635842687058267185622,636946172948393556523304437001187258217716577979468549469869423828169209223178843106539975289241141992702530817755496850556947244142021820554553060472496639]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4460074430663334435100036194560163093167879061585713768075306463127820001347563619211967904904383814078622580702668446940200182717629356491857214117245520964973236843476498313326332451371098723517842774976406967279517187689741040750486507905156858808619810232111497458193631050686231219897535919822638735565433201890819431437167703641212151724417615912135489896674328360209923991495284328636126812912902849815875591019352878951085830353939934913819333009070505343514605049122021852602240079947127886230813815091224907333521406454648745278861999502934118173776880382054769504353243894707939604386453493860667367848618132182942947252851705020137707999978960225718400505940167290337784355672502487314707932668521591495940494224593627790264586290459396030199933738856984870700877825382026191447691555354483123807782069356493234707517567657682009388663860178551242469862931252570806165791856979623985335266915747381327126176176301330161006491133194813002908808862640072755548101076114080353610873973111937341721523989127123550784375383487097452038758637935318781475573972448738626450086454746967845128398529016429733660318948858547280846327624075925607214958105973111503704674473005641030562161844335433808271885004101777800513544556910496804026137073918107549059026964176406908644355045004038207629580171079251566950397163756279854348127373281899810748415519359311708965595786650742573426465448364805871278588227384239795387181809617061860633461471398059617826147493697824458459472074425437590896198731330397509993009768963382082073937186961047748013048280583175329583044872387514878617211670754892410517904284930155892571357620735210469035793547406979230922424988514466324982454831704433597717000551386718850447052232466581403195630931302038516283059459802263206425629721269546288667631670574415980510078123726316798734734311594894437121241578395044495721401126872671714981098373560280187069175903439085168390976307026155927913009068350449926937973074841791279972043129444054234315714992450738216182302629757843998706294897452023146416471535535987791362094653490824461990398739891642832555006728064108989501744882802530613264952227729308163078265791959146148922185882686185136907555957758985026825530772982900286334637632410379027069934205830049800186994008946090093696908951906284329972309377644026339884602887505155507711800966541906046729575211338138334665751110572283843592668334789110198078327534067847139024577973647345748388975789849779977837520938563365802190911190351297578047461943296901712560527248605573809989567089462272351349433396704404344193134206157596049039931170639349528029230127571031722314590987228468202522433126209420264925783846140318832603551625577677956095177489818583618374743554891973198582266460662419813490592689625731790770501958596602071370661031888781132009068860009224624120514483168503612008677705291276396274433157845843109170217830318135157929208976171239764591503197952079470531906810370291822776740359549603373605240707295670916196055248363976279435743866860196359969933355249452652155362595003885026765560502938539613878421844452585516149055840324711829187399850570168699969674197913560739339358167003557792481316276481717910694726801604560128662859839805343741604669952289257937820015164662598457420625788969904743978562361310385138555381819302127627374134915273929475932691881804451818367481913481600317672434525173709030490540120660041607064752422971346239771537364832629956086665342428105746952879829921011101539474663447921690542126667517342419440690176120150782502592740366755564028403429027882836602317780566553447328422077236566681390211538089341636642203640793395121577207241280074371575476495176533519197069593162436840877997253298436757589235322528177239847415713905219288356618021386453165193095591037038759388591858799390697438892116923429762466975214)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20609146802171366880559020827517465,12282960395664461306270315864720774316063808288720918657792533287677967837991927863174335832367750,610545025103565217545003655,20608176126606247006052059116118667,2373978623393385641552547310087916823683724,2373978623393385635507623064109591597326990,168822178442907784442174249822299890319,168822178918346880767343026200198292112,3644632099623214617723770675857,3288105365504759704776342020754,3644650234838350151290476470931,307100366086776668247302805,289792312425955232286144716545143218838,289792312475539325368024614496970089111,19447632882839669959946362467423532065522066072,19447632882176353996653248055197182696179016345,2373978623393672855732543478311847372399258,2373978623799321047805576886790792398119580,319035328382785718925210223259301061278,1382991288400795651643957521407968614294175,2373978623799023924059309171878229022745248,168832158557202938807910434213979628194,13462201181586750585711464608929853990276369039981756719779,4460688102808501568935784216049473661754778276,112496354547374848503779767922515089241850959529855143189586598,760308233399300068263744618502443470320933643236450984,51024549803869124959881802153857971212053134396584397333701290,1508709613137693028060111045266165258215745797372912299,51026070278929518838568622659318386497773141716933080181514924,168828832172703294487136481702536815280,530755921008999692014396081,552516585762063017159107250,307095643396118188314272437,170161792854836449777651331883433665206,20609146777992850488116908047246007,168822178442925920543257926281028477625,168830211366652825142845472125181502138,2341311511787895842881568415421790850327227,307090920200847634854847165,168822341306381563324582108257927865023,875469092634635124462170521267997813448859040447141560360409047744,307088558873510811219010241,307088558873506413172499138,307100366086776668247302851,303084592264986327826538107197114819268,303084592264996000708870578924295561925,303084592264996000708834550127276597958,307100366339009033705824967,307100366086734873920545481,307098003408192809157796555,307098890167064992061596365,307088558981597202276098766,32291319492581300602383184215646927,307098003750596136631804624,307099185278965576536171217,303084592264995999233095024230512468690,303084592264996000708870710865690895059,307072276153305872892750958735890260692,307072276311762197921279633922978161365,303084592106530002798009432010026918615,307072276311779123768197954269482525400,307097119279671312225084121,307101841718174379627913946,4734189810298395324030925644507,307103908150027526307324637,307103908005903542138446558,307100366231041389904536287,307103908005907940184957664,307103908294142714383180513,307101546462207011358778082,307101546498235808377742051,307103908294173500708758245,307103908294169102662247142,307096527830902052632142567,307096528947818962360738536,307101251350306426884203242,307100070758723105753342699,307098594983146421737497324,307102432590553255661478637,11230887671163994540315811048400156721937388223169615373038,168825992526374118252790113683645145840,1383064405920658285948793987886485487231729,2482868979834837340332859417968584796938995,2989209138729742545417362954835951184257780,3054543353178562730402330879462850680857333,2744207168643302652970964867293506674369270,303084592264994792519623562994049622776,92815613549351459591379160254450576494909769360121,760341120219373510069217230498685837326697421844456186,2744207168643302669891499069277429299421948,168831023108737699674547224665827713789,307072276311779122291449586858930348798,2613538739745424584006819273680514546148095,168828832341063142338777450707891528448,2744205839009609158380782287827029618598657,168831104238376114281102819664729481986,303084592433371562825387193423324521219,307098594983131015152935684,307096232646968075723481861,307100956166372449975542534,2482868981214209553226514737650473059492615,307098003750571933954220808,319035490691580148676016214251745321738,2744207168643302652971260015324030889632523,168830779789156774627119493291257897740,2744207168643302666264869220414928470680333,168831104119526616954788625499365319438,168822341306381569671180878708278076175,15421794641440101518279880009579264347280008370925722141419189945637033852201991250704,372204448214187183493388151736771027729,168830374032016304810516399943858791186,760349891013496713358724892109760946943967327053685523,11329992833241945589760149939976652328700191508,51025923171335697534314733810636187450452803671403049943180053,13462201163316374383738492896858586757819609701578172801817,168831104367136380606749365939051176730,2482868981214209555635069217866582331761436,2744205839009628965421115706001850605249309,19224625406926474803751394576890311217015956254,2613538739745424582797893814492394026378015,92816237932106723717680947267029097960464590316320,2744205839009609158382258009213183010808610,2482868981214209553226515854543180647375652,168829237791144909664249031517167428390,303084592264995991410576636665466725160,20608661482528893082126295604142890,307100366086734872308097835,168829724965156104426879510251126039341,319035328382785717596089706510765466414,334986064332230092562046549021969097519,92816460966766009902797155265271418958919538058033,2744205839009490293164173691560367239734066,1383074375049269231675340623546960350290739,2482868981214209553215741658861888470262581,229802426967673572933918800801149051808452918745196414931089119817333219926839,168831023039413057474565929271476757304,303084592265006881778162103817177670457,3424311485839630092317119125029138989159014889678645860494906692477754,28051986665109355109028191241495976379054579171502735850592188327063200571,112692759038186976157081186305158917993982159122494270466433852,168832159161389007554642827217220150077,43161997724797493052821381492024139,170161792854836449482503426709183734604,168822178918339627212425334026029507405,13738642115342794033728601370147976813503882065,189005172410452236927257911661542883589375336257075763474283113676441428575515995715773272,28050661637642477139662941853182003491280556892050902749016395161094921693578391724892,51021133306962490640352090236470333646795921723075309776712465169500087135,92003431775227544263671371565295991411426128976467425855185761,20608641630756975307936956538168162,92812134083145026246327398408058803541828440433508,82578060838741674851406910028526162086586941220484368106528266878393730804335402201879824565113299817,188998250718733757418633849829911927424633990912636446381531471133881082918200344664187759,12533715764336362283616899447336272116109091700,2896652339551280119654910368337110800343926,421300193112366477995246304228576559145148019901084524861819069303,2613538739745424582796712267928235168703357,2765983910492361030180677431469676617442181,2069811588278432738919278867299910033802278114575531830117974281044211115250265972814958601110,307072276153293774778820552188269831063,2816397445184207120598100387393287636999794771857098655241246935225318331577082777,875484760280422977795426898734987096881905890192898905107374089114,252655747329852710686982688443235175450616702978464859577054183141635369697333593277080475,170161792617170092727104873071808619421,3486156429862930598415211439006,20609394343031116973591694625350559,20609394367216569377746364729271200,1034939119228332498941054353689443767178618387475537505439711253265851604925064337727196079009,94017302636256075515618970372972381530221917778762638713037730,168832159042517742478998932345541895076,20608176152002101870102365004669861,10691826360813461692153114253175729404980034403902975288232,24845409574301863251820295605631449265074348969,5796994130139423975209498056078364554866074175766165162409184305882027,171737772520774458092171207767199971501263957533613,1857993658769905777802169609571835776751996205845942420771658233632733791209621317636797768632,28051568706943558935241948945576451682819413447311930218904092284748833734,2816396549173587948838892848225541269772920174261922436968800233348833422233150412,20609394367218045963953400222000077,170161792300233267548738952976203195343,211367616681540250388628359942037775313,248586000563517894830943887106755470290,291121297052634362819298852684756263891,211367616681540250388610334545190790100,6228813226941959361773954071451731696576205106125253747669,6228813226941959361773954071451731697904514814411626619862,6228813226941959361763314973900479752317021914103793427415,751348862987041397653464590033461295030968032300442584,91717390485000317086149685378193062459436011987929,291121297082408996682977546849325261786,6228813226941959361773954071620091543247326531797907514331,28052080927816224917669413199401660049180795763817855763078022715865670620,2384865664887679327631178403274131066692573,1513742801025747370159463955914284758934494,20608176152002101870075982095098847,87588030223630054777313568245719841133567247776391987228156897,418005567724990618325554156823142217936803373922396690679006110693,28052080927816224917654430613091831837833133796299749135486205540564050918,605596703213525592897480806106270791317492061049072302119507731434,40567245845448930172054969484485611,92815345646363901754984280162204853793646231987196,69453588600573950618215348877887325156486288096237668814346521211433842725890170086880509328659424255]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 20429375065115219590627464816018491355562102208124683953361781793459479858285424980516693331102310090231531301085941318927892468656873244498123964166947278660987835072630679558593892935571896212180861811124745128447995922588456134357657701581998099031631942536661597585389885303212816611929623632170773949911520945564903624684010804693199882439432787517273281969353715967580018903132730340060162440459074686659092325143470817621040174519742607057772895714708299364067736143018382826068623266810693888463132752103840288507004665160774337628133835333387791309817899705291046604957760685934867516775817675964578069642583031659372364347922452862532874421687340123775897105810184706725341436848514143402105454641775821071889188583010084058359644130205831508123559297950664199667756933764556843527794789874872267531975047868114871313533691289719923326307449358891001439304180182446474246529423674309780419151706232229499046753024373823807557110476477854022634583408675637533416074668454504298804971408048874809929474199186113437652295338211061492406852771808830289791653396565245360125972625272138502892965268160350699253356211265926709263449579067873004226992896834004692979017358407895430545596387322357722115331262179442033478796394243759247655456163369761731815513140101083206207204899038752787453196322417922087020757071436511818787434694400011929409272430660392515511143700485764642965140717134162229011986241584927790971689499337576893120300235192722262926414986032605487839956223790274311000385122880280878348984479030084115721435163412267383894994189929550833406976058387726228358871161310062341627406508589016881739684858743687655499194398366855595620151336318486588046394572798476829280081203939140931762503313300110227652079599795703740181832227698997659970552923368312484582294088773174885810533413752706536883348491396046580768530944076802273592058432846162511797731759368929584969208493290384168831734486544411143526636092021031346862899724745966557555622894247795222915277894025079544183828541989716048861732114311822702527581298099493017879558756773904713537703071415164274869668921510681320903013790877337050511024109178155417991397452063636562409778515398416892023849293723297828559732736721344838823113295945593904339270507872126933139595310883241591645535673873811059209560496116482017319890928892048343260596505440084825934640443842758513142314964009396437704972190648841765018687348493606097418684023336009278415449369128195140148040044702351204935354610186929773932468557618728322337037719809563108861922402166928032157338259504256938297192580970906526847753682734507342766123452757493709243266463591642661907264728404728328725729900279612517948099330251665337058674965666587986592993060791132208765097064186833740956622610995887413420787926312741430105836638897724770492272783856049445316856236615619706337685063745191068351490053343873481597282495141833814059072785911576197670225555693483297183780924425991108725773565740221231118347239343930392421220422355183293853224739006856338952985978588086312727828830895987475175820274089366538081331513112942986237393106962193904414613031685846930545749491591023970152601567497590739446376709437168777404273790612941963204852262654643195076188119513642172056786788503905880819330408287679565822397893559017528332454633455349489508023177298027097962810399684724718409108458754783410765643629152478246589747901626560769863106128227424392890625314532547243086520055153532935392243636341912841317472722625714217716052898250817198303753817609438076349244660868518205221521917484740003938760276149891669498559482719684062889821885451928776153235615443771700164325985295047396182598163983380444406246716918776023782895887498672807027122879797192302391724796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [157122755826208298966134253460393787987409841333253,91717390501349158767269027301491350861199037506568,3231292257081058091666420014291245095536011433442143842520219145159093062516712519,28052080927816224917654430613091831837833133796288867622391947972967507018,168831104307715266837672559380162552977,252655747329852710686982680215310654333521744634733456267216367577325490780988578325210258,229802647850514962555535753639912521422982662677913676448184617260533952914690,252573928226989975678930375426107155715,1364971656964867776918787788557044993021930472460264709,20608176152002101870089176771634438,1780495778658043516708934145161418849988120700999009924969398578702430749876378402608365282568,1383056428280617889128275590330175025882379,22897959889448541068639947849449773238659738474189447298950663907604791778670431526822821408951164212171358731931822700796454114418599194,2281707088312207093050775165456279045099970645674556077445448706187981838700169403012198180128,69453588600573951225373500919133482867304380118991970268102478653536797855529265070245908589796500776,69453588600573952439541558560214152193614580899898781951590240594006274261954543350735388526902355289,168829156215831155805295494992833062254,168829156196022904480022362690132157808,8478221264718500135172606233333877981312260512852206661169873140742254001580773928710618109551989,760324676095552321891874022355470444557869957939045751,168827533949910466262390380463840863614,229794032947670973626101501815215902916728849067312703994996783584548732642711,38182514128552493072746156113257692870580242544930318892361040085617170274112565291544358310723662626106567140778,568963797815901818385331605877316243522415639899037855906739232537521848800596137057633338845888726017456,20609027921245806197192620665775537,17200721420559868954800209481213364,52931071820054309939893392232530885451975688209747502537001019818403749471495500789850997503039644398194794700110159712226751764064671576872716516030413934850821826050988715538865378041339269975561148701089847411231969936051834036503335911473144693630463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1910942157982618138453533244231002064103600541272041406184605356257622806264962447604491874152811380974138139389933184540167307115108199679619410302156081070336113818987925289808416275670747719786205151888744780497724874376201585194877713627461277552367165639934401108344886219123622676601487379617119020919404459132110143318436401732815404383109605071271269202670737725481983946898495458848493587640767946482510050716697105208633434586490212264020301937270840046932378384561700652387479666710074765098209894276782751814674407077063749679441805081608112991401539578813840339675682935566368773592750588424761374659268552602210923687024279904464382872112977070248944202538613723193583905869451684274739828103723490298688418272619297688296322818039801933412047703018635905585429265070790692829959332725737315338191870558367003227085152388804238304878940715617112237530258071458189045403762985898646346762399365075664934430754709742983371002550531525724594874308737198040820721932604808460402117669459534392534634567965362767709096145642245512885953052311119329095561503462827120305495652629097316097754029398425966598005922660128798616028329825818206201179565124001326715110101760232510731165416812929490338567536337122465116989851020599390216371170614714317081976718921538012123666626860696238781867109702331936724502563380709754761442656758393675328509227400209107342366380557621706980955593728643765826467841489298858882761695115816975042641376410065245302428053567342746047257352683033055890018540908216403829668046099581038931118080911889383882810380602853587525389020626078060914555893407390215990320530560529179081676647566132907045529492753335106478053433947550091998732096600484108839224962362471117375597395299345437801697606125621177007387820850365467014024805823709131840410990768761741879746210789087684869023295478197546664803529676018587690782720182854662785958220306701292037482631187907597693809891425861002679678743267905023189027860325935853976233081035856329681906382885983387300663780982134170070590019772429259917354593923469973068045108090347297335390477467060190705951254560399552580377985285245005329778392045106707881652019686211371235151253491695815941094974848625876114401826992817850664129501092949506297820269301830708211267356736968354046088986811391415631280168879012875136336301218202058794845378721603337907297303470374207705465347154509406936765226057452991087257374981518430908724327651981163661140644292135784873882802520345888436729873952513067242931383747362289935228839339023538291126399945880927127972674853782512637317376978843312947717643279941400739899610568894377891627964068152970755651413278250345847215162174310348376743091072228884971844379114647284386755879469637004456036882846859392729921044643332538589045991740799512603042342886574112011724469142592417215839012134392331562458538279869658711549835737047704274733)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1034939113338883709135439585695996843782442377590726517496957165271744370773640402413664970314,1034939119228332536031812284342514402015656800885279133443588029875759796575017104919285048950,168830859938237860774921831673895364226,8478221264718500135172606233333877981312137898242795159125990587256725877085830519725651287713477,171958756401411550043443672615933496027241232743953346949919671779059239608151566601510442618854100889240013081420894525414549246,1408686132440504643368143787728931613391185131121732691156730563536971890018809970810293792260064922435228949107654790290630774990624,126335341213522667966273433480706939842650902137097394639753726869288844696248834259527545,1034939119228369592217558290090587136029823677656389793070854908390955327080011782114934630267,10275442763433336302362817817041855765823971054489058887410406184635453106310979953874337770213454890345277311,8478221264718500135199746108690059004738107803484393895110244335187616537452297476975562099632037,168827533603254612345451614624652502954,11539956796951622383900400224819258110791604309484394618203495237624320914640994533329999922701642566128262700455747944458625155848054709,312791155741102023252303711058973027171143147396009944840080390089285637409555076810972504027507435324535786499581902,84176427118045891022310629140827340810014075967880167657318961605629549318134946910283523800003821818690060527575,25440764036478681572991945165458426178418908634254074038124008961472634622591504442010421934538260402854902095206893543787991449353693162,15219942570055712706656747435941069686547340261832279296156339675492402525649034123324295141763065,561516770812749880994642722912703280908956701932232148009638250411448078737081580650314815766413434615799980096595965,1311095957401627973715899727311326983161241955364153343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 30725588596201570958599808686240534541308024676598700130964555956509077285580128662726402767731620569133565345303206827878469450446714952446005861257938937608190735826782996627705872838386809782053049340334263163211775813504113932764796803222542374613125686035780095328034128066551497597964690506432423909610387262855932737321511957191462543600936183843739263078999584820685941479567192048001904263223690705225295838422616173010245709764333085117272955339225667954635596306436803338378041943895492196340770793314323405247490717828639320665467089765363375097244201808145566543041406980606387779197824605195447299019165931463491954922851248731229772596168698659082623314160252460800115876286516556594731783711788856754772887644798027913191173201305540667439769839956376127491377400617907722977375385449052636839711747063617344882723224043068704730699600665702374400989164556703046325594769307721150871170254513118106297545097190355957644321715302361375797855839722483444092211931681083892368355562342304985862179619977436112227809087684572911272312336345249188538796131325412363284578243061828895114934755841030061976420559733611574141564085351116738857191945035185759672965015052319257485557589440346479913102273433411192911112847159747979870460023000067462358943826926582132570715470789819735139424732336541436531785772415765856734631320245620146784973618250905394339333822402800884238121058880571174911849743329981465873734691761245777515399968832064982668203845203893102649961310431884437048027303298082777995846403779244953911815890575364519973071024845322300481694893612764751601961993914431935026708392862749575177270909329373731697170720157763040333029732798447080837515901456134527345858031778305999535501399276629164041223344369681215612390966011019780050151712951418924035098447806387919935853948611963130128181384474821126742818795859648133493264021379742136145337022451951566252068002443375640519580515327528358137673142444175553389872141463807358568834151913380902991484513305603790529753609246567627004019023704667059768685463182363257424830609712741354971432284468366205069889899779633384197380926489521864101895728648292545070877484541387372188392878853395523147398947503155778013630735208269557454889547465128795986522079116120721790904134776635825917536148988600373242085811480357833439455138970486941646928100445309098052450690542797569867302490795719764922220326220706807163269605048611923234134090188481703282700235977059711774945985199208112649202514761534820080675401005817512943762026501860967159724292418524915376917669537260199237669888185651496955277716065647940760343750506291043880361833745068474951068160038340571289062824860585008517499118650498820125819588121542611521007516915671080044265490311633126629850950886507999880153113087838924)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797815971084570505912515323211941853165053097300904457472609349986725470217127005503059395080202409,11329720558159832863736265705990560503472892357,312791155741088575486666538308289691200938175667776752963178874650222010301345852736104756490765111285703093335992801,15421794641440101504799906676151073009008792538665264077674114786812064032408547207664,38182514128550852167377997379575405026634704364618736141143610845779327550975168397690383641512880718491926243826,1536655322639247967266867866149646705031901047362845540133928734525302498025279815118546723661450751085078650635071740295537525898488165764803071]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 383351812094068235688193539485918253534599525443977407184813650790173484235830473865618270434849736977137570148779861238524218083619062684337271037898919155905059094634903529250076452370845920405853703313403805469788855969648732501102429280910797728991937545501322287595937529119938428343860545151764955205340086164778483276376941578753853772546833538356511066893317163291923018489818345974957782470066786205412002327747876862520799403881870016781651912129632969521352492330451266404961049915091284732135005575386898427523897949827225149991099377254574906771647117142868903177632430386716770076902849180225304574781429903126876752057034954513430948360620606972334273874123838273325975534480127585907910335552790032261481540437242954184160557063861500932133650555645892036091454731070169230610498787927468501859637153887353954787047465190187872023162355648517618513918202666477280810439790983949412002506352825125705516194595700873554483973472781981337671939212252297082737295485285053337024795901101416740690496651850404311280866445170556678023604403699523147673278031530687379224855498339285567446318804704251255066869166778093985442794530925704967672553089961378203507186393924031339689673636483574769764345816501082064844324541393685439063994310824112297048963858881655391845727657503651781672564294903092874038047184479159153247027293705298599167821361628725338238995592102119354849196295324895778561604811236541649244688215101482864114061526426634606952718986406542259323033285106482161476674672316544232337894119132574774470659444508905484049029611740838613964375188380212314840798792217429787577888931032037094599473830367827491926909474547059015993159949835780090158619566734011414701978332124983426231666505761155137197468251778289987001631142739860798272118079162445945234742544031746027033127748722673945390099791787001821912852422992384704876971962419432936764838383746046290475626478565664999492573099969495959631180518723859167250755018899634842990149717155251810219067276851636693081125813787130342302181746842826716117717739423231681964036384796337177575010598350269904043280282305817202934317675100111262553556506928294803053473310427576596566107341142039811353674600189694560995371299776753277582554332039461066796460526209394316498652254732705484318582677299455403342684443397434513993768374835312219241463515225636520496356430638274684903240083194775528433157049637929925685056249488872615452447246163121899690285985906915486894513592857463018907889011898200512109867043760886004648457825074668545019581518410912562905764660915876441283736233498223447150136998033032025991680970527204367687524170858664745521620333781804687284762853421541384605868925309195527396794693416682508882840659829894493771079196578482944301785255562020244427523653)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341702677311527320835489824312933961734867448543822580303003661621500213640005004175,15421794581723650908119823586576443239666581171907317166319163406904056873477946321870,126335341702677311527442171708487748247324937007642200374354717226011712856100028165499894,8478221264718499905441101186485066287613728321108287095285501792791904294389796252629510178057213,38182514128550851499837223914586143945427023396945404414450555201051524048058052394205254720317241694980239633407]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 29160265028097469090115149976986760011344093841587624013141936307966110219233547808481723168119053890441838088276600747670084166206297011503648001173531213503618296876866279929269551123758576259916006146513622910438284515689506993950052659202069366568345036592708300739937417085282688293439962567369876146059239702084300552755563493297251124776078004040680065454524357406001920790563772322728783726433233164958337960051922260146664760556304201888011258623783222267522343699155319332733508758543042547139432260639012829572557377982243576920408878561574562624205906337437982689968870975526129033535317395086217449089289530746412211377321224959868572579969432941596297533577653187270802991923461398084600049084766475356957441334197200609523448922215545619233109350572555152198027417723405632427081179527493069148673794183507628365626635802860295113169981244797771931248688805338169837704684028439301379046722512074836431853076879932586372060943435581807326585736068929953152802320728067810801709341896526481752225990120756313514509036222295140253964237749712494921864141739994449522565438470111692488588737654008749489779571999420026646097975012481519781417807357672338954062546298426276519168888569954070807520952376675442830373862324182921604673437850975360686324608915568337190379201627438003712632415857766796574540777486617196744012001602544376607580315497816028025608709008563618011613968010555415647734590335245636822561055017230898965408244628698603833055753344724861026184510738948277812832879224266333131228288257399379054762376265572194261406951005131790187293750647519672878742274006443279225605019804409860919543019261648459205222614756737638895823824314534258503145494716488665551398573560797644315179440950997822625763410196265225622675155379807026414448254218172577356952469408488128697346494555032647951207499353834495286669707656467492020501588017501465256590634105556390006649265559024966573255134121540921555299524181189017862504889654067747705102083032650045632309569725403464391960507126754765749401852523143044469866485873893258026478900432455266483725077048109962236235071025406261388691067743049215367111405210413817763993678564890646776145239220346350749916472426896202745398828570088609218253380571242050515114998594281984039262807072672112363122280363794640978473895055377832002474540256616917605603416341955305823295498816661526418603633349148205578113988419204727629274249290941293645372710256060788628191864323888933359854143690098931911859695162711949793186342624069750600319100807675372107540948917939585120132440839958453077253002427293655725749652312654988859417641186641777670782344224702668639044212964216716005100250414526854218356453066532428119236236989897470019205134215122536021094005668630545164457391748904389890773605035280097073520557063426564)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15421794641440100952104541338158436280266640354222473520897082388899990226238202555407,15421794641440100952104541338158436280266551151241679398404516246026899632792178633744,15421794641440101518322665137183538731023048817269131447840129333348952633761528392721,15219942570055712706656747546369014526205475503200457625561788598724491274472921315329047779191826,15219942570055712706656747546369011235196360860788373315623423484023481309001190048169321081973779,1882543291191418642374979147173108933027302749345635667398458869168881352908581912,15421794641440101518335835199905027515005161075260905333598218525564512155791123393561,1882543291191499532090016615575052924846806356197186061981294438430032334875110426,1882543291191499528799007500932640840536867991082485052015822707162872608177892379,18724296300863455773502755184511828431168505384119006940064147724279739249103258161283644623268894,2053459594315477521781184707901431387975642127217841449356709952793087796283245052736997272608,131243588470063518331012250654406355167510883567313134044876752274001308839898082772160112742642068513,26167204185456479842519757506423088442331160578073474428480075944566768324019251948578,16020945858162050577516143878644259104947866082042562649027986752616436443938453109278250836798500,126335341702681834987535389520358050236061742087396453478137405557313422503278578701020198,126335341702677310644234338640696590351532675226343473538849792598262919293794022198455335,51410882065107961614449051205467640833001513808733867763241624027624002274870068409825507821409693184056155548712,18690921503427191664661929188188186751310579292264888898207795193967753958469195026063575742524457,568963797815971084572691659608157746618455310811782052661393760656806808145888073157224503125316229770282,2053458599486864667649641443319987946603550648058665131880323771844154383508166257275276733483,126335341702677306999667392208545865823571358781527300870629374441752843837368308707994668,15421794641440101518322665137183538731022424369178988583288313169306407404123711450157,8478221264718500142592347416497725885355589430342494168540156054502208083098631267161203565243439,15421794641440101518322665137183538731023048817269131447840129333348952633761528392752,15219942570055712706656748540287863646137063752179805964783736848006393934948910243201048419347505,1256566253950348736074861200469726472895310869952407888711822442601197418875375325527947970477777137806386,15421794641440101518296337064266399434347944862258070975208603903156653533589814750259,1034939119228332498941275276980635858680962810497407209856891956737441463764615158839505955893,15219942570055712706656747546031974049627361372270104022160978882219044524886625457602165769088055,1882543291191418642368149415231843792392579146841518816091205725591962429868321848,15421794641440101518322665137183538731022424369178988583288353064449002718616061324346,8544983082802868662117026023493075702209946307234378716009693327289928797043753131821230217866300,2727365088364231705130469607442891300624445120066387059431521014133312130352524407,15219942570055712706656747546234211501860607661815038641601738904206512134531416093434310138375324,168822179037201213796935674483140734328,168823639380596198802232547973958249850,16414731457409211384560863023711089956838747515,229802647850514970791338483631669647245801997593282264535033272583288248184188,2562385147830997682069541787241441678012516559135260727800644631911848750719136139367850630132608748995327127470087449985,19180023904566361595435513831260257199809015170,51024083871342424249182712649434947719935932698757862302788996,1034939119228332498941054259329630431832605066767541257983775696760540264071586060570110045671,20991059131031533011491286138929108394438891671886614716751435302387306233869616581478872147959105110102776638986391457476095]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 299573475793002385688806125957333757522247125230546446242513238881053852387110615051818108660819877380857020882231045983475367319561766290672798076398490308199796077920421152264725090265851310180467862231176703207371898012441007086533433607731685095049841013595011895463231963318626792343749818661693455186249227863862868591514965476312998819809742936733320274454330694551070936838652298173887183561062295083856602605757414238729651308314882304127521581640077183571677435390147758585905570696194215889520581121935924418021138286448509668869084164647651502273512583344267761348381894790517705521115781876172683118072318922963110002263610238249719943134239417956258120292144377177324815932732133899790372261014771081226362116977005098882429465633299289160797454744698096902675496576622200828140856481638783119230617029722121452069125606850077401403565508153970921015026918614956658695070462646656707710900758849582909713310977612013245929095513531082846076795171363204822196942913039797442156509472985412761259333070164400161065050170902550191904278950811774362721543572398651275730764526458672344024274835028060549528641573135925481978800550474390945206388100288603007241002821382269104075461190820219599568046011960397969763006915343226434098677686345468946398190560108606830761655631060447415307229204610634827392586974389142264700155242619043040686917650016479779259153992134265657484236937761300134319480938255048221008071658501700200493670894491699038671651220244293863295133951666789691902535363464257244357524928934255746914348721082324540765002102442140214152948658392592649070912190136044246001799867167674711255827187758100999761863840408817641640398361709667556308692204756072677164726192754559187211651872603141025358862073779206774019932463747790528007138266582078989505517501112844130884788726995915570939265475087291122208409485969887633340087643892990391309610039549401320578464108869393526662959969586593076655596410905331714480819813125373208291661005236952125089567958988003091779076251502657882607804870014025943095767914175814627619849986144612021315912758877166718209849790918637378615989057047485959517781980522306210638618272638907709715672506908707694691419644509607490126225555639317003700368349620492025280855930723300281319110302908230020689300055959920006995542753754476204205811569590404573319950461327268995181463401423028746352827143206619310951697350138507943565063570271684763287012835472472512794422315440252940880756764320961057748458746027482205828169906169571286224346864245052734415012824655072922658974477445064215788072259675457560743471048963362193252600296103783456927905237643612030462255592896552561259425602248338807185094100532306384155444990446556306027884872503437843224738427218895610529638336683964303774107883133095294915428270220840407142379105497814297841297426774299285260146544677085567192383254932273586872796839361029874299656438341419382761474055026843415499294716223310539233808889428008463651221241033291290327628551113425236535807535152918252565444357631016320)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1034939119228332498941054178444849698373747258401071388013807271003864079858565544579931680333,229802647850514962555535771599941703831638821046721428303992440122727414738574,1882543291191418573254948893818163375497073972657468896908829377236871653925957379,15421794641440100952104541338158436278073986441247760696935535684177184531649619144599,15421794641440100952104541338158436278073986441247760696935527221696447229245396201462,467937004664898818389395169773139572910679897147888090997894131428386430006641947841278917963015315690848850131660799]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 9415681877729431908204714591498847236503316679537168032019248198711709728964280299063830788897516573873139658649003669107036548682224531799509177934351526121056238902037434332326895319296226700111861805178849413998193655305648229190037588388238094231406172836141358240228841413849955277141714665929545689651166553634071086122214784524565677795496536451415378644473567929502486053659192616658487029080149878981717692460892872202685826843519223763609957772365546063558460207416951284470974122470648135238006388523661166839467573823320370307684293521921521142681820710536574994123195765809781689045191349301020628057172710759414943197247100976597169615486074314651737713614625850111546888592322320739953276499793956605629560086738053848367973293089126604328043645316464013585087016078969886953221527194329829059520913107143229716036262317259077035986342610386066919634182143272232557686556306434581900980163076619807876673563415226890070640167364538155746425447629987140753712651696435215500126693813233621673952834980588010158422946157327976882163733161457248603796850635804729728137148794934416661213010802434853181684762773667024538872658238527549984589260627340431429601575912399401507311011293541732953115301264176827504295328162683036952138504252541576229013154841880175594824095346193406720879887197000302955033698718215708027124249771968706070764170545252221181687209541666775390181918497420345574522907169833813775047756684112160546988147571424038109419497388567755835788013782828791917244284027437787457736006329192787370669725267854182972868004776862366166734539962753525625762274081923765907939249092493729669887561948039143692056623834005692660215247217322006076131555362701346942943678280600081064801531416922474446300892848041832810009891102642644372391785668298840280851421938969662756080330684369398942158373866578193414995366852693995930031059564831167632370110554859536847979215146698462897056540972379443460648237896811741520163173830206821660489560211158663905984124433736759605790523596314501114897717511236598370289488863144300543824458635001559136792775778248182967140934934729204612083672516872656431883896207697639710850499451642050220207261559859480182938317178783494693711968550790556113100102109579627862704475990725004558479462878812283710941662128389352902773246897035464726479791794441802390001300054201284521833424896186091908943811578789355925809073428657223872615700388177358127698384827673654887433549489775117348223494028542356064667543513567845924735391307792482902748342083187766058368713676819353831534915737650978584745158330487485062473128529283137065556090226198524682511097710060857104402065672871141821116082007858742670962652097857782497861571562715570972328388338382190539824539087962778373804)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28052081036439814765080048051747133962766438315175005199911025392966807794]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 243 s16 12288 (Replay.Compact.unpack 243 12288 45909949755161306546924085191907991573325335229712888146235853300447146880243763269608395834388202615739615920150014113342752542444470150248233204212933042413659164327211984123822292853179968978686495538777934448283305634730572131036211606727344295059648764761280140593256569918887957142382856176412486393747333979044488330707805098728451129193472146757354242846781377430188441552808129190968434070242477186314667509025346880095199804127498214901210089619430176222698181847828769126198691623676287647775097277970383547382260479848143690630581324457103962519310455368173682363613923358025167731898936429934348786547563006685713697039030652850526777140528525924125493458180662221558784874814547173721118759122018357561314841080830916586078141706187189185793901782220666763147176506972853843465819877846462664321644346427470775036899161948737117985753983178348654622238089108431084318089248552252258862187328315942132244696969678180404169697811382239719667388096658049947453453860453674846497167942091282674679501802783396433410392513574358737829522572370792357466973200267889797747462769656171239334163923096825108490246410635820265208993545706821493190261049135773227613497280698218329790511776792828252122448845468589746471210662909712814740408146292202029002108106320861530260564131008738346366601285054008272489565397)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151010841286076843378148409690105371861324321895323465359252321781153800 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12530
  rw [show get s17 12530 = 33471151010841286076843378148409690105371861324321895323465359252321781153800 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151010841286076843378148409690105371861324321895323465359252321781153800)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151010841286076843378148409690105371861324321895323465359252321781153800 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151010841286076843378148409690105371861324321895323465359252321781153800 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b49,b56,b61,b63,b65,b76,b77,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
