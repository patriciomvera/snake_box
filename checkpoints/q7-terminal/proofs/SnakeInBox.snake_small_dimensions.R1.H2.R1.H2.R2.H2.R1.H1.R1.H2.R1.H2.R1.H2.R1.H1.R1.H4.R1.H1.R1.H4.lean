import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 4268551)) (.fork (leaf 37933755179011) (.fork (leaf 13745036271623) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 18143619719177) (.fork (leaf 48933166587913) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217707533)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 79720028971017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 47832447000599)))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))) (.fork (.fork (leaf 53332286906393) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 85214097530899) (leaf 85218258280467))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 29140078370853) (leaf 55528894341157)) (.fork (leaf 31339772715047) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 70927023349823)) (.fork (leaf 70922862583841) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 802244386511778662864833232900))))) (.fork (.fork (.fork (leaf 44535388905541) (leaf 4276549)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 44535523123271)))) (.fork (.fork (leaf 44535120453641) (leaf 48933703852041)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)) (.fork (leaf 66527500640329) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 53332555735117)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414))) (.fork (leaf 53332689952847) (.fork (leaf 4309327) (leaf 44535523156041))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 68725718556749) (leaf 861672762837914890463374573596)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 4227421) (leaf 4292957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825498701855) (leaf 69825364418639)))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482793059)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 66528037642343) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 66527500738601)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4391273)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 65428794531939)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 70927023825015))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 79724190703633) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417976457) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 1005271996146404661023355322390)) (.fork (leaf 4407703) (.fork (leaf 87421711769627) (leaf 120407194820635)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 88521357615247)))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910161)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033818471898054197563752480) (leaf 1030024147065341137164166103072))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 101717107876007) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128105521160329))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4522421) (leaf 105015777091735)))) (.fork (.fork (leaf 135802505322663) (leaf 105015642742839)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 4522423))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136901614297257)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (leaf 136902151184553) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 139100906021037)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 106115557171361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377247941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4538821) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4506061) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522451)) (.fork (leaf 134704738771141) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4424149) (.fork (leaf 4522453) (leaf 122609976631495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 141304224555229)) (.fork (leaf 4424157) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 141302345490649)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490593) (leaf 123709890961569)))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 129207851311203)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))) (.fork (.fork (leaf 131407277777123) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 131407411798191) (leaf 131407143362735)))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4588015) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4522485)))) (.fork (.fork (leaf 4588021) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 4555255) (leaf 136905641238713)) (.fork (leaf 141303956185273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 1267728283084220674327277207680) (leaf 4424193)))) (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1204243)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000991215671) (leaf 138003004481621)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (leaf 1138707)) (.fork (leaf 12214951990) (.fork (leaf 12886040640) (leaf 13422911560)))) (.fork (.fork (leaf 13825564750) (leaf 14362435670)) (.fork (leaf 15033524320) (.fork (leaf 16107266160) (leaf 16644137080))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 8 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912572540) (leaf 9663832080)) (.fork (leaf 10939924496) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) :=
  ⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 10200743955) (.fork (leaf 1335315) (leaf 12080021523)))) (.fork (.fork (leaf 12214255635) (leaf 12885426195)) (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 15033171987) (leaf 16107044883)))) (.fork (.fork (leaf 16643981331) (leaf 16912449555)) (.fork (leaf 105563317338136) (.fork (leaf 136349643374616) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 0 11 0 (by decide)),⟨(jointC h 8 0 16 1 (by decide)),(jointC h 8 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩,⟨(jointC h 8 0 32 0 (by decide)),⟨(jointC h 8 0 35 0 (by decide)),(jointC h 8 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩,⟨(jointC h 8 0 42 0 (by decide)),⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 15033720928) (leaf 16107462768)))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 109963377180726) (leaf 113261912113206)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 15033983072) (leaf 16107724912)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 123159530176596) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 138555109113976) (leaf 2629771)) (.fork (leaf 2891915) (.fork (leaf 3088523) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3743883)))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 18858770448)))))) :=
  ⟨⟨⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 61 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (leaf 25703874576)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440)))) (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2531347) (.fork (leaf 2547731) (leaf 2629651)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 25 0 (by decide)),⟨(endpointC h 8 0 26 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695187) (leaf 2744339)) (.fork (leaf 2793491) (.fork (leaf 2809875) (leaf 2891795)))) (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3137555) (.fork (leaf 3285011) (leaf 3481619))))) (.fork (.fork (.fork (leaf 3530771) (leaf 3678227)) (.fork (leaf 3743763) (.fork (leaf 3776531) (leaf 3940371)))) (.fork (.fork (leaf 4071443) (leaf 4136979)) (.fork (leaf 4169747) (.fork (leaf 21543190552) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 38 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩,⟨(endpointC h 8 0 62 0 (by decide)),⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 22 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩,⟨(endpointC h 8 0 35 1 (by decide)),⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩,⟨(endpointC h 8 0 61 1 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629795) (leaf 2891939)) (.fork (leaf 3023011) (.fork (leaf 3285155) (leaf 3481763)))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678371) (leaf 3743907))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3842211) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 23690903604))) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796))))) :=
  ⟨⟨⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30670225460) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 28925411382) (.fork (leaf 30670241846) (leaf 31072895030)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800)))) (.fork (.fork (leaf 18859163712) (leaf 20738211904)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23019913280))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2891971))))) (.fork (.fork (.fork (leaf 3088579) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940547)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 20738277448) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (leaf 28522905672)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160050248) (leaf 18859278414)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 28522954830))) (.fork (leaf 29328261198) (.fork (leaf 30670438478) (leaf 31475744846))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 21543682132) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 33354842196) (leaf 34160148564))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 25301794902) (.fork (leaf 26912407638) (leaf 28523020374)))) (.fork (.fork (leaf 28925673558) (leaf 33354858582)) (.fork (leaf 34160164950) (.fork (leaf 18859425888) (leaf 20738474080)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 59 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543780448) (leaf 24765005920)) (.fork (leaf 25301876832) (.fork (leaf 28523102304) (leaf 28791537760)))) (.fork (.fork (leaf 28925755488) (leaf 30670585952)) (.fork (leaf 34160246880) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22349217904) (.fork (leaf 22886088816) (leaf 23691395184)))) (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 28523233392)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 59 0 (by decide)),⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩,⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 1 1 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28791668848) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 33891942512) (leaf 34160377968))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22483501176)))) (.fork (.fork (leaf 23020372088) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 49 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 25 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 42 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))) (.fork (.fork (leaf 18859655292) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22483533948))))) :=
  ⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 26912718972) (leaf 28523331708)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 4268551)) (.fork (leaf 37933755179011) (.fork (leaf 13745036271623) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 18143619719177) (.fork (leaf 48933166587913) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217707533)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 79720028971017)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 47832447000599)))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))) (.fork (.fork (leaf 53332286906393) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 85214097530899) (leaf 85218258280467))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 29140078370853) (leaf 55528894341157)) (.fork (leaf 31339772715047) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 70927023349823)) (.fork (leaf 70922862583841) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 802244386511778662864833232900))))) (.fork (.fork (.fork (leaf 44535388905541) (leaf 4276549)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 44535523123271)))) (.fork (.fork (leaf 44535120453641) (leaf 48933703852041)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 62129454063689)) (.fork (leaf 66527500640329) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 53332555735117)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414))) (.fork (leaf 53332689952847) (.fork (leaf 4309327) (leaf 44535523156041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)))))) (.fork (.fork (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 68725718556749) (leaf 861672762837914890463374573596)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 4227421) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825498701855) (leaf 69825364418639)))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482793059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 66528037642343) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 66527500738601)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4391273)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 65428794531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 70927023825015))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 79724190703633) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417976457) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4522389) (leaf 1005271996146404661023355322390)) (.fork (leaf 4407703) (.fork (leaf 87421711769627) (leaf 120407194820635)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 88521357615247)))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033818471898054197563752480) (leaf 1030024147065341137164166103072))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 101717107876007) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128105521160329))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)))))) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4522421) (leaf 105015777091735)))) (.fork (.fork (leaf 135802505322663) (leaf 105015642742839)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 4522423))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136901614297257)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (leaf 136902151184553) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 139100906021037)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 106115557171361)))))) (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377247941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4538821) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4506061) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522451)) (.fork (leaf 134704738771141) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4424149) (.fork (leaf 4522453) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 141304224555229)) (.fork (leaf 4424157) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 141302345490649)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490593) (leaf 123709890961569)))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 129207851311203)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))) (.fork (.fork (leaf 131407277777123) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 131407411798191) (leaf 131407143362735)))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4588015) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4522485)))) (.fork (.fork (leaf 4588021) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 4555255) (leaf 136905641238713)) (.fork (leaf 141303956185273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 1267728283084220674327277207680) (leaf 4424193)))) (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1204243)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000991215671) (leaf 138003004481621)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1138707)) (.fork (leaf 12214951990) (.fork (leaf 12886040640) (leaf 13422911560)))) (.fork (.fork (leaf 13825564750) (leaf 14362435670)) (.fork (leaf 15033524320) (.fork (leaf 16107266160) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 9663832080)) (.fork (leaf 10939924496) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 10200743955) (.fork (leaf 1335315) (leaf 12080021523)))) (.fork (.fork (leaf 12214255635) (leaf 12885426195)) (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 15033171987) (leaf 16107044883)))) (.fork (.fork (leaf 16643981331) (leaf 16912449555)) (.fork (leaf 105563317338136) (.fork (leaf 136349643374616) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 15033720928) (leaf 16107462768)))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 109963377180726) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 15033983072) (leaf 16107724912)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 123159530176596) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 138555109113976) (leaf 2629771)) (.fork (leaf 2891915) (.fork (leaf 3088523) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3743883)))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 18858770448)))))) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (leaf 25703874576)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440)))) (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2531347) (.fork (leaf 2547731) (leaf 2629651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695187) (leaf 2744339)) (.fork (leaf 2793491) (.fork (leaf 2809875) (leaf 2891795)))) (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3137555) (.fork (leaf 3285011) (leaf 3481619))))) (.fork (.fork (.fork (leaf 3530771) (leaf 3678227)) (.fork (leaf 3743763) (.fork (leaf 3776531) (leaf 3940371)))) (.fork (.fork (leaf 4071443) (leaf 4136979)) (.fork (leaf 4169747) (.fork (leaf 21543190552) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2891939)) (.fork (leaf 3023011) (.fork (leaf 3285155) (leaf 3481763)))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678371) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3842211) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 23690903604))) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30670225460) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 28925411382) (.fork (leaf 30670241846) (leaf 31072895030)))))) (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800)))) (.fork (.fork (leaf 18859163712) (leaf 20738211904)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23019913280))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2891971))))) (.fork (.fork (.fork (leaf 3088579) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940547)))))) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 20738277448) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (leaf 28522905672)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792))))) (.fork (.fork (.fork (leaf 34160050248) (leaf 18859278414)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 28522954830))) (.fork (leaf 29328261198) (.fork (leaf 30670438478) (leaf 31475744846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 21543682132) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 33354842196) (leaf 34160148564))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 25301794902) (.fork (leaf 26912407638) (leaf 28523020374)))) (.fork (.fork (leaf 28925673558) (leaf 33354858582)) (.fork (leaf 34160164950) (.fork (leaf 18859425888) (leaf 20738474080)))))) (.fork (.fork (.fork (.fork (leaf 21543780448) (leaf 24765005920)) (.fork (leaf 25301876832) (.fork (leaf 28523102304) (leaf 28791537760)))) (.fork (.fork (leaf 28925755488) (leaf 30670585952)) (.fork (leaf 34160246880) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22349217904) (.fork (leaf 22886088816) (leaf 23691395184)))) (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 28523233392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28791668848) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 33891942512) (leaf 34160377968))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22483501176)))) (.fork (.fork (leaf 23020372088) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))))) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))) (.fork (.fork (leaf 18859655292) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 26912718972) (leaf 28523331708)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,36348583872420101510567642270797837,249914984625695158228834904699001540623,337644439144631823594504201035474407442,26611551472501694385986224773140500,186104251986542214890497141950568992789,305741587804228498985678562294759821334,186104251986539797038821883895200616471,204715715923834479875035254791665913882,26611551468874179003327384360587291,38944762041267400733681391961640991,252573765106100831984798803976665862178,3763488851832612090560235606056,2341300876828104719811335405163223560130601,4536095224758256227553485590570,36348583891762914624401709066096685,329669314529127012267222960764056244271,334986226631124635566015799560618381360,2177945403340812686520137377560824216293428,36754123136655471211105567013670967,38944762046103104174287087970193466,22717804196366732980586534314741822,281815159094122286975633414628268478530,40891873363221060489675871935041604,233962301564917945434038904101108486214,204715716399240931661029344854877540424,252573765581478272060221599536183152714,4753999269073820604872522731595,22717804196366732980586532435136590,3169205089899514502266808701007,281811994949073091083036218040371122256,34400878286054996355003299541553235,281811994949082763079942993026049380437,140940972118,145237708887,110339657817,3644650234838908657026756776026,19473153499449085832813181545222236,297766625527204496884829708158133866589,281815159004971260743622292214492958815,337644439194149424428049649083057311842,3644650234838908665822849798243,41216362200273177183272971102195814,337644682622678749505226878858565652586,24989711405599679413259709092335724,147387617389,111951057007,42269670743487100654289191162679411,29856974738307892383682901658996852,149531234422,129667010679,28558900526093217473228474466439288,146314006649,139865002106,86177910907,149533528188,136650199166,20122051957483014270628282619662464,212692057483959033993285391561339703425,212692057414605377573633345066795798658,310722272073888647323062405,310729355623630548272943240,129667797131,146311647372,281811264772426257750606996552715341966,3644632100508856551023087980691,232139585852512597083623572,3288099321908733349556975440022,281709381577642519368962199,1484759985806680735895459857299617038740705919328587929,3723878398533872701730916634780,30506011848043778176203174583111838,3268289863133344097525284802719,304677643984648196863725729,1045470398483147446394245491138854889722020,28337441763843861024934,47375869029293145198760,28558900489821458316007685877665962,34388352219162156208309,249914984615784383621548223609961156791,249914984615784381850534671952799076537,212692057929625910616795628322530791611,329668097554835392535778668967513034940,233962301564951795799709967101868380350,233962301564954213651349200758264303807,3169281252668872079474821173440,25962752021863400093065534578921667,25962752094399687139706233443356868,265862476112590165051119559366939250886,265862232723678548598829126245079847112,204715715834702797636837746145349112009,281815159004983351034998308820271501514,34401264525765547754731697400451277,265862476172014914599720371987679809742,24989711368122979023220606944547024,186104251986539797038821883895201075409,2308641084901010426155525582032168899842258,25152079700950013291950005302268115,244597423605431251298635693903765213396,180786690857339584946068513693184037077,144701558998,265863855316446838813731431386630852823,40242836255903469238386607994999001,24989711405599679323150328854581466,1687966048854480099623108216665793750470878,204715716399240931660975290657521897695,93547390322087401046699689491932422394316163485927,21251964278985277608169,119644556286174483091781704285918695663,30830530399284353119650688324735216,3208861485626584720714412200177,2376999633872701353405465596147,19472826683277828616282529069633781,12332903453238093325509526112276730,41216362200273177273388948142854397,204328683182217474765066498,16876995224699094920691357011415300,4199373111202938668743448072471,34401432955729768821830085427597625,14280401093490748104616188286964035,394959865772200573126624221910190727440906410720882871697378742673,27499792950249382468102459206299246368366646518695636804736767809739133368,1782706200384914396352170004933,3235504635776338962391850987576965801428373589370131360313672609141211,305886126956365839019381216,32778473683437399215798461236089316,32940752769725387932413273917985253,33265310942300775141890164678824422,32778473654422589195156423413699047,32778156741772532137806049237897704,31317961906845500442008207579779561,37808808416700183469757949964554730,18956929340295123603777136949775270468576186859,1782712243390789063004150403565,14766852084827947504147050811986418,3723878398533908730527130325493,1225163409777651355497470777062224149713406,186104251986515615127724256599308767743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12899399388151764052066007775030997178486899490899409312052268649547315851711619679705630441447156476571072132142375879487599473191002503751739254730026122851008506093869736484556929662611038741686422775012679403222619567760018626797861809060614787172036385782540987456526527030478639304279573692539287455837864771516520411404005622777607851577071583053339547800589569276698136145928766339268964368791052767898755043725152743033321953738214065840768209509746128634180110582235692031012288467361478770641072938249679159222024578182876130309316785296349201347434100677638495442473127031568856140970053372206329527422855859796154931058910492130391276837183300103838739040253705468414658352031472919520613005682826664834457927598958472876554883600765894631986990030772173567742237716694624641179823224736909197142442591812195730909258889584875893296245472637916110361036117095696282091564570714544483224621741832973895799528356891944483745056711781154423473463503219662022507250092065334723219864579383401082133070615902381665616006105721608438149223679493123340333359162087188928128736491649129884390258780433056032063495345725612320453931031619875934702434580950978081399573580233739077051243930225200653125330189896079467997351769122954691907632526101100593342665736804318591122904969432219274982560190065439868770895330069279206039233807073641571509649341669157460133918188382743763200118352715767943379660786145058624978190982781810955500268999288877837750797812502674719749194992761954911625359975960345073672302322572503827484584938476369827966973567211057407286946740389950623163897936476480631124000555685667985395107847849130695777252179623908631563438484882208434198570523835399004601609744530817007451209809374616172286041541964804568929286329847686765284298444434144899785725961494176074765765490168740602787353514086720830077889733077280023829970998214592081207382089911532167916415334382119166900275330674103864953990410608531225239268694271415069862183975594553405088425710630516513958560472462842947880501032566883779092253827695315291742407115284086415250814239121023126475261467315831888729692119902474826901302411246060147112888863929530566967175642390050617761296984573792748221031060506582934003159138695453879044740805784333846289164509347873224998567252680165767095782429233772852412685718495107655999264167969347321275979008934649056191152918123517154128404050010308344502329858527468131914834321047143132000704583934552050197672302487966301395436784255136242901645906439690019399511375828001144853720419683477466163130673003114531975793550718547742855022364490016999787530760925873533559733192560104189281396555969409062120971081360528098160995708548705196390125302900654779788390923234371195522657599702550387763212124727576021937490175318548965256247140717955014750406553847937757937379745002989458152340999423849090140867280366781072164331442369247175468017511621957272691932854479860760621813866480917315426388138005002575670225166926106532524022734123600724223873984428199007103745969985031847728026128447299702915295386780740212960267116613960882929303566376030296649647891584072589483853646041474806475348034820437829170512239237931723440860670447442626547484092959118073550719226889359089045114525528989401767709155427175142948423270870982109501811984947240712557829548394304531096900558035480154061394908583237165642519357773656826516653199441410479436869882645945658863426734058)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36750328190870162608640,265862476172014914599720371986606068229,14605048363886200681223671378973195,1377582666014979757872685987214107913327145,16877015066798867961951534610649647,337644439194159098196006006725696950833,1505481382111040180887931163192,70525527823883553201582495478341921245701051880006,124961631004007108581960578077083406925,128285431239459015359662052280944398926,329669314529127012267078777397937967701,1505441481507866366797620023926,90986684556429244249268156847242632583949559370424,22717804197567836786166188569006857,17363000485084535830556362831663939,149553809140667595103219737625603707755,10705299692599677252397932330473929046705673093,50423787139692541595616102314420118004698384789673952543871904,319035490681676628510171989515533554593,297767842154862020708585894520412967843,421299590461377418799327487904525592833197288829858885019331826616,20203429272158095787779336930694076,421299590461353472825572184763413202958784624418598675325911143362,1802583359596551916773294838730,3451286245060829811236783492000560334111272437441099229595288777888743,3383883086578947385358840396756476118143925809402549304220340992447469,1263101570951747194193470702168177965992688043621672458097641693390647549671374851218272785407]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 99501145055989058279497514375118514191102671149672735208462600742648347555242330943964021693326962494117552196025218241787498566849232347601005392134123895566521155351080962545755042314663655831601699332121982580771118096391095895387365315948676183875259422228758578576424657215645120731162646898123287348552179156733754562506261801436928197139906857837248688754465947405139546222506428559115559616526578704865576367037627387546272519507108264799472361375363843467695321412769909599872155889212021067299431630469046456470892717025700376690280736690404293594248644100839255940686536619357486025986575022233764884523100278818233626493859349839602711769342854020851522482748102726198296002873498458012266584370942724385594952633785201184540762905586029429568442055588484474255586852202862228384304902306446599043572439251723381309627186920194132533561202239642057036119516753556028536407972071618108342492757757693457619769709832005713839674428887121627515494980990703856804799552897534838063763517116038507358821215044965744002402652421426095822693340099172060086410137321285903088242804104979701153192765835269154854266143404009260814359722468560567823751251808191472588314539882925088125849468720714247126322668145851496282131237911742122896032285373309936213023532190159429697670371600201879854831742675080379822540692869656070903075719456678345375238223905854477383453771539660087188945531992875912322870516684858927085209564863551891215389255268875115991587191824948841360681974188230578749082104545247415048834128346680889638997570822357560231944939572950103647773436166417370754513784885676975684778679824477889877910118886650805205445654415902945603172119682496456770204154630771357022570961032439353198490910160486432339518310236145700676252017423743938276899712455007193407452010946313965780409043912664641291392836120939300220196726272663854153135241978958908627090325881885956766941729162244697020847223851913535781517124704134466367902662792673917193418298741301697037210249184881300357221951662391287978827190736951109989273442621675064151781673440972648216212537537405707255283580276723268934863353486540132677504443237230199639822105695929886731073754356723183861849852015117452294105875839329431366078872206382307178763860458850439018649188508367343690487046746882372145532849773793991299250865599552055415699939337270334657146030528584845463808923072988249550499018793708328920605830932622817034678049732344940314043200366648117223311429053380552553945410000589647330773373611767776898645496843474051546899418874803828436906050507071469779649104967452686814198069302334292483848772790573197471630535018634281868995680200584489377097545094750276624214966711952261071815106102118004674034245365736111906188574536673795772701947774237291049407328249021106643356972213814915573482208098917930070631640060927835672564151027192732714341708821009703743490374106749966)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6155247451748783435062311520121241261527733009876724585568,212690516010896621932307325074059301998,281815159004983350887388327433576125569,114991934178446731835314865152853120145,50423787124726033900030455972833208454329740864206088962151609,311059148824479106846075963685976282298,5934523216631897545218722287661325828012691576040091915452,138792768701,265862395022569459364472591800288679102,32454242362093741088905258800256193,14605048363887233698891799113864388,413056799899794437907382256252946004892381178350492146419185587403,45200061524308930501837748336301137076299955530021519432881402,3033357696940224830834541632247349200296691722598073783236009084327175,28272586385923566711557564342744097689653286516818822075561035914633909517,4575694797429831507103958144276,29856974723800339790418594275792150,11463938866546901962296727345248313095223874846,22717804197572706780649241734026527,1505441482835941850517021496611,27720446665017088619015265032329111652252902511580326180674302222341870908,1802583360039219731346795631940,980128205339789712735389905185137081029967,25962752089563983969351706162402642,41216362196644038415075866221909331,88431287059663199561875595973254363853903456998741,114991934178514433009378857693724382552,4912455596463784758257670165850,769333374373799850217364382060627897092472374552532345,148459853178,50421972644017875721115998078563623045942387779836581884564859,6155025957521713344862792734100610092449537238238375286140,25962682735907564155164629111149950,37321971159045143031472553543996800,4437082994599965164110731023745,14605048363895055118379051963749766,1505441477966001415057699870089,36348465030176330186136438178846091,14766852084827504512073304140518797,265863855316446838813641350566583473561,79660492936459243168279190775188774686678399423899,125626082148349853638616954116767847841,718426348539452120927814157047208938588938494019737056,227088549579570122196018579518668087062259699934440622107229350817227876701667,305741587853746100557093773290724791780,2504627776457083889428273678758212391048680,413069856663740867271915121062624159422485469609188083871739123192,250666272236771027571166862474081399404489624973741737652209123538352312774996324232828415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9853708952412012909751368045923422011709437886456046508042436491504821020548971015253840014459970884786130855563975628793456706486159463838502741743667398491099094929411116836131878087571370885228252260533640023592148549018551308858006437642517361377394983231269571670622645069399785279382083502902742982308504805664769038943803671208904228178864568871976924681995219918071004164445419482041972466225404133402325668795798034479653987377025947473744640577425969264766332662969922621488963761878339959464617582735069836921158717256780251578314357379836521111867939331769737481459877387641255467190612068323975798220738640143378285746074161821907438424660659956846645907065726903602357148543020684017789000961663967238484409099292368580035806337696164851037762415925002145444905984022067211480287676012426274697928659077748085285724895159540277691517531471042280488619506130729898661847823606435231305976570375350955401209616155562604222219057848649107398897237165225865476574270199275790998830299269063555557755035893579788905289864405977491686482535706802749640640867340069120096303941514164089631155917013754558262578182213458921505064175806867194862930577985881717882582698041705142642903138200855520361758144521724852300094485224322311387359580315308557636829242591575319006922395679127393466373312633998846732065873465939381188152925427911158067194742714586438175123181027495914489938935055240902755569554594919879203542954661799921148772151865735455501606804886286048774065699277915376979247072811355508085628001714066277502535756031669643985626017961452585649321660168776662758018954077893760216739243000334399824893560843592096811247208104759920333398070745054589475877911758257067061541876730411946528918235418847682010434551749450513800910340489613733746035293736647211341445465894479366140673473922690918677337316176029654288565996871180660625271038070500616956366013836935775728232797267858476729993961144805707154015969613829394397722303324976730750018581384057811579953539237967402317267290916128999793088377205069207061680394830334840537598510074039893062503892797138374714036205161661074262183205336566323016607383710945406700825007762969373542127081489626400356150826559903383908614800718841673657485569688845347734646284460250107348102917212752536801441675410649709993167217450892203607483101679228901708223610259493999949542555985748301741478465541849573079142245730933648935213065289877034003415352121849292743421975336123816168447213454099691005187917836789032503133872663089805938539360735164611405897970080783895173082636925387754976881489662843655002703496822256859768754369855721148191187090642398228814365350773481316723215396576130134946237885775418354287220022562750720406295643659890855995601455940819937940120735594755547732166793293106813510974207086403383248374104818210885963407910908444065857624394535631884411950073314000087976650524948175959305347380889302175179106835879668096657186528697984)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6155220518465949107288049475192691308203084482441715488483,140403185628,38944762046103104066176506045405153,149533595628,337644439194159096572332202881644894189,311059879228909325849004238567654430711,6155247475498274266459650012608509551864311281203487545338,62273582133027437896657654226822335763622490442508419440678911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 618553817540064712099921667267436294927252949707233208649560533753351379999235999781804930551070319236713044383621332514742155476387357476157982761089151442286010391515399334112309608802628981312643724002820862003806654229075778486444807436656691400607414823629414503399923507792707377104444932589414377556628766521378975276949242315071059717905637186289947130505521629785172654402725686466913319302969463536020261679518567953163971567672133188653153201777537582932637631476269299757191307478471940117466475250159317415731993133003667418573730080673217189157436987990739905163529288561864414835540755909120930945802426133855206003655580854331675745607000601482063445832127817336064939445818488091106721407592696900894398710878277152657034252864449678641462991360317797870868266734352810734380443372479614887614779618415828142522179878780554903146067316008220388665149141979789210147817063192680547656379984917667254403603999438626430222637783866062843312341213573046505405542871994205059786314573125691941779583980051387132256829291271802867960484411279548624887422042629638574054514458365607780615081144706784545658392190051329462516199359975310915944221436053436299836153283640595676995579111576757008829066419327462375744817971181204057042914697598546525097833042941920497836488139961050611222117638646055377100152293176414771584239840237370767882324071146571416138266144430845515003557242903812791685113362313693544566891590367019114124165763544301021580722361011741357577199993501021350454622809201028120301509795124572694729236901325881168590991209580473138858587387516078861972139731042920219607721954404639753928005018842580410871735490835806882117234640590953764267191451706562877917801228163922998630144691502909299194564685864189058706597464448881302511908357310788124091210161435518491622755346691233192909200496642286565221872763814506304003843200609329203353611203409962855021600001420566675094224469611234599626780123504501677109511257567749017323914558393988005598298334360966700443205385777328525431861574695115436483686096396250631918805818955830155382473527700670545288006181624060294856035875731422677845998960624773777608126662999830391271088124226054084702471206039716496416598252720901396380557300682306235548948920377149881948076263535570648503516943437300445782469001348809491147620462652542410886967604215176076056719203655010984384268218152685704532273767419637309469030073319817799912808283584525470262621981883349830553417816981567480529861817134148390925427894918701103197050902301798232783795499793028286336876019081294542802365379969928766941025624770000241089053270812795755693723900254319174226565775636050120414959455916076783285269850614298568833526657409782310594594712883504078492536401717915551317457623358460405867133583807379229469538929633816787724325232088)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [50421972644017875721115998077752197862839499310362809231054933,6155220513350604151859723189802404639869055147187414079576,29857420382214482455262158650775642,34887794776707811614253449079101589,50423566460334656907620498712448208360173287360093743929727223,28052081021619828406690251075606156472773231251354491657816212616060705176,25962752089563983807211123655055770,4952060006904763897976056322459,3961659608259324773984574609823,42594189297145527381072347183258017,35374632025900666463176820036082083,2504646385162247045344412018594736892189094,4001278522268382470111868066215,249914984625687903935524994637622909353,4912455596463820795857493039530,244587769029903480873579303445681707437,29856974723800339286011030179060142,212692057454238801643915383324452231600,45191130075743243011988127459416497,329669314529127012267078770800868202930,44542568424457712653901311507503540,38944613459447729001544549563111863,40242836246231324181125711494945209,212692057454248473050364196373801212347,41945152189828673927506035142105534,416363076617914997764791393537212502624982666956253239169484691903,4555904682500627811459051952576,30830976061325863755319076650916291,37321971173552990790660860997409220,2693952182760441666778899552711,40242687689799242288995239051303370,30506011848044368562085525836175819,4199313873395037688543783950798,44542092968426389558421815418264016,37322020676646714446683558369597906,1376997623410690678515672364753467167166164705389058517,305741587804222453912633502745214982615,8921354423558972639495860784577564624485456346,28558900526089675608296528441285085,30506011848043777671793419247851998,2373977959347879584934389398718513078213089,233954513109726621992815307437795219938,26611551472501694331934218119289315,4476666848432088471460024293860,1383005856507937219655295756560047774142849795557300711,204715715824799277322554708348766394856,249905249059177049409469909313231002090,5031294213457524220588436396523,3486193907448872446047302982124,43649904659370430398951157337266669,10170294181257344014546427426978271518142339570,33833218411203021913760687714834931,46824574899580458432181784957446960892412802834562319823621493549668342262,265862475865002157194043504385235360248,289791419692923541869961864077247126010,281815158995077412869076046160164297211,30506011848043778158188776342067710,265862475864986437616253344265487555071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7377552436026664033753855470941321282786389852663612874438046496971785706694548697720750125670295979314246128369087871720560544335377852257259568326047837400289822063273071723664605913725831171113535272033492055028577338992710437986270660181080925839122172335917773367773754613506655521960462919214187525414805899840070081271138348874049571091369369313143115202227007338285371297407954842961044535313179964585493227568645506468195957981794142301347186191763589567700833230872111558819036365162940411540435098199230732304294294434158713893980416953836810116946854344727178989791043849243357634979951597542512578662247828783334256551506735180525244273095636410937908394468378512403252037042346097767369427621356018737834302646922247201913502915460322199311331590041956848852786903045846414988997081000043339107563447947122457215309557046099536114528435157342975239034956490076322180558748811655454730317307790643421912293760777912032824944398856035370467181657031302924580283853162486362070090743431395834187306307414702852132673482196515929760650903915131366471102539465658215501682269399863122630640139420383295219300234728922503795382160593617405530364270747072419899173040442477172166167429491534882707647614694583543430045146817540641755556726967380349181104652476365255948035827031827507753509453620144243488554149957549362820821437397420096082775868178967027663230972266309264897005977978749259179041799689310140889167468134663366417576898598193664807886494659216183858961493247802799425468855574321310263935656654051488408872426396104398589431260340095649839950716146859076833208891630990090402834766038728011092300587456875832798194059644579154462905918853621838140472326957483790614314912567519849688626278254714640804935023756730916751680563361354804276371327056668105730908986972929520480803292538561333328100537900512987030400323116454011379088086687938583385735946284205450317716657846387173715655315481244917160414751193563400210244643523990855600735054346398858339295760649945174600836066281765413632175029366969902365974317920718373210548578288326893590257960956627855647322003699249992431201487595993777812434172123320022650413824009070588700447996344253606860475553363570829472514885193331174358487845045709730318695947179141074451893451739268185954321101358680820956603191684698571752874469808952708972390600673234224539906764729120900099701927290759163360615834028192586901528624616731072210001935589487269526711958422781552645437498752637814554671880645111015803250188568087133367433006823449742610664523731015129320518073715627428380677507234356737737301215737457764484690157049347559741151879901521223797720416323128471251549699433155507610899237861433277364108186508875271380589265613686092372888681659340821163375831324438382189210269817744529976440086451373418986293024465409828846178453953404131727090369780410305333708621595576541165200445915447998684977603683126289542810279815395097102512107817969847612372261153283244915370554136702076950817163845044)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4199373112531194322840518400515,44461201043516497215909047388707337,44785719597174923942692203409283594,45110475893359959425771834543512077,45434994447018386152554990564088334,138791328271,138790017552,138791983633,138793687570,139867363859,139865790996,145236924950,145238628887,145238759960,145239284249,145239808538,43893055861109536104855503377111579,43893293574614250444038524352698908,146310601245,146312370718,44217574414767962831638659397687839,140940450336,142011308577,142013143586,142013340195,142013405732,142014454309,143087671846,143087147559,143086885416,143085050409,143086754346,143087016491,143087278636,144159971885,144160365102,147384998447,147386047024,147385915953,147387488818,147384343092,147385522741,148457953846,148461099575,148458740280,148459788857,148459919931,44866611522084816285204971438840380,44867086978116139380684467528079933,149531695678,149534317119,149533399616,150607010369,150605437506,150606223939,150605961796,45515648629401669738771283479992902,45515886342906384077954304455580231,44542112777886345611356556604086856,159523262527675440884594720916302338633,130279922101853633253984182421229279818,43893095480028267547037878207060555,44461379309302662587322272380754508,45110416416619516040888584421907022,44867027501375695995801217406474832,45516064608692549449367529447627345,156864157677295512735930502871948925522,156867078403699560462169804471293450835,159526507950930367488157768059916393044,156864482255270293048355539223127792213,162185288936490540856786329507153975895,37192095212952838642264,34401264526974030852492955592596057,25963197756440607443559670334102106,4001278525810229396459773074011,4021087984585618644093417134684,26286993318058866233089087030532701,4001239836642154801978277468766,37159692081219635016118158491753055,309729758638744421959111174731772566112,5031294213900534324130001361505,30830976061325863755319075576126050,4555910727129671834804542806627,3169281252668908119266956417636,3169281252668872081673844431461,4437086614293784211702045219430,4437010451524426632295009491559,4437086614293820249297304689256,30830500683885788332523516058835561,3486193907448908483642562452074,3723878398533908730527935634027,3723878398533872701730916670060,3723878398533908756916214700653,5070913132336810622118589897326,5070913132336882697304813869679,5070913132336882697309108836976,4952064843050818288247934425713,3723869935610413541557664488050,3763492480381300689683561192051,3723878398533908756920510716532,3486156430305742534773857852021,3486193907448908483642564024950,3486193907448908474844321946231,3644650234838872628229737814648,2674044787859293618926168251002,3327698894432680633322242054779,4753961791930654664802058639996,4753999269073784576075503770237,3327718239459457803828834081406,4516285764802221305012859181695,4516285765982939033117443496576,4516285765982939033116906625665,4912455596463784758257938602626,3941850147122770305940413684355,3307908780684068547398021356164,3307908780684086572792720857733,4991683760158784831759117458054,4991683760158820860556136422023,4952064842608042356492755147400,4357848780225334956892925729417,3723878398533908756920509667978,3248480404358026903089242708619,3248480404358026903088705837708,3446574989898129970780940671629,4714380351965818014969986161294,5031297842006212819711761980047,4991675297235325671585865276048,3565412399737351657696087251603,4516285765982812925730270485140,4516285765982939033117445462677,4575694797429831507103957064342,4575714142308998702820923480727,4516266421989107470946063882904,3565402728330794740662689602201,3288099321908733349558586055322,3288099321908679299764377229979,4555904681762703998716461062813,4555904683533645479585176230558,3565412400770423369019350588063,4753999269073820613670764812960,4753999269073820613670763240097,4575714142308998702819847903906,4575714142308980677426222144163,4753999269073820613668615756452,4199315081582879438439014734501,4199373110022220940639400630950,4199373111202938668743985863335,4912455596463820795851050588840,4912437462133768681051288771241,4120096588261364548656664418986,4120135278462438790265752263339,4833217762395335503453115128492,4734189810298395324043813132975,3565412400770423373417397099184,4120135278462438794663798774449,4437086614293820240499064183474,4437086614293820249297305213619,4437086614293820249295157205684,3169281252668908119269104425653,3644650234838908665829293300406,3644650234838908665829292251831,3307908780684086572792722692792,4555904683533591429792578017977,4555904683533645479586786843322,3248461060364195340917863094972,3248480404357900795702069697213,3486192702064917763363886340799,34400878289681773813847194585012929,3486193907448908468247252179650,281816538684205374286563181400411249347,40242687689799242252902669551704772,34400789156790314666822143133883079,29856974723800339267996631669578440,305742966938750860027394045238614334153,305740695368295163999969028906449017546,25962722379003041012127721604520651,25962722369331634563314672255539916,4555904684271605314527447882445,40242836246231324739633639013784270,4199373111055364716153771662031,37321971167507623768632019378084560,3307908778618033211142551575249,41216391921713714539212265485671122,34401264525766285732600836907080403,4753981135186490356633856154324,30506011848043778176238358955203285,28558900489821458225922484426283734,28558900523671823896985485186177752,30506001937269170889557269914819289,30506011840789484866328297576569563,10170375857001016433112958637201111468789570268,181245115454917082018488752111769658049384592710365,168823957093254055133703095283208956804547094125278,265862475865004575045682733644121643744,30506011848043777960030392737831651,30506011848043777960030395153750756,26611551472501989533895802172480229,26611551472501989515868194491079398,3308016377443467717803225062127,34401274451047560024702330778983152,30506011848043778176203183173147377,29856826167367962083711648692476659,38944454997077481061004461380475636,36997412994932974555177245632371445,38944771949623418457329287430150902,1484759992229295328477018051158059450253077572833778423,265862394982955378107340423002442963704,3486306342124979222029353884410,30506011845625926320801142173080315,5715906952547434468877138165750547525143713307241195075522993219803905,372202987712335879953086845153663130372,3308021213146746178520291154697,36347989610424589072672802137447178,30830976061325863755319075576912652,343615741612568160409747186292697930510,29856974738307892383680701829520144,359572481838628352907392330193072397075,652578758447842455131147922185238707189061875959175957,108679582387246384565439311781967595399858722047480149096110873,364226159017851684748678645383053286171,265862395022569459069324686621476657949,265862395022569459364706811967606889246,30506011840787713996911619969030943,281815159004983350887388327426060098336,37321812696675042520708286523022116,6155202574516585540812355049533258839207030161288077089575,36997244631460116396829827500612392,4516285767311230720409044392746,37321812696675042628810070742702892,11770942771933746296432997688884831961569813430539111537457,8921354423558972639501905561303633555563846450,244591987919657472651178308204752182067,38944762012251852933385782236814132,2308634438761130556122412227288299329329976,212690516020836410021178806148493482812,36348613544293942248382821322201918,38944762012252443301271329315494719,19983776343617473274592404213491803012799568707,26611719851690145441419647567272772,1341079759840499971006083916684386130050996685400185669,36348613544294680244246560344677190,19983809010724697684683687476414479662195317577,30506011848043777960030392469330763,36348613544294975356125141701794637,2983763960869636727382828469297625650797390,40242836246231324721562065900444497,28558900526089675608276736693771091,3961659608259324773984574413652,364889393821759551409513062005471812437,364228999129663235844817212244012669783,36348613544293942338457013966609241,372864761796469046646935904367153879899,253903155390880393487528392235268414300,25962752094399687139712835882326878,2341280274929994897358997897899396608465759,265862394982955378107502585576793054048,25962752021863695313050305719442275,212686865177187307444816908431369083749,1287211731689061386546065902521368541196404962178276198,372864193641412136543087978864293026664,40891873368057206489985562741316457,265862475865002155865607695309296114538,4516285765982921018718397143916,32453885830526723783090145503746926,41216391921715633288841700593539952,37322139533397595678552304642300787,34401432944849288871359028661459829,37159860451945310204367207345003383,83315719020552326620130710813994578776920349580153,367547281658272473051472750623171648379,28558900523671823897003079251270524,366885183194205914126007423695959202686,10259508055075054223774977960131115539600350080,328339924264165373349307915616139025282,38944732330706457938591391767600003,36997581374121130480728698708564868,372204042546194121397460360335843203975,32453905642403350847595833979313032,372203474559489802933572223882201471882,28558900526093807769038834514271117,4991680133381362016668612303759,265862476172013705378482625205320031120,37322139518890485843187749662104466,285800814810803691075644055784470813587,697740538412041342737865508043368125121372188856537338421071944598,34401264547527393225536329593559959,760351718247268165943884143597198641797395445489179546,36997412994932236667391094057835420,29856974723800339790418585684843422,36997412994933269703086823031708575,5031294214637899650934769097633,40891873368057206490011954241608610,9991920877468806445495314853865972891526994851,3486308759976618446887509302180,4991683760158820886940388957094,37321971167507623768772758745553831,32778473660467661069167947305032616,2989173914187923590340669918695144439782313,2918332036073958453217871385927123748330410,882052314252975424582828020148779294509646996584400318874365533101,13462805794583781433799638693745989149105014194061873617838,3248592836820578435619356941231,36348613616830967308897256181636017,36348613616830967416983647238527923,30506011845625926573037906215738293,38944762046103104048166506657520567,36348613544294680244259755021212600,41216391921714895419063365491628985,5467043063247482092334092000186,36997412993724048735567014504176572,30506011848043777833923005833190333,28558900489820572764194761377586110,4555925234239507208155616025536,4516285765835455165716335205314,30506011840789484884347094132562883,41216391921713714629284258033081284,41216391921714895220887385137388486,212690516020836418285482280756957944775,36348613544294532688325962169228233,2439425823195878592472441344927449115696077,29856974723800339772406387004840910,40242836246231619437187652528806864,4199393671353677495840956226514,337644682622688423272516633379289799635,91720022577360308410196505783194714684869587344342,4912455596463820727671933410264,40242836246230734317731287641005018,38944762012251852897356984680979419,40242836246231324307301269463538652,253903155380974455616898176337311636445,40242806545342526317200218160274400,40242836260739172444787531461336033,3723877189607836898926196956130,3724019842854803642141376256995,38944762012252443247225932884712420,3248480404358008888690196356070,88431287059663199562113333663126607758584455470055,652583508372738039732870895018889753183289364921818089,156864157617870762744337563727712852970,19148842992262549350840910433328108,138253991962742876746046859520825105390,85507971509219776392542182685097958881253405596655,2337505251030925999026462628850,3486192698523052831418128276468,28558890586300848794961913619979253,289791500574969112473386972039515610102,364226158998034972713555643951269649400,180791640716103037802978328794078911482,615378959296248039395662845,252563623901301425182015823323668028414,186104252313359598467265745456709508095]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 440946222178936113871564755318135945596936382637771562090437603172494687613039459572178056584842712804805586096748991384484603806437236761427979219672734665526471966023346683943528207925194916218983288338734469405232619196660126658353235715102921892589697858035747278707960025765078645235760250458667108576244446863109423867966450507971588016244396779348521405072227209096762129473019181759533395496635870572604608364138838393855413781967128532298936852124655129507090332185017887576431612878866644549410243665843715764238320685219726739717165102544365056392658143963188217832931672207502618717624467300219315662994465735367259416998961143689587180650918679562663165080525618890948581267264810982434013768380231761505061681435723067248723991736826184609407157107741417542976072481798752778741099582044849760082425487221234612601426286486851149209200461780871330346178301469314088253651827580484907561770192375732195504387591365015189727098982687400876402857722335043597858926885192748180830022874683259716987794741829951587400447531968278331991343179958233773413651536966627373263090986319348321477680824480374788243973140225352071046731881024573984546884274439174947761642534799401629747987228557833420528978561105171657074298238800113589920029162463506251315420734335341879521282640700005652676633423083713768975118094324682759043839946433308807850913990891895093508780245742305525993235394476552192021057807106160580640911523850535881400398179423284137314819514522541872636499623471234664539580908498009049378073659144655222687293465264446984110384056942221221952476944296915813553498536625904422188548624730705519890919374291502018205999403328834512662596248070483154910872320453707856380893717088811410621995659591275876852086723780511890502354378877450411697205888491085871649944157203778652983314430658705978568417457775960129639406748663557134768172368320496388002256015639182663335286844583810723811853838770681545573664099814977613956112373153240379482790023437636717831440366664282084031601629829276528105304932906502819327477575470083545009089714022731426206401146828663229784007719442896623805040266293076505331742732461826403840283013259946145471044282936382657365990554060434820717134095878719555980131026568196577927665065881088785602966647273666264353179601239317126455447200642536916769276304037587429996716689396580389607090388585362841416242471928402190272862029742393392738185135144759076783924223117488255871710815495807832980576456337190444690731684880096206586547088172957201686371609113464325061037616355135904604854660044777221081377942735739257926836679977127698077956448320530453845543421305780229412057184805592846282490518974410883618324367951325249269324072782344499555842587839337616032487084608118110050943193387875159754344556025356724345126550320497016143821447320780411521688604300362154307371836861237448104147593938159672992259159106045304719687123606008603285246442525354505782564919997468115248089430518573045680226367213189230980470982098785819157405010294667642431270516985501078290047111071140035792622895872214499749501970290831922075787128173725952187108032364185942322907140193135253989598292768996977333842650853019927542911007260882058151152215003295530769178173829658395208627622195481765426562340383808028863621563419215248309909813906270275219142335346816929459739930602738818340234464506381125787257467581033826872082547699242794846942340454118969240902893463572389595902534473543411794263124972328000779532753526138595105276823325689669618317139116259374161941984758040425048930385637905129691096520138635495479474859424127453010053332457114167318837029426613376495270114096435049563736302550573606566298998981351778103176149221274020351252916116661815740601384532394644396816346299021079984564821010965045531653275155029332074647940803573938623470865183775631920955185829399069410547284869206209413353579471038981191394288656951750542092613722019139894682220191507263906804276853066062776838187541022054972613823989240085610873604907711605398656636391813323190517266824063131014460544876380180487580414738536460640355717822219075133135328820445524027266389408432224003822830619371626392150274987502857033319770918257128255929919212894834237906359166828531394577591519751221887064998315539113925876774257966311116425231609460235707956404763976423781635855271427413608729043951553688084369704137578108108775973978329077673761321246678502742952116)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [337644682622696886934710375181049502723,25962128096455789640779783964761093,285803329829580036330057194135986019335,40242836260739172444772137492323338,289786957275600186021736869247859727376,204715715923878005484186006542571314200,3644650234838908665820970753050,265862394982954168886535065768265522203,36997502145959059028320866741263396,157129178440825475785569305188822543174088672091174,40242687689799242252957645939317800,30506011840789780536655439535545385,30506011845625926573000522282572842,22717804196362452921557696723033133,30506011845625926572996116450417711,30506011845625926320801133582130227,29856974738307892383735677410909237,4199335634355046747838459714615,22717804237470210811408946257206329,22717804197571378741176723944250426,34400789148327833857451142240508989,3723877189608053087101741964351,32859425036723027394228198677519424,77468240349793795035906864519609954055926531595329,3723869935610413561348873788488,1287211730306186514487164314473547623599994741242371152,186104252313358385261837534522327178322,11240925983341441521007394059237973753093758039,34401432907372293315395946845314140,3723878398533908730527935536222,30506011848043778176200975827377247,206045106139284562441307294615890336870,25962752089563983933305310782463079,40242836246231619959664587495087211,22717804197571231167219736221326446,37321961263987309521768161523145840,26611551472501694331934220267068529,32453885800303577860326058170489973,289786957275600183955413381805773593721,41216391921714895004714603023604859,1524566032273753859441949344028638220688512,4437086614293820233901189405827,180789044280397931634582743388680100997,40242836246230733993472114470329480,22717804256813466701143979221195913,25962752079892577412450068075027594,25962752096817538760938691644267660,36348583891762914624417102766185616,4555904683533627465186666749074,305742318060122840006759277675078360212,36997412994933269685059215350307992,364226159017851685929270266100464589978,212690516010925636152086164764332399772,37322020685109933053746711951350944,20852535692034681337991861233949862,3307908780684068547398826663080,30830520495764333570149508827225260,281815159004973679185611375051235826861,30505942510100884899502292956060848,212690515951494842859830994535776787633,6204293319849893417429793817512894948761965077322581777588,10691527065739337668168565762784531091430911583821645487287,34400878286055291574972672421108922,227315350279731086245170045999448267966,50423787271391377138778426079590565650425276027546570787495103,610537204314592907639758019,28558900489821015504066916299676869,170161630516349590461506159492251131081,4912455596463262281318677257418,2693930422095688636439908981965,63606787785857039965396,25962752021862366931282220647488728,4437082995780556760637812776154,22717804196366732980586534314548443,186104252313359598467265745455904562398,36347989616469661018706706166717663,29857420400348812579478538015907040,30506011848043777960030392468413665,28558900526089675608296528709917922,22068687851210498055109441380162789,3723877190198438969444136557798,30506011845625926320768148233297127,1137511577891686624730932940520992638815472457087589608,30506011840789485172573072236780785,22124778662765006216658684368959953019809996021,40891873363218994166107038874836214,38944762012252443193167342312889592,34401264547528721481181629229079801,3723877189607710771739761483008,40242806535669791036232736749165828,36348613544294975410161736666750214,107672401642208914668847549764440535324932992090149148984909068,3486306342124979222029355457807,28558890615315806281448172446293264,28558900526089675536219128696708369,3724019843740301400874963180818,10691898216637765716295054302722819947180240074889847479573,3486192702655213573723934170392,28558900526093217473210867515956505,87588520700018228645914334544618897518685104353560840748440858,34400957517844730800042557158235419,36997413005813749779671864846851360,4912455596463658604682418625825,40242687687381390667784777257950498,212690516020814649356425727430185983267,285803329681024812730722144474942053668,34401353716686922271041619294887205,40242806535669791468595893700566313,30506011840787713996911622384950570,30506011848043777960028201499237675,265862394982954168886372903193915432236,4912451970867007538901256019247,265865153450081387399248813215248293170,265862475835275876673440246468148993332,11062503686205093260427672151650747025093369141,22717804256813319127191388202573110,4912451970867007552095396339001,3723874771756197643273661881660,29208918073457376189238369511021886,212690516010915964745421159140854603071,30506001937267399713869420776037696,5934511243279688930608498002691206814091846508622924848449,281815158925743098229357965640493079879,22717804256813466863251574231768392,34401264547527393171484336630308170,34401264547527393315608322141363531,25962762000337853134059480454012236,3486193907448872446047034547534,30506011848043777960030401059364175,3248491284690277327364642053457,38944762046103104066176495039061331,29856974723800339772459163562974548,366884615009415469799334813713528626518,2814900154965600207172963535608499517070682,1005799587227802531683960924766967008064160680210865503,2814896166956965548166833973446692259831136,37321971167507623768772767603924321,36348613616830967290882857672154467,366884615009421516494486259503613975909,36997581374121425610610668426501478,36997581374122901314107782398745960,4516285765982884989921915051370,186104251956814728838563429156238138732,4753995645838190642141626113391,37321971152999628327417926403071344,303082807254484881893733984622384094577,4536115777825355249546074103154,37159692092101738334143883918810484,37808808427581106196180563319692661,19148456740462739592814643741039990,21905774902143333542426947486850423,32291636405231357677767748917239160,36672854840491326993900825301065081,4912437462133696564074226687355,37321862227575093261714969347923324,3169277632975053047279622987133,4199373111055454801342875606398,3644632100508784434046025899391,29856964834787578100638502636526976,4437086614293694133112160034177,25963197755239945819331059543711106,4437010451524300507314308259203,4437086614293658086721343987076,3644646608061449813135206030725,3169280050826692261144004304263,29856974723800339772404187175361928,4437082994599965161911707770249,22717804197571378741176724213046666,22717804197571378561028340802919819,22717804158882210558498054978411916,3723877189608053087104158899597,41216362206318249093302270859582862,3723877189607836879129082043792,32453915507237153225034192329907601,30994037522091017821621812698258834,32453905642403350847595833983245715,36348613544293942230364024766209428,5358043881839388128300522249621,5437269626206829298261298421142,4991680133381109799695511461271,10437984803371554735417746909729934941390216600,34401264537855839076652308011031961,29856905399158139304706844298485146,37322139526144040796913117822328219,2693952182761000181303219723676,29856974723800339772406387004841373,3723874771756197669658719722911,3723877189607836898917606006176,3723877190198438934259764469153,3723877190198438927662693784994,29856905399158139809178172284902820,34401432944849288853340232105467301,3723869935315211555790528486822,28558900526089675536219141582101927,265862475855098636879760462186579238312,2439425823195492343089745482477069460217257,19798008903380192975681924988673450,19473054507772880967357754018110891,15903310803448929840574241018224044,10170375857000772766899147050320579241259408813,10259578839124853719101545651851771107510689198,30506011848043777959997407119580591,265862475855098635551324661907005349296,186104251956814728986137381745914551729,265862476172011286936547585587996532146,22124647882680307863585052748018757086106525107,79661072799406498990828966677110565560937590922676,19983776343622017019636671540078572498660531637,168093117060717445231679977085205206027005300153782,168093117077052328071880808247320090990790454648247,201698645310836109598556115135171973215076668251576,20608393199860114152063366123438593359930072505,181245116238927652401969836634248923741556356685242,163706025371154781616953599482190788302644208737723,13266550584380662178397688712712924400904820987909940813244,157130338340949876287351654427621723573700173143486,760351718247338957970025179200175754913277249067785663,1643327064997196478836894500729042973174178612033199552,154937015416500935859068806712253161830527730720194,13756302622016330773350780332153775620204559397657137126851,107672401642208914133645998553317784974322143137744179550035400,64492231501395098443211,62721344070318981488076,26773830569670458164952863059582413,3644641772358171295239509679566,5546251880586926886283386461647,4199335635830786269336103493072,751366040181198361233567988748171905341772066311478737,110286520431518895649034228607515610245922055599810004455628242,20518863549987832881742584932883440613787704787,175400715648140702845088484126985906218379005828564,85173405567876140470930848149825240306337795704471126102613461,2047372673828326108799360798565742073093590,9220415168011133331587469989701440507932831157559008796119,4753999269073820613670762749401,305741587804222443877532664640368647642,37159692092102476203906832300875227,212690516010896621932307325074059075036,303084186705935610504135723500771122654,1487682986315739757719969397078522677585786827585461729,2945621759474235434965819964046242109562338,28558900509164714061631926932872675,29856964820280024984954437039988197,36348613582981044467807019990556134,233960678972185925649948087064680046056,175756099038706970274947645769700761670906320362989,265865153430275555696502343447651556847,30506011840789337598651277476896241,108679582387248942639363106292808206479808244286160801813339637,5031294213900246060768500817399,22433420661209552231928,37340191655671083146745,38944762041269762133106604014312954,38944613459447138651717396495080956,40242836246231324613532849448197630,244591987919657472651088181227227225599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 464778198072332952181293173428405551233352890347969840452791688039927495516642534671987739480063741754887498053619143289486933187755790413841270276992813952677512485757598872463125950134868038410523711464925137188523292861166739376468079221944594935970498335772187726574100630325319800986548420387491689533721635421501454474073713632106325030244606174543738763239759884055128906881660481046845023241487251259841192074933015705045947768086864228805404836862258971995703324464765441183035249363341812168191248855903445608138371198180007378933387698848752787933113390448446995316945937721673553562819357926227495324176527084262586135296014679877215621399252474655851727362348476118629385096683046875136309738562717505315937019650000329891791846165921574830618828281821835460099333570235465128381629010800044264761738638251757063879261660019250720921843209492863418804279402313419660621162144598109211425320331303178364561105059389129208553007329042729198224295789773712195491838952200306494071336448296630518741018974621383037759353815010761801546889937942902199030557847227157946962687825674816582622067538709850269916650433369088272289353230293754862764435820420413595547508661921695022820785949604034029454850320518115420744489876746569468315866940330699361608528790660494765282244144904033135126903442853870064091885882053168518514210008345920689650070068314167187956636074912920492907074259796642393297077912643772270507437394235133116212295238050520714343974051263366215811242219944599685108862282917095446562469741182443920405284086808535650050708142270749930138788048359010996834959780648342004084794901476641716573080479295507507587119326744692134698916188657276033266168945614617965599184061246113695130475017144838476026888576889258099907083258100476495922797917677591644450316010454588646297874698013868066273480517302786433880932715014505605029709259794242363719511325969843965976101365217648967208373553539108423805837289109745223994742500274648228304049019552272798903135553846684045570143186174869126433132026361640783399190893173479395487402506445173772994425639095271594970877611610936146860749394592226442745703415992306945602801038965025535280674910467357294385715767459507053804412582896660736271935696407958937440706675511802632265787585347782553651676036593936992262797918700212291762825432160389408765035329995093609182895493163854990730972634588043019854560298848377252348683618714923267722481925561586895750526466210452991905571006014782678857589416872479503456482364047791478796471846107364611941973877022525020697152107217527200215490921155739882775746347794838085800036955019562879049949256395870413797588305911529655994896739254660417974190717819081680231131644108858362461611946831332013442553612380252680421561452575048315211187227551787456992570277155349053454345926849631624684821927102881893943925101425964111279840663765147719743038837891928337434482925896668348880452538071221485405728086305507200361018250953026336177801681890251613067345609954939391714399975030357796054939706631987881302311838434048556490852288744765532096128427247883815615403814303829433883548620386253510689728235955976433710102266455240997403993903657745431877411440236871194081604313570402294420987478954641326007720684826648589147171880354207431080995314150916170031465351447676175706433297362109924829129446941860702660806470367166970675157988670766256475399995585472381077805496466663637603252452431028145613170319088406811889434449656985655358142329833759623287004988585322958366283599484742303570665656363369442094489227483274586246029425619125837480654687055345786417152452030418152441280977663797162290166573230052397044638327528320918597730381976531773915861570227000863867070992160310958328676262668865746823867492464279265719916789762128446681241571997657548688600782603161010766361158342337406384763835698511744364839491683394134343309547477560623198675649215867201295916773782408062566148269871725751926394999030863410617167811193265726228729794458830427806431986474091156323901604351254515171072092848591190759562345607858473927568000013)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [35569376273392911097344,101210693123,36997581365657911747542756737949189,30506011848043777960028198278012422,3179184781248341409571515670024,337644682622694464507413823329137171980,25962682755250377395092883033857549,30846685390612606852622,31436873228929464901135,359572319579343058409386526011871043089,265862475865004571503547563730488794642,25532906195880575082003,82955771412,31436801030597938617877,319035490642062546810317863971134742038,319035490681676629395759824617163300375,30846685513757909163544,33207904797183890267673,33208120996354283118106,32617789144004418969115,37340191668865222680092,33208120860014841273885,37340263730857307119134,33208120983160143584799,33207904660844448423456,35569592367010187681313,37340479798086304636450,35569087902279271030307,35569088025424573341220,33207904783989750734373,30846577304221549960742,30846577418570759249447,32322425044052719803946,32617500878443895168555,34683608285487542410796,25532834120694351109677,25533122368662688865838,34979152441463406173745,34979260527854463065650,29665913599521821662771,33798056470364287508020,40242687689799241676373721484992053,2177940749988112413645503076523699211869751,265865153113343558693827989165887200824,319035490681676628510045789747369582138,265862394725460220944642957305797254722,319035490681676628362580013708703538759,38944732330706457668276424519818824,337644682622688421649203181259380596298,303084186616800300898057299273850658379,265861907927817856972708107699985325644,41216362206313673724240839773363789,36997412993724048717539388296896078,366885183194182940403309992635133435471,265862394725460220944642825349101002320,40242836246231618824566134962495057,329669314529122175530332284175172345426,329669314529129426428918825336045149779,329668097554835391945482858590282292820,19148843016443869053687161038675541,303083537579696611559932339797715689046,1481023850501630978185743650274614725320279,45434895405768104620070319380078170,265859879686828474043067178217822985820,337644682622688419878315750183263641181,329669314529122172874001137560996912736,2548202530643225197354451471632005702721121,40242836246227044068126224663813730,319035490681676628509307166423131987557,303084186616814806974820963500683796071,2177944737672099768393121896163227806047848,2482865657495024521249288380165442782207593,233954513109760473243821999560589942378,175756099038706969950359742076466681280298733903467,2177967334548028111962961260883252571905644,41216362200270815513598770016788077,319034273459790959834652666715211144814,38944692706953794195363376463978095,36997412994931203487450418257698416,319035490681695972651595413098894827121,30506011840787713942824443169250931,337644682622688423272246417401647570549,908408510449643334136139104302980209035766980789348142884040842870,28558900523675365833977211120033402,36348613582981044305644446177336955,34401264526974473574346326309707389,30506001937268728167679700815879806,180786691213895330036846605238414876288,4437010450491282843585693621889,4516285767311230720409042427522,30506011848043778176238361639624324,329668097495384043224927410525336870533,40242806535669791468595893162778246,30830500683885788332490530710003335,4516285765540217175348414258825,30830500683885788332508126117273228,1643327064997196478837300178636513390580005619718790797,1679315081002562307824812103582990405010644909242818190,3169272794910591327533938548368,941986672533550384683859233555935297904275,33752148201164298551842643976756885,329668097554835392978500526735466339992,36997412991305459208547197675347609,359572319579349105842389698361596419738,40242687687381390649757184340434588,1287202231928277182200142455520274339261030427176410783,329669314529122168299154502512848510625,329669314529122171988503317254758833826,4912451969686127687807693790884,4516285765835365080527230213798,303082807244581361578370069700687797927,36348465030176330060011458282921641,30506011848043777960028193713594026,36997413005813306805456352475455147,40242806535669791468611287131791020,32454083870705731396463146419363502,41945825643711251258917244348604079,25962722369331634455210688206872240,28558890586299815633187393902517941,2177940749988112413645503184742046965014199,329669314529127012267078777379412876984,94768701113,212690516010915964745403122748622675642,265863855375867962913309200400767262395,40891873363220765341770689898258108,25962742118342052648240021454495422,41216362206315444395499133776535232,38944762012251852897356972601286337,36348613582981044431769426878963394,22717804271320428962566938030251715,359572319579343057671498748664979496644,108680367075860835000281059097808230744737917873310405797453510,28558870808275177769400370908372679,757360023860510168089579859809052980194415648904421064,22168203984436225330360084765732438194275327693,35569520300643413925582,73348596419527750459087,156867321842132405853503949265734344401,291385510537071221578342098,8029210258143395572575752797456063657709018838,17850580627670784019371763130015447,2337482280554747354984036802264,2337496788550026446072191753945,2337496787664582730534133276378,2337496788550134532463248645851,168164624139949414139414454985749536476,18256337764510870621719917417307869,2337502833917084354158994759390,2387005926754846318955273494239,2337488326069397230059025702624,19148773691793109657040775889395425,17841908446491373811461320263638828207747636962,20607184515562203670063239972426806653237173987,175400535984487510605502791084166538251583221243620,17850580620416196084015860346887909,2505848170378668872755913006822,20528027062451702244878707438755559,20527908220208668718135265504894696,20527967641331439860103998721335017,167352464700290156594965065758757436942865790508778,162849010419214244934315483090580512491,19067644053388833872621995821735660,2337496788402452493482515341037,167352598515650383520173945803895060270851409157870,19554421889920217617165332783931119,19148773691802555110586853605613296,319035490404370806155329124538576903925,38944762012252443229207136328720119,4753999269073784576075501641464,4922313169478949761892550811386,19148773691795766096273781121720060,1225153446653109083088467193679293788561152,1023690334131977337424957654909690617372420,1776421209382041798447043755141825720462346345754848291152797122100346117231210256023551581964,13658306728175888440451684103284810846951407529731690176269,41216362177296502214026830560206606,1520660311892185421788682554043998296819376446612545295,102049786022059234541301374964499984035352362580018957380067088,18256278336133659118347871094152978,120541454099,136925088326930760595301629074065334037,17850580627667980114272559278169882,146231956214627402597357637595424202524,337644682622659405658518898293504319261,24487535954191061404309993504554132376763604767,5546274849882225553863759470368,19473212919364259627055729905278754,1393942807270115928941530403698914733170468,29938936276056856999527197572898599,159524560245330698737975467878552215337,204715716399240939482502881900325642027,1505488639208435419909559263024,141579658566155506728154078925544955698,11196291815866810011953496488812623233258987315,30506011848044368562120718799249204,30506011845625926320794541882056502,40891873368057206688117553503117112,30506011848043777960028201499139898,24989711411647997950219589423767357,232516745824882298066689752075368220799598740882535889214082560475758443732801,24799746386970490128291493560947738359871676226,5934511243279689001405841217820642045796183792581303967555,29856945022911246256150563133103940,30506011840787713978833449515786054,1306833842785742463093503094183702638993225,1306825203371687242029502938034322971074383,1306825203371667401134376630210027724513109,30506011845625926320794536512364374,30506011848044368562083334866083671,1364963618125977752894378819125243626642436607531655001,1436881192167671346992747329034857923939188133908291421,1436883393340556099829795135647712727098348885076713313,30506011845625926320794537317670754,24978228573137909871859982460410722200188460901,20027332450028853277756528335207060507527323500,22717804256818337164043176685182829,2618967302579933246925636511798894069915502,25742082308306236189992682471636180763936399341324559649459461105719884222536148950905,281815159004983350592168292084633476986,281815159173344406336611280158658568059,93546453560112658414020752724406134436395706064773,150885228102207156482906656400770441107,11240729950785434305493298698848538184578015127,204985953417470412298690804401400174058477997105055,12332903467744760529116894865760162,93547345628035547641811796743501810342506040762277,1393964076459769102956566077935074203508647,170160007765086287672575442036093198249,159524723336574566287133852779850342345,8378019454101374057861380729322601095990248554709931307552405681559006696452967222356572591202273,181602328660822099263834232422471317837627230101481,51427706719263867153716922864432919234274342532317228342812656,186104252313358385113849235373769891825,3723877190198438932060203425780,383587359720531244686818840193955961879730350556049373346241442335736703066102,1364963618215115389502895104754598273728434377660669946,18824324472458768444230379793129468,1643327065666295073331153885651754327065492336977485821,297767842729272244008840289586045100031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8523595580545044261563638255758950608500530184394792178530099179043425379284130510185489047413761178665756866913785557367323693158917866602906200759458557602497173973138567925913753342319981386030272754092911167394569793696456698594699489566422413304513449053535079235806964487692210192229996726435035102961685666030479998404502774480284052219632291161575971203995657337344030335360532124455426272241363676623793381063257721507311866609333872404085516388180220761356346325308024088840117595989172563464454536386393638122798472300735294780967526722988605447400102361919726567240318896089624113487409962456911340036218128073837184608103575963461665343729285172539035476379151387011469148174432055728602157306664097142206751659017524475036577185551053384480542662780876618662303252169535024939142657549638580202218617408689143971537593575475414636550930099908071332634158029578724142027407294386320435583222857960677539144679760279430629761908698846393010406520780554894931121504901205640916766390540451296553079793834455374290153582293931888348514745447590350554692736598779539748004374573352721301282798364735333071112762056216211764745039414710279316123398204068312380814232037952349125641960920421455254728698617143153281638868803456277712702098463226472538662753155122922806334064154624807907712585602824562845653712643035135257336466243491122298851019823658064082056141630802830402581808542119068969800658182748310629911277727805806631977316387590603814804959771576331676912140612379770170963786462047907770770048761952753700314151070269164774397491588539652348306241607436333737016229241863186966795482884256614380724562263635957375881382195076102742853282040035635245127421041946023266182002580998965944528569693130044612407324470415401997195085991839807313436975985902028552923008338539787719620021208047534511562259177662781836593837837980543002100775785260771411504827488164569613384889241595809933944789549087990626291611304859423751516727410838624841183586979283242220650828509201152101976964612420228057509493142318033069366805758578849806912332831910940061908857780639037182136956590842890059211548120866978175880608467246314123377880569085461183679985347364254775533755250232707992811082600540319944671983933450096678726381835969290527150666651184316065448446685956975948366274339713992524632704317911828797431170577766908291025256465983692474575863637001281583528581190529536083128112943490727732752244706334212170390015749690272246072089508181885768411908031169624478368543872904560028743524524499667333361061659989287592009334732098923420951043846459645387380987483922084610829757308269879028697382666755214461651942556072066191402515820414315150146375733648273896959151689247547518893658752890598700154463441132394449489285079935277003604445995723129369060490323178766843333700962734708036265432865387488780758538846635934694228411315210098533852789033930201905292017511480852491239266174095548092061932989683696153330424269206132294052654554386255083805277770728671715627337739383851829612195491709074018271919477836722055959019565818663508890214194904424409793225426785608729121928390468543849782649920563832009235114601745245905259755129132924341484308911487261804012495123899079001230663660704121371048280166239767037873968887658422577317237507362690044426265132584310086942415241176690014464169209974122147514004092528159083754331839443157379133350397862477535155640456870184742451693072533159370063022831215081683662931453207118192127011758816532838179450497211913170303551442602759224333098088528802613471274055590142210101314593715293862803650491211922136820187718855061040717760162562912567048286861120691460686210205560611729981838701795540236389120162057368222138237407291296370365369302321397722806004324040937682616105018378226191121699357497782473679146114504470538611284528033302787066922643714365513536497189830361667772658610481097189747772380089001567791251749740046)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2297891170954439507351533887492,337644682622694465540305390667305689093,1350381346337567365352815031900777377701914,1154370727055254329263185896672870827335712,18256278336133068678422324312645666,1679244930395917617550144853392937194804968439681753126,46824574944014304617048319081681698264878885295019959809397031021622960170,1393934830847366773858646100395923018981422,1393961418003945892970163009980745885786160,282481720757956802662868950435412680755,22717804237470505995342922628997172,227991739753979235498165667515899092595048745118509945759641992372652704636986,30598932415422717992749292110842458334928297116112365390574630940215545971406023532613,1393961418003945913521901943429441855791176,11770709232742404134358914809060184441519176388636059836489,337644682622694466278175153615687753802,108680367051915592263503531128601945531216954590673278299906131,8029095918612566411823950622484069674016579673,1393962080670386801436028465437770632503388,329669314529122171988557422022938435677,11017804181856420886945881501188947169975574623,51427927413588259894050189672229028897581144516547249793769592,11419359170176684787250202821034537360231604353,175391615838862574185930956338293479766306453037187,30507170561130360645540441188245636,8118168230980306550244714316082965163620900999,5001541331993214099486094762121,13266646371565043334989264459072192851646088193401967714442,38944762012251705233330202360160395,4209259706850570723550655258765,1370956871143668409307373025279332562708721239010680975,30506011848043777617684252483952785,38944762012251409959220845788897433,156866997591025784887606959978268172445,138907110378221727830316785277156753578265706428711682768392590847723412476299871560936789218798706864,111694650957116006356741573428511924901310845115220704864346291,202063083947292425474191993834082590116234738114742,5885456407404666046749715205804387578604832071425083416761,789893615441571526540242964508696466457332862835293775785630474436,38944762012252443265240331392655557,30506001942105612037758934926008518,149555432198946084808349319839424815304,11196324492943731198000506512623504509423919305,142244109452965616149556444025493102795,17363842387075701201752398134714574,319035490681695972651577398700385345745,38944454997077333360948881503822034,1436881191097197457862408640320889276559123451069702358,2515514818518819519713472800328474950213847,42918846508552015543440615513039065,136925088158659176431033898004917035227,16308968922016738675794120237129948,22717804196366732980586530824823006,34400957528726096410430524084166879,40891873363218994148061854039777504,281812644075331435791886398849826595041,2439425818733362230287263432924218678550755,329669314529122175530638528949833539812,11196210132145984390240541375394141753431400677,1393950783611646293367418692644816489652455,5476950207682244258469408514280,1393950783611824577284814720853102765383914,1393950783611626486326790126560417566793963,1393950783611943398976847183928390371090669,112491940951231476856105836152399327685547789039798023071834350,28272963882775794486870354901501699817022191721141090642085512643942654196,319700104471595153943091194796018606330,159524722742292014902809082823841161467,338309296412583976163744493639943430397,1583442398240398504550888891588719260814452773706014977,2198832996892690588942999855364,136925250417936005644397293980973834502,6277823170604035631597923543973270124524035808443786436876,30506001937268728167673103746113805,1393942807270294192307187498458505038897423,22717804193944601282332836420133138,18256278336133068786508715369537812,30505982130228099601588704823255317,170157979098273340065056150185992364311,335650840421014144417936879519382741273,1393964076459937483353647823101156454408475,1481023850745643818839830568894928259391773,99392816817882364414091347086537147279870076920094,170161305344121271065965670033605108001,6277823168045515540440312178387181447404555369202460500259,170160737486172396063055233063922016549,1101580559825538052688241694382300786523077464767602984,2297891166231496493352251138376,281815159173344405156019659441247265099,908408510449559514822710734636619794593144952177550537298906030439,149555026204089692279617155246125064553,282479205333107109859773884090748084586,616655778060781795331177270571871387180069061646360941,42918836619539253853660532464722291,28052080944281114212593567094322604892577757546932077503589358578291548533,34401264547526212615892416237642147,14952931958899263810903073812338655990997105201621938755512579463732676330784471627331046161359291,3320217869284661518423789515975485848607549428015081850524580721339013690980671949,227086672304550631126209827620025801700915350960160471150498118524075990163920,8220472482995149183489541075986935147535139077537563811124841427581059069175375657730665799510388436504191452,14952931956412526115692167488405483961740442415494256941322693788300573237585988328110285551411681,2548182590276177104085420999468133758149090,1825311563630252338350973489699223673966591717934752803719284634016951642883216824677582873087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13518303822445789918676539907970063651331395278126289329625459455074090947995468851164902951161095835532649374355176492905117066733034728203743919536079747751185788107094363492834173936966211139607581711131028864213744622083628592137876582543243773627799848686578908141412022347072325332230977305271437045043820052911001081131172158535752343047810678653735930607705094859632537285470436281107548963510657041819346722772101027587408398587054985186299153251505425147348434652986089800979383368017881980162727812909869191735913604063541518215060520025539683267271169683995575932095327315256534554709957535187710424835802096389346801633364887243625719448488994679644160987324476525097483468077722267798076641545650339378599716028757637678394639302529699569795269537631182833833840267189188055521146289243229582104718756845941761595158083995149435215102145661364463172134977125223734718079704988575608805560389721281048422456694307085979101953834334048782775176140868172207279720911455163560516384977425032534620772869185659628406627544114918130257551857372993832804751316324411812456890759094727699023088715277376931484691923669930013560238939846732957552601725256158675861709174567321912589737566141319879719244390765526830446775415648777716351568020597648735650383070648369783597913291456328858310972423682091832985707885487216743940330106112601577451081478846980088174571813263735711256055359409842231719613819177956398841437106254081993676113523575452120235223699974468958463649408242383878084719550910357688497729170769084634396273614057418226319476577683338835714963207726798072360187956180401577676488200005625962670430952471432828880391105150482208606789749519011725502930614337833012938898089971455074527850345595705729404278851759594480682425846559887959308367230932749570769525315252430532889583444366456852163773338822517284523855410328383600923673602619857698171075504365127389087746545276359814516824783353689150238291683955472143356802395323134944842781126985397805584488693228568673959855589056971726678158943624417678760586849692697566333194808309801432477239542164996900519998752391191309778152580740146596102412598826254613611366438864909186098752212949013418338508930804433898877787341014399816393550729206973330580143492803184040985007240754832745736111921788546008835403962138756088922846162997130022721808116555396130995867547674663569953730874277428387378440240576834576454243404743991112899835911708832362026903137463752785783085542222629871522535751460699735059683579313737228043961472650477042348820568863570855275480567012491147446268658230466931631406319666270325864824820035764166839210495129255469767419321791292863966618872446309625845848678469565914732637495781886530985030708676418742605104670147274467294668447854032481663574662381315155916214380871520643599077675208015255257746384333770607612077371542453596264248287689270095303494396608490855702145731617635667324301513630883368201689928395865729396259760075337860797377667052593531655876731365392386338446064006570202460078356388401570647396531755298806442350334710521392234022210990274613465493312458259663066163666443291345765079352711127529731907878015976134172803274345785064165763512009368087438861483823824921225281770261096458277)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [167499928210140301176461889275188519452,1121690325927729050955880836353295271895582,43392427959809346441469823681061738907555108564007018457309737,14766861978683496995056808726372906,14604602701854283631665230179213867,141578441373957419221461766379475149358,5885456409963186241374436603023764488711217865519796953782,5909976343366920784433604639620148770082661948947191079616,1393946129285330945643565782755935401911013,108679582438132583644675822292987697615658353898501749229593450,13266550590592356401937965939432652092065888973091171312492,2700651025271695100944164073113641032459117,8478221253777267287612793945543721733433158727694004587659054759107080345541092667696664729985902,30505982130228099601588705628562287,11419206691770613081462167525221415474873082740,30506001937267399659799836700091255,2003697564956783609333285316249412535100281,30506001937267399713869419969815418,2613518133384937025675110008124862416659331,37930559479656249566085,37970849813664483375029323817427847,394965892550104072709193865995328665066946675791428719774448526227,4753999269073784573876480517012,28052080944281114212593567094322604892577757546932077503589358578291549078,170161630466852544761167226254355080088,170160332283670170573570779131881923482,1393946129366549720583935413966923155219363,11419206691770613081462174756345092369017316260,19983776307063703400419200503657453464948483010,1003475098084167229704507918053553624969707747625276640463870800911640995722220719435864254995085012345797,49475169100035000729167124294537113203191577417805733236778589225749160925,303281904147850557444916511773700123196699812905191174282223664820579748192526971494944783200759641408757949344882743076882326527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2157395598844677134984417490241858982557944450400019686255446854981328678934413676621307249071799543801585707854696107357923029569467983704022549674104783719750603939387000971691405858251695545787197328268672585063978395959921151774994214974079513068904390187833935713846779308521176228796638267203785824171515991753195477155689434897430551237726950822122951619182510321775050410417301384749910390372177530005829105775119967629588408836282853110815909263667097805504113928668296377270389040912015205735451030116288575250382664052141709506267658688652219267055657182796021035401865707280695207153583979534146893314812809501680592710202204044176791657528164848256496651542317820095729926977934544244006920455869901236521284027623208174414413116318234032382353690771208927589637201589432173092426043142768178364439461412587223791140990382625276448918041171668188424021334097716488156635221389942954657478025794325021827068523799881853655701403718121425748427708688855325974551549560561735236353986445169851663754705677271568365929667751458065947446495548041234688934887937380041124047201609709310650691771718950299978961227517351086764361386129694263055186644556752057882943110212435197482288494155809562932267944088723262959868711155321174914998382722337160094664708884558626557512475169787086602507175955597347370985009183879813449874310988974711518475623448457297190437753573943735823562339997158299440819426226276256385929885573060539180592890608089429020756531519644922362745861809574687972618178595541979957041074062327134507138434399377796984545918398998152016086399440316491762206081795633277432228321032232194829017497174035765609267407706678391723739529853274210440447147274603941405437747317932970641334052397247641166018732308073743462925437553085286125401801117936405504144291151775566079299945586182724688644469398181680297196143730571370327408971342041282957526070394449882517823508067213173680335517590446596825605784854839028874179867200873235766738392211665712755054323701979802572585785849448274107666168970653904104691503168742762896681402877604260461153301943765046741807109254023241388760332578694055093763535648748972853268281478612641161663228284331931769113093311150929046413802737922562690086636147423823928691017064148827673138910527532084473705071883469736812003956436071407557712833010062424410672843018463163580255737156136803829734824013966823612400533462654508824424677820922996456097508756179922599523737112529426873594552366122547183690842287778119513502031621577650591443364158328003073681490251174444264282353132915567469553833768952266002697783688526836653510727297375267716023211928429849700058384390967995729039962729979169842300606039776679725385698572353568795696440259657862606289839833497890994848067998529365526641279525507866915704386184309046563314635105897725589710555551612750184015751096388766792731155734326885200495344219551723079745984485405519424410839633464372235579821159719019825873590558464780078230004163122924324293970264)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [789892811580194621083681959264508786011695444561125577777195033632,227315350279694818322863526147483542562,319034922496894649172777626191346115626,3248480404210434936088977515564,319035490642062547843209431309303260329,1034939117892732823194921135930628889136110453554555444132057608837736159967424390988843558058,364228999129560476854984011798878463147,36347989616469513300632329734071469,1034939117892495664712679653538783135376203568927282783784346311099770873603037978428130305200,1484768762309636777781486467820033495605395628198241458,289791500822561956476607513468725765299,337644439114893452634860950338421761205,40242806535670381890522439967319222,2482855021561657932582475191222454838731960,140913745711578420824692271570599322810,46408252841306608067134711225609735357974847694014,167499928071442651478546424434592326848,11476721511386994650651217254039038646866111362757365966019,1377628529005738787540071811617385811125449,75275363532810277750387850407620771093577365464266,75275051164475180415409908894377218428793797223635,50021464246120340026734893918545456389522822193365324617327832,1372102919464150566638032043971118906254554,757359293198889037586686369117751731524623981351642348,26044654209825515002041855357002990,30506001937269171051664865461282032,3179183572912907672899575457015,10304702155319186130114507321156856,92083792000854686139650860399780453961891224003836,75275363532798978095449337441586553451559065789699,134472424053356134857178220094002069524555579827461,2003697564956704377543107698961644345926918,11240697265729331804156599170597656279598540040,1355834505812867742546922933721295384847629,3179184780067605682467221546255,11062291304141086779410232167284300590778721556,1747827161026191124114523580505920534783255,305886569966500165568832792,39025822326019093788656047695176987,11230806851218951883174861195108452367393095406658886673695,766335836255375443310293401360292633074156694531581216,1643409642070041562139093782897427920241031107037472035,30506011848043778176200983613023524,2693952183352340894953517917477,212690516020836410021160769756261557542,1305097952986920271863353293975010547155828300413773095,1236055111683270488197654453512067244205353,160191122384607943726809559158115476780,2314074303036024007701053567077950998291762,319035247173919140918604195990038226227,19554471406312863212814489019360565,19554471393010547054268487536485687,8478221253774535276088805019354650413602212582096477086983000048848992719595572894974928090146105,11196324492944136846192579546031983454449640763,8478221264221176535629781044190590584361097267600187734846955607675828136529469953290556386944317,421299991877261128153023158143499495862321292256184230043512841541,3179181154470630322318047225159,388386084032281579677873940892158556379466326490668712815772673353,2248360270018290800717692249420,990987332234241698885676247276370397242702,941986672533550431836393777442716497487185,2314074303035954681849928360645292072740180,1802608756779077113044387505494,6470803559777660307767524055521265432573955217200858037577371584406874,136926061714320151711214273861257831772,319035247015451933343945585107155920221,3308045405387804292319843394910,15578158362829563812014701462168927,14767376979867085314798589668500833,673540708157214013079632609303976355895014729143919973,20527977544850868699415266693064038,167497332071614554076065851949775332712,46606769980852931309274322062194451936825420436729763199559020,3054503475446332511607580072293350515516781,1382924742943981679972452928309496989749894935338394991,11770239292735098172728945991197003846673093949913727346041,696978714186151233517111390524636616238460,167499036239734082377448082870540707198,2177940751367316266693816665352112299320703,25962682755250377268998695906452864,10660992255356860966833104092456418556450022785,21409940550683245781172361810811812132835304835,11240670043142655615148938080450976320584164741,16815458853089688723569809985718076696085144970,12993132388686382321796384035467195151313648074104861496367805935539109847283777676685,3343374044740971997428300626020087483635296294437758431326996641359258,20121418122510461482176662851823003,90621175337183468326724714070365982423783270524319,213355697896436433048910000683488159139,37078166234282574842409226945013156,38782482959815115313539482408297893,204621425485473173642898786000565763412912027313574,414702304457088702994131512104785846987969170867557645467234379176,146526646176809586756119262637986036137629187679660,167499442076042259561582549499671782829,18956989257909546419109054154539611347342697903,1132574708316795968929658889488231364568497,11230884683488960243400685106617654502927825256423061300658,25962722379003040868005932969010611,3410828216273631230676122968560822578440349464724785251527808585934268,26044733439196364627935388213487039,941982019099641308099936117507026925954499,159517501897453097896885473851262936516,1268706265006981943353786924525320686839238,11062438324736196060142652198464811584593634766,697478645571588289399902668114365774010761972225451478,408131937337905132414594796889976481486499070884082985523202270684,5713745064522451266774637211474519105876106581422423778781,4183849954224186427243518151036648577591640191048342521889558453400628453908732238608622064860557793634657773,216634075408375516370428394561758175315558879030825292172229487296743653183268399917651690443776683185839578959327667081211061759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 109808522334833692665760346563442631470759735147393456480369793905986306551240235969339292713509634475269276581009141326464505761844197401453473393562978467828983848320614081897448795295000188329978299645473107217520984147229023775172788416189136024024442636849154161171090343460722863673280050439276999512875804339087980444971283651227468605231179836800812310453899700639021207517608407984849404081381632166829895043821675433896683290314787528423216117484249926888960794022361550639794612972739617401828415529696167608339791606939069283888279061573922033597482780952112356390855576414950278566098051369541690020456464992468752909550841254570529741035050161681864923316813880656956683479240132911499397193736836122306708734397067612623016136779007004462070418606250517434298137923618319776167651986311167967644374849489720460861771549396738961732594100960387009046469980588858057344324551879307673460390289392272424463715894732596315997463542442745863423747502540809312533062241479525071187866030444745873470140382217483268031801952474408958175895620580150573032401798773163304521084823064833067539234673160602599836164455635639656571625357496134339611920673096977658940209579882562420278686184174540040593712678113801471023330392827349942338110490991376215187788992641670509741992781755494778197692737531010364925830508872975415644518645199446933023146116537831837259043482362202187149973831690836360923598798958335512602205285778364700424540538201329476783764337173057769092428111581690799115759469926587897083479725598382168493804386569835422142480202339391791663697645496694947961673812200191671206677197069302916698137421306661844952480083726389629215816627016533457804556914259786025497097725601027311260573289369048613573923234102337395437925698834977662146232985970012067686251708524374837671758087321204640166721050021709690835735436457242170744774374846446115429463965729710443853209937594224904262869165104170672982141393477159931881629680130149375641952199905247991444758162901665419733612491254812181542798642843788389378367334093930705780694645075954608460249514107355077752790894334213742852880056170829877184357791895125695412536518261182105320294907235604467716883920257611409156085205749271913928848349756568872141285912693924507572300615640263565460094180351034701397973289665335263733967986753957191608690442746222491321537604697175526346493840546441030783273313346149676829780730387334482881838131990988336294114711886558922085910069926816380815446108450046027721254944174346317562970346184154063122532036877847397466052154077985791497036238546539110140819391130212209879201259829958227478184957622942202777366916539852030415195081665563387562669246250447232277410991517539596393766083444445141624780814132798617717963379136257116939105038657924563206051937834707023580177126960836179360098213830695548643659599854547976233262412645996807855926170602680255114035106305104965145248621405375274928451759765039349644168065440032375003268819630789681631644368821131796550237878997919511253589072359839088304075682200568915734492243125904424019763521999289097219491156258138428541328161162480610523940458999344398486440184924674839406044984468818327497547416808475805543739537965102197700521290358613934574633325954061)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4275589903785303695774838120735214135313436334059078720019965860153923792845815028844411683216063008141256235,1154320875163365297010624036938659954206319,30506011848043778176238358954288915,1075146929833881409869497766913677418689188049982564060004904008329877206899072850041175942108173962422036,718442059682053428132156546266786612740436458434504493,1043088256748100451861865492166383157179211500267102337832267797152390815878841327081382061888,421297581372115025051523843352667053280404342824330741599663925078,281815808517457224974788690034573387607,15361004705546489107973874602870368006339376535253132048527022790417022664849350043506,414715563142701476932694667921436118182164325787990704958665959288,5608054000435664958336842454478026641333698256835825776638480463013795,5608062227958451564367053229323939428086223170515153944537797206058916,72151889094237849622169415074736493429709915577588295468152224961922803147448256300294368632523502077620770678705,1154352777203310273735715086635880154146739,960880333690895068525998188634619938303023873807656899,942002622782642799433073091380093974521796,941986006783628662849621224596413891520453,1225162750762222459611466916202882492114901,39665940690084158183132916171351969795487653781572095440873764933523666042937699630457459961029941263884470583911741275613171,20122448164794624274388827678320629,4697651884405285454745222677582429526423772782325920834232734666589880686760337866750501474115386030831478783]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13017994744910689325520681260459090610510128761288909772858424131685523208381510332914604842275936334258780291986579520292981660410689369600864955207417002158553960908329945804193194366365131335052015421045579907071335227732349611103198774926243396442487782298192279655098640950912803249338930506048447700914199080311969726519168982762586592435473534260938934384285054215503870735057547922090250341869943203125545863443416964240309575828872930807635050527538032700818643596706017120295001414991390442406188639166633979231542746321202431850598320168939873268415963940703170785061833504513552095557486173368235274728150604146739545046452640802654159764878418780870208565224184245702075610729466090000318328419760634637192681903088189562369749080047484802650714851183162762172430305004118787725928207404526771110247633229579088268674092578193492984470653485152208617460398830909431405010289639513015745646675261695796179085791984061029594309832201142693867074864823804348089680727786133048761371524748828852487855126193570734297851690789943043174138816286470138735835989979405701660024865575900701575188984506145139928378534214187725036452654237487252953934646501921674676955142973756054145201830331152364107564884053270750744620105941625096971077431422146551808044100660221692805448225719113767913903603333467902046708950806033615423232366273799276659241965710943572447078422087492478055930797689508155841278288068331248488505647596454440580825575854727609490748929192024930080613896325367877403538350555085283877079700467262573082407965678380337198610967999318316418457529203951423699516469636916617948078513869820924400013520486743547672024807049078470486226118761419221310994296928497361550611871849641413261891994335029151245720715260613085500441417957760831798443196292702148434211084647999291856547291432069895503034839710571651500047413590970181849685545827770884365373910791526709453481303204218284867298707484974259459013764159353145095177735061768883738929127182986160932989681483289696910489441213027980671019642366001651370623802136167239569371967359142321349684851388093749489138209710083450741374124669026326380080474203607552505792343202295976695109523998498935019793147166719302943752118903118260222395290312680943319412867621212698782951993948789908162384013199393714111269473661529079760928935799194419758607299134208725938556880526182715323529384871723220137004231916993218254434545400253245699774324921897964994391105789584510241011254846130917658354279567709753239462800934288314890879287163397674853492049315689301225848128231451127562577438911582309922221422887978201628827834707225621404266140719663539357988037096130867109078350585769726674449294425162981824959583555969397977455375837943031290224349732677809371012938917893095119083791371728989725360632024927296286356930370880171842034933873249984)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [238743202656196489689079785056491173263039983029336419406433837611204914225716953925396512,20122448155122922497401251033655329,155295656000796334953670617793473102894709242177576,11988825481517533199966545370838726552557827807223318959967595208869911340980912473359109972777221719281678577529256146747246664892227691894376867916,1043088257901597161901349828513852525660481740341142819235087906928139787933287354652984649843,20121952922279871530287079330162807,9724170377621799857396085470757500937879267448,383586917671734447343533315583384641012424284461545660837363061606289743915143,1272175802041287133843803425321822392482149020641896585,278534769492774297749616595540636609884660562173391359206819013905085399895676196380846232,6081636782146215457129159947347764646111813259002190276805,557759878650287749420164957030825698618398436660778182304160265940692542726357850908450213225775418157325,84181968625097279055120613591645958767448942820322024163496616421685827673400654376374974931732334497310324664600,249920907941003381356293728587022641433,47375868754414164519194,8807603649198956252706227426115294608118886178904821224139675898672206288061160890762140789858364807509551421,8544893441282695076510051714615567687172238455787700505579205932469609756357474838993252760267085,231609800817395903045746362642398855463942286917178037211345706281710595385704,127328834552805052347631032982700581657472825881655513794962862494265021257070175871674742,980114247877510548318353347471198300416375,15361004705546489107973873196775053363296064675470524309895081290117742841641753487736,591068576128544780360652747323393371634001341187538138641026093565279863627021561075932712518516321018065385863358847,48252716062420487183510368921829291645835257659777996875840542317581331433349399764303227953568985611030732777906,39665940690084158183132917538951081008929061641493797137636003436042073617451138100979326553847962086203646483599889226901979,96422560451769064225684897731690993438369082601474037845174757,1305153123558599692064260925845266685197276701481773551,12332903467746531416547970982717938,5821777513114298821869946695303371050645608785560662469813509096380553499287189746998395064558054469968832314105826123503017479380480376096001500467892142057983]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 23241413354599432826158024892414503042464059469202821975641105636285689994828891762155716908657792203725944822319685264314509869090592392063635795643928512867518114120952543807003228109594772934525715175906460499402648796590848945848162564409558182791574920050804900408979306023063737992581164627471559350377273146328337933695155302502796408734512808142046205876568158332300381508523380926740904616472062160915870526198541680525601648489892126221807418421214272711543614920741127248660594408565312128754084927272811578543451896489515045571207082792048205427010389127881472086216458374898391345790836232064643194023165813631342051783582128850673436560774014966048531266694103298606036079902251850192621236124333048011682030743972606893081134933227790636986578244504147398399695946395735059689700352414380431138272347716268735405815457593371669817441504804111055444633675616165015916929401698950620176061055876421607471652302519023396518975436319047100116826355908103515623374420347162470906261736254966593534201614927257893527012473409299918621769582456086843953088540065206157263999168625620033685745986086124770186305956971043752303504091929230010157430433156157798647458710511645735129093253987645903591872585360655574557533747518547899206146673426786167885022356976507569659456007665738782484968506801135935804722639966782613820230485058492479155021829042900978038986076544345236027227850694126895277710343430197485430011562918931693002600484001331535303318092081087635314867844771891214200082901904043488970328955889634389501822373597334234888120853116115061344782098187533507202249962346255801668634208351480341534597546855152421032090519478114524259981098297372377544464492845050939577624739671456342771970553987714981713013847868548753455964442440216099981095999060378345158542903187765765838797887854766575997165836382133463368429592673980078331339253106018780109950894527063766131275399849086289367431949770305633428212371995123382098338292867733062512228224719281001353206546237112791314199641784990363510777265152943386848795505189900150508451158876893479764405475721764808981969856366395946527587603991606089264065026830284128115989928918232543229073730840505667774750625801319421503643368344584099291734783095156611150827356385277498808087594957633233388873024485155629253091830953225083821945152191988303534749659775311299362712464081551235617561683093356512186402618063147531455294914139223749566758064075744372147792735863347838563753490665405792244848906067021582244444878525489529892277726767693767801209727352590682344696112554257051396439780120526272675127941691537274437757684547631381246279559355625809226799103069293366914253609744356709392377548680810059360252971681049821845176571304398661618257416300209771050412783303129014434396234044365733795380184091836941053414450158697888707088156323152837869763486150082974778993652270680)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1523600852026725780373125233447983917875300471969262126,957884988404713335452062341306384826189034131682798133,7847131529157272052492986709344010411980790475678697433678,383589237251693270979861956589432140952693692105606441861504651524293456931414,742387302508082941544005708663698805271051687200336471,1742410557511275069290526239191369465506413,526608064597698612305854086049536122194742965266105678366555810433,8807608129509460633406829049041768485814352947287829796091110908467767589356879521856845855868659046522399421,329669314529113709507766067627094026942,422943085929430229801420823871104943019620979503983381659962354368,1269182646063438336589426941499088702226537283003493062,10385712947862948808554839133432519,742387302508082941544086887828177464177325070990977777,164843743828624522414027886624747858700,37930559327922571193105,455006021947402066751005867076299385007142279253175122,8807603649198956252706227426115294608118886178904821224139675898672206284736224810677591696806379818567445331,316485544778883636365566942592155685758409697934783060627909245135767111740441419665291923168413429766477520828476313,303082807343615355796389689979729619893,2592649582828614749106724593963723995318212470015027786059343280155753150679848581046093367451964900048089706663816309734,11676255696484633971288752396597595150092528029871017221349071319268800806160931893333539007540189556641012845622782106348391817787059197,11476721512117745469316668713140881063224847347736145144831]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20851834379610448012920156529880591562158185179988783306323424418555828851101845152821164705638172125754926974193905865396614973020773756907758225802000601073434809916378420978612734423357966318321687108097377548783787544980533234369907869202992742117713711030952630956354098601614140965906920444322510746619823416750891366998105576333019420162717210787715123774152572386190171534812194819362446655825661498209443805539877791898295771045548369054633987165282445162466770124136564146593291553219513684698464904680003645319342039978904324707847600837457920995214631929758405045589732281089270940236380168941271239287451290831968270460661408490133681136959615001081415900415128080807701676021869845776114063819138295729594705172860914693147065392739106293046844446921413064397372129741342579325485871161335296126171620255466944371843658272296663805617027470137756375814788386879199516574982313234586084869930372565647560007132348818969133439065344832734011798291791627058902231606465447286116959408853235535445969663511320225098694901719934839370614622266887425911670565100509565132725910329225182467317761832850114683595706156260548912965587884903721582845368657438823308538273590084037352161162238949581495705311017197374438068421630365135310097402464553439722078536808922195692059236888131213441133766120842072275314903361712161818894079372291596829024243461138548883034209525299111883815318257172200118218914967036554088003478962163056722240144321119813230663305090611144806220039074941207640622197395883246848819816041040814935653753249422576840379987348832601611580279549703381387632093537007724076981224859801692366238159673182269806124686550398996225605700018709791304239515935368296942072465778665178732483471100749036437386690810167662953549216292824856098537961981557962132183164812297974465216838500771197317186093705767676551936917969986094338679808579269707030241331027641184619306654663106132830353458932554429906412376701695073593988516951250503928448374213377415535234323455775929460107378576063995054755843294475910302495971296202032932365955578280953992942376968400811278584391891238908102345199792747814795780378621955030139779117567152104233680112961515014780836641230582643656336825915895457884237196189683626508278517529727728341766542077363180646979976294819415773184233281453832411888616430088851022567631884938093061216239699468185608822932386443511513804186120769082266069833054789801579415119293702954463218697510541246372143945642892762226206590570431069151510112224991062761820377241958167112061323802001541768189167515101603335743081893095741065630662130732416646200602414118095628262261215252132979455594294807002671715319539612398055882424863242066739039780683378115518358868791293423354215197608024460803033353687054262686104001588761993683366915510516991249450296774176433007027051495673489294636)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [423416289469501319599155121775097640982959467926040092652950726779330883759152,16415090826825213277977404244327252010388696119,168166896007538529021216730786583555128,6302367044500626407611794129955541525179055234486345673794,131243521708234492729697040112544515849931332154643851878340183178666327666286000944815488802398252099,11240517564073024765144612861852879645299452997,131243521708234492729697040112544515849931332154643847128281434104931240952674598216369574012275240006,742375975870393627046389630106245254077649353723128907,2989201166607607103988350965054294104190028,64283603407151257488416463412353141407737340894504801874521173,53008863186806842994620814786770212887919912447112989161262718881674865759,146232362140139805980761949803211500641,45200061518314945841189718868206227827927369664641706192645230,154872262983098505893143446397320473767,90622067366991409551561234143828766360299996228850,16020945856668987953997833431351694436289807961428831061288286952006399990317008927783234128325878,231611899015688489875482639729581504783208662744191635094467866546664433528072,23059662072136977555857764647288069954489888011,1238086334658776081172139715886,5689302976178336341457503609913122485403713321247340866865,2069755882065444992208543230299895647972161628148277810934962158003499965591919478642420854104,1263250449591204028489665172058610135903626,8807608128688440608314648540999855745007361537417894179995970371540402781985949297674691895474253306399927747,15543070624121710491654178830896067096859475891857686449961351135128768507693809380835,4199393665450719392253900008949,1303830355024245818949799443159240070927602653915128785839722376287625292863546776200164257278,335650597220257321431894994714591079935]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1917586371060716612629749336390067800928986749028694235826987824859577082691624119938738904773951641559479518737042425325429013589458825729717075420175662202475301407898656342821988748863522847673299455539838069376453492245117731116855011915656663187827237333505801444096030216725311837162592703004781733749015439499550335125275837608523576328995094425438200681561594226716165898041901159836170418013442809840880860048750098268870301269407963346191691777812010236380860211175487522063839735612390369482221067808435834850030872495220587134520294752851463381623248022486214921490420321960851357963406031730796539586295407709152716231902403078855061610808940094292606930284595598740198509189031993273948356377521747279425141968075697147316521929408517792812481525595461176764999003592749750168944808942246562464076465085048699336423046918413977541133095766035245074886899541410323225669057499993412440722629785604285434763838486112203573068289061292094310188322190597355089776968112606750521899072611940440426170746860663949316574652876958383740163964342145864007192786060014604532083488762598312672312900713454675532630788015951385729192628177641447338109644414063079888356971751957919014160665252150064237879896827867318510849749921242607278872455569335933902633530181331037597517615702913374014191500406088244486294928616677224565596867572888547706012003900248168222955200275399403221414034392579488995527951613874821015772173510636055614899201929031081267062386572029473323465329426360188600560175326876939184983403409872402631922729631868893786154213819382990576228554807893417822288035737670712239946216588721440829055670798435419288568002971489612681796282602744645941001007108923286351900062633273966064154586332677509967551991833374925060573953110591508107990705253487594104403824225397055378289709662767569808907549074599507333392231589694100306087338804880243184140879283403250837564029153613592742890437829872063929034087728542943371424238013561566554193805492604675726040431670569723443011666056086736417101059140395161862395419641273442492225714128690033453265396290607155603154921790981509840341119091433039267479371898987484080809877194208922448207953654938061612860550007472566724989664056075556095652022979061580494540208820018495503462600758055736653468203892004139482940770305414583176737339751227181851625773728659975304566186939323210446114676040288854527241318661484760591065910789377147188881680582036863222452492394536967540363623969967649993355712632895997755330340819566999611028344537321182578783311061072452801764086540868521946530891850899852999453881285499713252977439228088268368123563970508006177795618127563158246041513747987180481251743608064167437496164678897562253929150854746766565953004341065986326755504746260837828685411582827974422873948293776734505480665104287533711950107784787143424306526429048607056100897156497073011078)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [304683694895105715256176196,7563015470566901302037904264077732322508498997177543103237028867223117,11419359154222703137200339343394245258229952081,24848996639059917342424811068931352255734936868250873620307522945657974394,131243588470063516995412544146802551833009018708584156573596573281218939297296428937400794430593674925,310727143599617568053800623,50360533885162512166576479966237747522932505834176879415040744559936646833,3464723425633085037719040460141485874368178389509518830942661418725046,47375868976516587597507,18905008346059739097935604172205841,4660911110287502281511173476218787093363217345276255811591166505361907580419669015450937236916884510798884659,416363076421755568533957488977645265887514107243790423416812187446,1875132595161243625116911168210765482212017944304261077154482689614408713593532220,124241957405901633640371847932138683330140999626609,6147486614308001453542360109818280386363526424115525642809940441149322,46807588124677651705071900543790419596819061250973879228805004,1399390646506503898248580027377782833033120,47375868976515513855907,62723560045841860800429,3464766215180332961009675728599395144037277452854045839720353377136572,575683852328206625487368524035201599821510527127515591297820564338398145450185589292678898432341497196493,700482399175885653210298252422379993181732085902192591,204720584246876503155728288497410027472,131243521708234492729697040112544515849931332154643847128281434104931240952697567954840481322164662226,20852803128189448139697674575163348,664559418967296278576195207450163157575759900577476591,228895150662890787963665927003687134015242302724829218020358750762830855254011,127616273427145657592027689835203833852,59747663943399769294310542410107051855536138158760969973266962541078753279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 813150358045281179008569208758116835297404950560935541335203537681951753890892379829324902658014897800082015555357624743013083621263482658278484037450030304326486150340915235783939485747257203865665591454879024238530901055536272484921954330322016564966862625221267256926120572008417134668917837143077349495211965494657883900843146142612432259446766763082234683217340148954886790192439489920872745742234240755183133009886130366530809996058198756963145031129065904769084156144661207036155501770012281890706934403079468147134296038925289871708200464459442527694403490865212241552904002433726730093421490221836236004663647688050425708976627421774211965174954903958397900265746325494596803773082297525810579005822776204519264116662941579550483548724272352122551083402070130554620698099955678325223183095158487175928070519671976885924160687466835146710335321029403512059857255619781497909744215860651298904442724332225617682209817355173104932474103291107722031082158802207487903631138287071663682279581020779872807905310918150679087653705526629932433186658315390541806343709479925214009633753426018341680958266989700551135139647376873588328189668838749873713555407239363502957079413874374570919936389270959517179999772195916636688602781009463399948314557626198995926986948455233353488444761086611197842500477315210859546085273797640181523396791932037467015828579788339595117364953802517863105931562345359477114256165517171305008752702444830643441307635922588214742420095584738399059377862313670495102643184566381292595581724057298859370504178079869165389384902062290356610615021940101145963878600020408384907739284941724243305082564730972004212312127844016217813708337113317780571972116716556736138947254722034574654422126555939214903949460188039224392086823527920530891533698421983703539006547220440572901470530819017752782264723835258042070165652565171693105252470668258326754115532633029777464852266468507461065457805337627806221362518321977447339791721894513886364072093512483349837062644038059917907433022240451577693630794034371650436637496610832803750160670292918188686760471194812054141126860120087390877370404045818720718514868352444794843932743851022990949622863023678796748266472674031737134006405432021535862328653198959652431322810980062545586339128487421635121870378242266937098038785893622839579662552080310574502680845074145747796710146558922092577974195830874337213446890401972782197396249415940360808696885354446615474058030006309257605813943977105069229726674212422284362192083359580366626921530018096420781399307620765502783148742264312555793049563390726005813112702793948669878163940687610035126681565022947161508630025144224857992560838645370419013953948669569369092818978260988840137518901574718372902149169304512108905630772419556957972746028427641487314573665272304382083648171390464347858904763193122440020255100185360941990001317269846453208613618939809183419625021)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [141578684861917543494212716291667537969,16020937708524718350793095716863344219962320819658672745151542249137114374105785915084176514723892,2307763252260013497245140824117,1393964075891792305784751570114910586777655,4922353070082393895314600865849,18256159460038783658699160801521722,434248607617301776792389181519626814879259721751037123973311369299222222975053,170161305997829789632150689133893529691,3451269785193657858614021313124261439654835485910350491838234587869289,7871450893381710968564447628062401976960188078720916697225,68544509339114329170301322691667026380948276835668427288202431735868021179349203667715930840235662259931000189091,136925250427825018406087074064022155434,90623450013193718450196009358361670558713367015595,3557364593490481222720537101435202103824168603432258628057829102635507506232275125,50623747172829768610675276428849714758742094243497532621369535,697478645571588289401200742338677971330780708834226369,1742413216373330788728028773611039539900615,119640905333590291510601594216425894089,3383777760226521889073125041454208981273691916386619433518155662733531,289501206896280961275193704982162368245040537173464867000432550309293778841838,2371625551885959481105290912321865075903254301557631389650465455720360900941099264,7847131511984538589068762641074726455749923658084089639173,127827493559345588283593074436078041597372123470213455010928930406088513191229665382543647,131243521708234492729697031970692331534980467356644888398954769671505095001119268507561446118378287393,131243521708234492729697031970692331534980467356605975917682357633674737284653244893829260734913163554,3451243452299534240743516160160511919853998638792356411770401190424867,697478645571588289399172432045201039713819106002907428,8578353806165844613475769532965375800536220745591517838869871402614791957548769194321953881108835,12677928587229173487986414861765784494454101719875469488485,35450335162033302888931776460209357410216496857429205109814269211237265769,127827493559345589056588650464669664702221101097914977991985839285067045437975496120381821,99837132156318840957167770136359604414681894909486142354633090,231609911218356113468395675034859796169761105921676679162498788910908410802570,72151925796942049122577683301587277089324489214271950664425758817403786194657460976094336171437268777594125398428,1303830353263553897971323126899102295539057825230390573275295267873812903118599007652039209387,21156323107222781714293351299188137706502477365588429421824013358495621943811147131993586392180683309926181205772265714725313,5871923180986922540043647446049614144004085574820242942884703730738752869203467317198367600941760846924100071,656337918865167935508434214281308136242050170415044300274112343381915411229817584512990746792132715186812162494542335]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 669042371296045390997983549613951552637550352609823236062002804618696679482281319329266627992062550971444481150981311105221383543195049364758430947340141638489543880731329502292737275732927318822392525838704574282959657981085417834252351387393583248014375765975885719186067421074874591634408347383138936925138359006833177457097901943494397143031655140019874931329693729907199963418386968481006453396521974934983744188964786868313864029297571904405838547650713947826505578220510064805281212703211709932361860035189326869892376024495254717891024143377762417383460463711296462526755707213288345597068706066839463074934188482994007232430505993290712371725864303421925141990213139702348523983224424980317024777760572215784238135442384576814195746336216731067659208062817632763835655486101307214574888617575395895075391221825027418612440527448953889902989375372669828225524879590968437498919008321757166154597320555340777495380144444596717934950334750041910348630016390698959425175663039748507517150497216924255234572860017957258632130995370976616295760663402552109263221454949638532690925398417743514395561454681818939647543690121284896804951133303342994413046867818733257603006340963215672362253558881139506835864333968833206381868492231656559122701719674931498769570220529492863992958331735405116257159605494913381173456681553371513415671650141034776392138985646937894267023585219277726216622258757931241499172804696253620758400615852800254371694487580175287943994662626889445193322132719558349622499341308747018222769243204012670214338169646705568226784384374558708519221462894834550137721192665079603255975299173412483960199913688614605468633258041805131660321586050336459572823128644190526158832385330789094916598384092972212006777409692521777450351547971294817656811801823690986087445553230834878739557468405618266210141646420737400006466330840941812606942725291786152340785286588770325602551951294469906478037578506669179780172254365150909211107299772992324532990695797544934012274389108464383498842217547908555130308863440630350237777042142550217377126797164975118429278903026036593920841687982977929389740663465708217799016758930303576833514961843728526289964011263910907135415601976357449159005338240958506572901430612466133527510497693310456921007717868007016492749805991393921019476612410962753266995054519889084199007909103015347008386701546020386746524853140338933603313117442323334866091360536582976574007809110405078681664913271491911992698483839000676623717739697076828260871075669523838100532164263667843381069360468081590392461684924523144295426034605327738829438669008692469836743773642885963936047788293024792636504164436142752188440391686796877235299349071384431826293142265322172701370504608720388395800780844224949806812865554303686700951371307235502137345039233444638111149934261415956766939479483449141226454532778747935598226735411549293694194382)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10393241726928774854528493165778661498501771802,1393964076459699774683456567123281388876393,8544893441282695076510956450767642300095600827779928909910160421908493126000996990978275460887209,38633489352889701793730748494682311784790816394951002621105863849410917206829312045469709180898971417209378812820,1904758181786372191294097744317057110157231056650489922929240044963866075006612452,16020937708524718350793094722984903751828670331616940419638959672079435703693023058328767179109356,131243521708234492729697031970692331534980467356605975917727029911446858803200725121455408987083224056,21807247025606384753809975956519629589543850629700740593591890952220064468362706512578660659665824140676359156948131467154059482433172479]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 21284032280381137067451996661321880771950940355934100004376417953284094001495590757097965520871186406326647003503293369216216448374857022240741484595305193120097352181288096093876636143828975824068677277843009898547341049562357307391903478686789883552675931473265942633028733407945644858226108997203371826351694485667816977218367630018450119470468426354570593462688561634445849068825604545046586586170647521510083227599506954854591275347823922339225358165104551593490880691416768204390489471897483620089835391928487821816384316769689151687141567197627569865730009285934303098295829099157167058154367697691480883011141944096870859428661673388372608014213499161086829869712701670215146222319526068154650899400417762387710748851064257943223315507568768404077507982078138887399723875281844828023198752431110512478130897134059536610476640385581935371260695178712974307208644368523297492795799736423086775937378803069056032740855964174953121015469283387781081240719662231918378668823288857550640236114666485435544238865621008073344193697303169351351585307974027707564108249307096013364665840210847981849884249220145245963490996211846900122890811721199113049897690038168376787979366570032532984988845896328925271463250122176771199091356254325716457138933804334054899305362369077722958995848795031619374028830978381610328233577747809235447134084495669753370531851109434860163217159323428890439980227710228583614387737983109328412896089907759953252265038450755697941612583900685219814506718613985141968132225536292660662074626650749652839216485503795764938029007506025826236729917947987167176075699784029890651267104433412693923020831444286656684627560342419910054805049634894107034922482010885714009344090980075561659751462727319147572107038062115054299809055192146633855903778928339193041641447415766114660324446317394868669201202705665139775637161584772437015894759611965411776276327789916004429339403042898613650435337482794071367795208591580969060488778066841221108155171029691452640698078730586839821016631495449082428086953713093580162025059693671334992814785733687289244073311989106892675409675877589070927614955281723974545052326690951104841576529986618203764185315119640100363222072802973489062176529656499346996094965869506964034577756714237097962224486277100174973172733472921526359294631724465374813802610801938346706204188030964888802482228972872027201011489487505948554129583410944756684110288187864333783046157322870989909746956412523698791696970715990181297649949825073986154045163378271475056986997300127196120606613591812185081800842497937731654743251928930878650343679833237539555267994095356713739998682562124661209223695581365820341167301438805571119799480633564360468880518101028957574761123232102963179386683702625627041718977553333886109087167176751896249202028830682586942525)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [319700104402241497080645232938407539981,1524607248402738305877448117557134419932441,8825956118437381205499715616137487128246736504938628456873881158445592786338118151773279030991535791138780508,46606720869152219339684629396456070967840079756989579691341199,1043088755224796516407534027269466717617090393477619107034218023034871416075566731242808391125,10074123308102970113763377607739416295963069482024273143417944367049238033072935683851600676962822526100157951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10768799755992989681764514060854673213386212135941115097953652653013870935360401861703927183548299595283626210421615421842729618305181380350093825412840644558901305263237049939755084921610241346849537776776737521089552735916698337783374255874030094978431808873891559386979242951155211430814581488486986018352712785505120992122688010199165568194288837627490383452770807129221863648057941948838318803104223698153611066516708604963358127748615902605549929926033040398636461948091612095617646171784219366768428436290429701987351331090360892117460528646335091143409832322125245626549461525363038125064135780103190316169039192402594086079483092764109480410434229409052394608187656455439332591475177743995277793684509448636871162281385891634526316981189798670515440403011937383396160351326518974832541901987865160230498903257943766511968270811671942107873849548460816131592426921119081152008650236344070978921538586845182944132842395060430128614930921909894310986616544841773874831534066127263485331060826368959773532778643459996284167520841412919706608664791106155954660107798810660232490654539417401083222496988435414469224168404806048109025350765961773908265605316497205448065278887843562927846443219850136222295167804754183108267060213821319545119004332054970236531478607789327563870825806597258939558544492082485533463014653130749678156028813047840325796959983966323075691758348489335425988717260560007548721866804199388384912865600684350986652443828859041649766556554870917655421268253075396233927141122163883784669548266448846324887297893237435035799095356784846122237552095999533309850991361732419185881876588497742894321122528109371821466241086746346693982745632986884370154162123977674615128645170539329989990769943792062566027449400139166505792777580811149265828166757514350799179626846525749847090164904444152037095719434017512259031990618312048847811904129707361032335860434398111451569884189193230976947469164832719098967629500190921883278896501176808567283293141133409787272312300466304893027370080581405153835720011628974707208296933063635717369501043111751333604577625470619929925028220478493587456286884284150351029430864089735721226588205572416148433750132722536087369812704283622396583295899241239831975857754347805165306034255138320456288211689426894837560946823756739189235436161573065668554976008168286861221503443328554727685953669394162215787952588854321516577733356055348197935605460873710305340796266598661330505967085746349506876109458915721305108723336095558529717102993256967983665212143351436990136083255434736804449836098033060134264978718497860580983545690176511329674424146228767200079645766797613277103064157469159616311875630507620147533515636879286754541319650049368006266134060957256144574487836793259372816562086532254993352562775314193247032971889052)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1034939117892732830431926713262892308386413946794703785221348499501348771208908164031760676566,1034939117892732830431926713262892308386413942044645036147613412787760338218933156551527085815,1034939117892732830431926713262892308386413942044645036147613412787737368480462249241637664666,1034939118256998090825561175976887441922134833548149123021692659141378730919888686390018422771,1034939117892732830431926713262892308386413942044645036148943533437362080177861348793224640504,697774285410652730252343170459842575302012634381970104484538890239]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 80049489237130213938542732783270078718197115610256479338904417335989260004306178000655527724332171980358089916204276013671489662593368868561318535602256213577737874478875628316778675180328261445945105645846125907984852853178144191241608886989395348806659770861742166624065447364435930233353878413837828057227079947461471154690359813566974730823141969013176560416005931114278105444641002564859238019930507539583181241655439120166541041071298866409853731384987590538445009990353966104681236809342825674643014311343532735128935382504795925890412887967977875862289676153101979192273479928492048397752729502748394538266075655750955317159117792401732403193273279645193399833755119450218370865119899741436364852043438520019181039802716162730907550531526248783661439238307049107006554426303067173987022572013913353097085991328173069888253543684777518361703392692512958011363046320689864708605280704576369484436395164408965558900470341932216211393950175280677160836677863709425546490787312577983833885660194764926848609264628941674092775213610037944824710731796986392915349585840820155177543265918401811155177965402981286815421086575725969265722371129023123631320212904800586440401526148461235090130417945712429051929220861202333913481623157680667686968017461851029840465944467632088740715804254366047149121861984117728029067441540161413875784532297253273121514534754608658213134839063250288869909111850246077018059700393901618859046415829192342646335894122948303664002108930221006702241567261072540238805735473760448928956200727341930423571938088960633038643128796279639297441022193171384603556661389127417849286068411391476177475419692117213048484165784740188787245830998358639536007015955963264788073432459133037582824154700468919905896853167643278257216295521071164747882848540655663567489913098894111141994516528094494695227876004742093349843698868280151389750954134878944713755363962462668198646729093706723736329255648016675380186474782951767433182604598624367230892674328602132515710010314421986317203641722663244676876677811737173657775583628366233319000401073160695033818337051015730935253068078735630199641807704880547197457269036332212581443615482054839657151718544921559026957899566780680608495654609426071241517668025752458964913871557381707525820755559663612939727235969546401459059913702617257898714281592971398502347166484005917316969724013632920465894489980330762043931968033159360218909021706689430272287862609782496112796135782319030544093059154638052425736019207385947313405814836075915620906993554207091070524503491346452025455402783483951724429824956733157838845911902810720457466497814948197246930091093315966692902132019073278480247899037503298683968825491157200870004848542353960859130909270995504037)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126335341539640238089834803865099158738575920659746708514112965428190596738337676908935194,5051647127761322206169667118543122033279275082064413112433,1377617894613785801479872467228290512959675,1350374033392961541177498565763098982496619,69453588510943374834529233171915111428102913973316688690277518187208172579640587457340938282145528207,146525977127231042538583808618966706179886974876057,1034939118256998090825561175976887441775006274485902007816220977974378742027075917818749893071,170161305948298886334440443097260767696,69453588510943374105791231058326355285369179299088926740368662228045576496086392002708044485950028248,6302379017122039422368500054373324045008158938996692007387,38483182627592176467145816763133983655967644402755641431219459438693349492754374126519165852263753863915003558369,4660955911744164781909652143576389904756839680660866337199258126490475423430903047315327833129022288904174053,568963797081648120674641764829809502497752544742657604952058424703552672493755287596063216773921220180471,568963797081648120674641764829809502497752544742706653788832192908087669042063709698781889191880639494648,173312846941672110506683628515783525852485247609227395643869983858348527646297523804624598089457206671590580795309644005924518399]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1709076476240167762743063593932984512906499864703662672749618249431294764282195576358375838269469341301494372025382355760734111489594808967870681480712738313316686830400131110869575081664562059774296132883246302769670280072658371085585073398269438784654749025684142397932299876303963072946729911169805317691921070417158640293466937770850766767919663136634343595961596554850482472513756619042516967926474988694541970371035828684824525427387303812681728061737338722301284393412705678600236207612119407690107049947711746109187389702077466804122028489758768767078236920182042896250768271085879557119354706330523676966114691061395640039917622049539715699309002796361513996984405053783164307578968972407655411694924036912737484654016554225309296361636803145020554714907397341600729394743625882162990016544114549153009599298555133370594022742140671052229899884227614919764947839427991425229392930302410691477892481762774841005278626003596632746801324976196024640401512648153473137215026954232057457784000164135354608463464766436792564371903229680624888457952578641612853191631042647405773107490723719021453745972351061962357571439206099682869659440996822614953979848498865320137868766191334663686760652056919458006854262803173223904837072315962195877573703887011246239454947099305864375786013674654181489737653072665480809757026464875131204771496550232565715914311167703041194888965338794335662326984076360258501910941625418531865627106383411659989025545397796433106402007935892689775127240490835242049546231484578912339221774238789539458917681611763926476808586379978915115085844796014446194889102287599782177881570709562697726571640678095124257136646367980483228682365788049516331413616488709457612121711254390162926671159145400673299788310114187241293187458138316275092976302537644268725179543984468419327637504822365727641269911474256503455387062621350732347286413966138120903742061845509668193914160057291899153891893371196341828569903881284814217567221640517562897727860855302068395054884078431148283625817164190386511233116571105165336625172814247296500186525028812812516683782081188285204248620908502628212237239456003351293397345667846803578278940721852296961125573598669693989447813430698012340107921093100145689183393979636165393238537457569444534621218047850476247389615797196406764807989362089951620047056198875256513078389557877638646738962474132720592644710213664120494267943920388021854309681149005624480442080213714793540555228202510791488464832690942045713768364662285973653297226012732493395223742840561687261337553214974971883228151062161440468672233290736302500327371856018762999818507614209770711924545238369550735658270478102638780059874904324570509533376439119816307740153294605430982856396761052457710846823016355711443445149835994491796663139850339126404158687464176038476605025874680895868213634107490356465345967133225576138828466074009083347154072272188681020247693)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [573444107586085861766989824570451219734304942360308938969602033646072124851334567555762513924337405377202,1075146929833856964441678085903911579853675210463254227456902043367560153868111479520853048207761771445027,1306817890427081417854186471896644575574827,1154371390046500986222594143364054151346988,1165260425787971017053422166830667753077550,1034939117892732834957926352542351358973197280211134184966144266941445640023293225287574207458,1075146929833856964441678085903911579853675207851881816841595502883689705429867389980845941626734576253931,8411394244076696898953544400862480440264399155490046567502952763221663750049333640143363862281198,8807608129509460633406830202627405037931188816465551743581692867107731487634134155062857070952630876150807548,1272183476307654564585636132224137630621909740490963967]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 155647210192731887242561874229297668742016126493702442812284610134559279032459903603839818861404611785711148381876149341017249570469615358171873493470300344121700189584709703973665453097230749717612760594567818729414541484644370120540453387417717405725898287536875715693139964309090517076288321311529729116992880590529495883263749662050487070594359678963090706177007035251124348709390544093572165076196326129641659524872674793497620867152098296638006023248564646303029742915623416113088664250433527888595478237876423269345210261099379569204463077794898018773675016428775020730804604499412751169584726491275172555870520654283591353391287070774562869802672654650003360528558878668721592886056524043111961446087760114023473441672256791332171236098072568258475432719490748777536191640747654637963040858347004090223417634890201365847398813751965572020339042765710729174738547995534537429833137247145397621565174522122572257387514625918275161893294643411165375627298388420480510753072528891305362511515198127358191782549665589965858268375069920332155027211643270615896873714464636974892497110638605780805471751553581363164911663409010259241781440374531264439033636461488673270539527671525206412026263922793213394697376140847605418649309718695717271767667997237150132176856171304626338739334988085768490091452032494139483693643596720398041891373419982917311570474826350148478465111472221019640690765493226095389244090846144707642104237396288139773983671373681918983697914807710172479049168725641932952085055937028726499290161683215079466614725742330044490685332881920652592363672834995158795659142665099595930899847393073618539658016184234555746002746406024649730509304955905642240284862326186585205126892464490461600034659902426290498898028257484908000524940922694095804647218874346685308944280630948870668372211100135603915413400671960560359860121379418530374052486795639825701886011395428676935002748794054880658830117019322007304660895565600192074828832025424618168872629114884873165752610784748807650688895230344652160582317490999786138875739466577463361151291156081541216331621007606493750506492657306517853151318515350979143844390778465117476274918858148176902667912546871232390376453572035848639431276052832741394913069018926846350151606799340562107827042486775489058385355932880928440960110296121108448825898911238364245486396633548346737320232187336937256010128747499278703790977852831973258220691754193696874735575425570754709258334774346200649549104695143754111585286176998251487146205568004040044594368828765366612834658628404461051062837605750826406075338764645581999158633653278748083433151058194891957220806683962871406436876102353012317700010288396646384194206068909083711371296668577675596241976704012328051529633619511297970511711989717424449492104801016943602792080100012607980118592937632012060390034058412597943224760366595619199389016)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [72154567911827432642478193432540622279028413644199723375533023148460499455445824666396018330420886781806130609293,126335341539640238089834803865099011610016858412631503042431798428201703925569105640406203,126335341539640238089834803865099011610016858412631503042431798405231965454661795750985155,5247899354308759582222954774066688136610365022593403796932,108679582387248942639412106953644821618546970229630976435797445,8808040400791613852986251376810974979022078296070831405148361278338402601381759493726189961459097083031174616,126335341539640238090063966703582719000801400569469591404129947662090527567085820212002269,4660951425692861481989451158538129549984171568274850092474335286432446296256145979815403868760672669033151975,72151889094237849622214238321803637166864519215295252122475334402014310970794682790683866096164475666559355960831]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 811698549650298175025521945160072511742438913287971645981993457818702694678787389997622569157477522583610314051839676479169784732679646996590426518211503317596988103526870616874618005702645690405482933392215919276815030568424051009916176104784248744965112584200722324405568738397757642095899301288727884585592615453962332382593079014403247993754061537918558403331658745625992478925911435145846480131321452485367264864815901685568875531520658884523159569148008708796583366824846827239912569534841278942614251767743555246450448132108144230370510886092759862151712750113336745881144008183785769095139276456724330879813720618152673852059151444219566246055571285226407860491378192649556407360246860412173005228088902876802261613674276209578972044695319271053691457664693972010087075987234865773053079632974159323254929331633913977088577594663391397609131722558504808271604151949948326199677635203245648180789536980375468504487573020161052185005875586872308765185885778282130922736699416221094793157961575577023279332372909120566503180883847143418742226721895425372202596086323445264633077366343848305018440638524996801598631091296885120373350043691202937639748673798128085893292615226510810731038140619970873045568968750591525755288561643738937847850817959737820794800809472071740515794008721349370884549470123663082865274528998746244773383900460941503085199519441671815888940462759110123095178026843568534512299543091064277478272048098414974629944382996312253177072844745027489172140730865763598623185586016532095014155772305974949413341942052641817654373749190681996860029533614255481606725229776855125771080583966588023912721894766138366713700299471020506426276769873594473618483238019039943413177427493338997929794484084322255637918279478313825885400467594514056111423547500741849376156725528849126979229898306013664138645467870088268734451264581451920023005280772199280814702631528875159282703341492990632998985140351514556859912970578195268957350437325981586605795590503035583222793839881106030902075558878147573151851917272201486681156045106266623756471733789412872694174756353436052548861616129026658891884254212705033600056523811891453602672053045053986520819569591890315325376128142651918043381646455717742642038658557796396053910763882180124702908326909150903957713205441226445956517157862692920929853231129354933790118547381808081272700246478182985143530600028546160289960064613852264852008779206550682603146648497587030317571406157766619354749083913357340964048587914265641481994146509645134567769627445795138642739687435638555173701832310674133326249636799681821425204698567654041873034583756068987857060321526169407825407966275524721002154403549096427232872082220930356577442709695481957390828358646373531766219724076334849786893961474628182958900557685094629277557351445636745103308976)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15421794621538115001200537581188844190675886036698181523734350391263667658039769546514,28640545140307069604022170619494166,28558900523675365833994817802092313,835967140690066842693339587155652469989094301820772304196784439066,2337482271403306670638255161116,1786179843303396051188526189910644763317552980249075297410283947875779531896307515,35421207493800379334492,28558900518836120726619945607937885,5051706990868387279947214728715030454672799073764658167651,568963797081595160227451683540440609834559059661625844077954644759806062312601993481395989021164562399077,15421794621535464380120771518809199383881046929247740568570736877039944171961794543462,329669071140176703842412333810634571623,6155076841893647974779252094768609298383090890394709376872,86237874556518522852129125224779532046080255049578,706460305043346082346817011255782284507594742714449794,2562387610757255303804187217226484010157581397079272268689772126109333265172310221558234673944806421957339661040449863555,6204263375506927920083743500337184641170949093554137972637,50825325646991137737829787209137856501698492281488525027295142,51026462669634306120113310698068536734556537723143544806162397,5909982327485731713081634794883283372926010693858963865569,38182514079272366343782350050306608199788180939299880632106222493829238293810623919014655793106888576892280094716,17363644242920512623127253035302910,233964573709812878981136875998436933631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 988596823560149492486711277991633874306307354744482327081354932716710360235355809066946117744001077880151937105350738250173650410654216073992809698924398833886299292231891269632060279686596875934658795256862358249344232844283190110072886578086142527869308233887566326066944842917590225944767579221241453913549444883010780703972502802132732188779566221142227138253772731711964267404518031153760763882738457593710175998342815410437658933461531304804010569652427321068959349304896446023108809725608411691745325401293089234598909172323235045020600829420588980692426860149991281736396811407821485365323294174951818678885866662868857633115325991167792410912274417904630522182474546737192533469452833950281996158331446947877437307344393934408583477761589577668277041350903289737786417085193248471975803104907870927821021789902493654565524702152476278693594410014242006562973326887896177646213177426633095187528855518446461097322782202607383192141134825254518272949523407339649039268070711557233896387833758919686047168486724133256206467679824745902830370461518079234477326906958746822022492117737530419421268157189250542103819131261025134911492492084882969187359259631985334363958512078223871521995913455160104529015460691450426202250621499576037209515343365355946664743482994489902109803366759647877764180438390870136934615463259163103842095462044262716047572332504228179527359227256870797289631270413512855064765204495133795914724681626651978238488058219447973679254327306256046549205884985791094129984476353296974305469971744483996823701782320115664697733630247122946443057800955417198466652407423880563341325145825072113498571840375683015459094014659013023320695207268493045952048598032226428462266004614062598235386690166569761311934456256269311990447323650869304614184806323696523405141866177125532566790610601885604057793499402855171209457619378498881147535816032828137081070740625590879351320711117905662195170858545561277731098387219535017189359264649194956996460624940320955723286331479823694072858232333318114604129171577107838499810092521546074172980247322587172066247270792815178798197108191223152871169436544980871192208774228529862665579928672036688461632451194782051109745024974354219508110624941971737350587209481438880958430377642627696590786649463503798376566881772740835679183303474054074658163668760474319379813721863593323733923409761071171737826699364950002942597896969921310557203615500293914658128223535413290879807274555095432849456893069635285939280356881427764570923269621651669174695677988463508367044098051340814698639105298173534115031682649650816427309284221277015678624639405917589270366902143534852575874296721215061703062395844213548902910006156253295297974670316010089896879572240025457316295127120541496603881867087750259795653485171739209079103621410798547808016278886533726209441449094786131767578538960085111770153289678995343644903137003128073579204910190751438532571884)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [69453588510936908903717903831978416200924004332227706312744380726322554812703086314402982614276358217,41216391921710319635653171937394762,3486190284213278529707221991500,568964071288992005166410987909068495562471932999499018553761870228165394760405737802362025360757035745392,568964344695332603041869476797845158107545106102812833352665840181242007022452149763396569340846595490100,568964344695332605530064092146718582424134722274829307316618518020117351947664821932109901259255102685603,568963797081550330017252116382011877092887828153765510311817055980076967840924326932377975344297886728621,568964344695332603042901534471846885346027382879430992121844587109895350504992865226073349366374260130246,3487741284629343884587925692359057620075395151222871682375326405092522506473719392023920523240476829487179013119043105987214416939864612290990811090059377361407]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 667265633597202829515967077264079466781608165688275238440268706622455491966819723570024144911092601341937328302426521524389002551535455126817546895071638499412818522359167437660405781177895167847153319465168791660166582025573603378562970538582146106299633617389136499783072541403220561246857862499437731162717428126946935072629626992012595738899228847475898628396505677113669823563159690188387974482529782751818446712585275119742793225113653422787686442466318918080301810758601058947940266573877975887943188438898332232429037344240192244703544728398611425104183310947398674545077522894127633863637005091863481499401423036423497414625530714820704581679870921531814999888220645026222044770915430480444926970268058113980061678450217325358639374646682472847574286209590520187159551339233324419941379344338658944811382511456640588479454096388854502856687665739873628086361501653510025028161380564596600931554455314031847623377097428593233962018737521819493166045030333524965610658863467643694289472191650046872498065533097301575262680338033533247227926432134950062921262829729887886859715391662889984958587432365445728154864143288667452765853548163894439233074211911417478455277558475233089605969467939738211424537163055766605051638643669363915020726243110560931293259546315513239037169292750844725769438688932842281702560978034201949956691842978203451466683965108618073281319119592712350215388977407880371087260613291842296857992304022149571417811337224829085786552323113595678208851695754040064139872319695322531040911005526954078977198082585198301403808470056273861673016926315656175861600265639594227938312122901584472199154930903827327202628258618276196139789346487350848174742698920174289596707503025226123267742664043853047840381457776112493876458216982756460140989363776624641419309358333121344343119705404724366357981595837828307818137861905379714880550582011494715022687165608040353907899991936316956900516604434325453204547397578670281324074344188745075971481150511905062434821633094911174394729052965622495969631933546650468237337602664475670710292480810331886065833099123008293935628409698597410851678938905946285862750213955044573096590444242232698580112676935142535689217545974911410317624674886487195594046735776306684881848405011700611618407337706666564290212373149433456932893305806568645255061494907164422182739055849012155269506787360052103034488588649816842819720363041536453203702462285786167705647394969617493724506931940548273885169982958605834269271180977757127889480399729468258688373131030956982266733772679800497939354740359731218303546805481986697777246261416637624968277384130312969254245076376591150736183013506899111341516716626474966356849923163316271876299523643635793340682577029005867874747854507219192177180097133897738995378718294220687919558469879149496721069812042016901777999043076333433953441308348232515284376556)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2548179931495657074654573461099892030685718,40242836246230733380850596904026673,40242687682544654101367361542668850,40242687682541997445961574196560435,3723877189608053087095567925815,3486190284213278512113425334843,141578684861917544822378289598755258944,138856393785606277432975212465941412166211096691267,22433420678802275156550,28052080944281114212593567094322604892577757546932077503589358578291556936,2060145019929749903983484879433,40242766921587500381939851376312906,11196226480323051828628045859867456637720183371,3486192702064917745769821258320,19554471407518985271453898510123605,34401353679211550028561421966033499,3486192702064917745756935864924,70713464310026627131724868700361604713253978062567338316087904,9817805478955536696142098290229861,1137487099211262991619707323668681674467907830341550709,28558900526089675518200334020035194,303082807254476418674640548086367765119,2983762630748937618919482424037314317107848,1677031144117637724188045614172237681771145,28558900523671824005096066573976206,305076081390184352313282964332097421967,26936753373896624423361110571664017,244591987919657472651088181234744345234,41621425985500549017373411233088147,4912455596463658589289255060124,29856964820280025507363197721952929,26064148894461866621297966843684413012641860898353839531920667652446077604,14553057721678265773584816880678148673557070923016394379529144363575483640020192985631911437779631,37970849813664483375029306637566641,4268621585320197452985866502836,38944613459446990122823533520863933,37930847710032398238398,22717804208451710937560003375284931,26936109651122743585088175274869445,28485177951590149636809,10691958093263943926501220499410545658641550913202723341002,33208120983173028496082,35569592367023072592595,37930991825220474094295,3486192698522926706437427053275,337644682533519256659741178414418739934,18256228812486867714883781174870751,37930559479656246526688,2109692846564936687389403366113,34978143527394735669986,2765975268563158233810025948844948529464037,38944613459447137696776123197276902,126335341539640237206411271475906846818372858099921318863776563578825214839773485227688679,33208120787447073850088,30506001937267399695828636403516137,30506001937267399876005604162716394,126335341539611287196372028019870988205102974722568699192425086804171249219120846975648491,1034939117892554950262369159440713633862420192222492987262632651155063883819152914742610346732,4575717769086439512511479333631,1366734840804053956537292051786639048033026,3486192702655213575921348297478,1679236159914102877606296427276954150971231876464263945,5566676383183356176012648118548517030748983754608672883472,33207904783974449824529,13462135316457033505629184746775614740239784247975930872597,41216322563213474194442350834074392,37930991930773590360857,337644682454299560315707180920108335898,126335341539640237206411271475906993946927170288287450600371016990381117677534576262628124,3005518764696669303458845960068294565806877,37930847780401142416158,24621389435348732077344247130502953082060129055,329668097495384045733648566969608815392,40242687682544653741017831586775841,1053678749320159694678235250336794163640792246964044578,20771099043283029592165271160341283,2535534551181956405069248840486,20771099040865030415040840741798695,2535534550148938741340634202921,2308645737199094718235925352731246366147370,1911609143276356205338893599531,2535534549853646707775576326956,18912425890436586050911992099967707562568696621,22124647878028009432610522655014943652366107440,19554471383340321161084750833238835,1911600680795654940527782642484,181245115454917081856229486164069370977974768747317,20771415959560306866274713054331702,22124647878028009432610522655014890875807974199,20771099040863849787360533543502648,19554471383340321161084746806707001,20771415959559864162431345755800378,34401264526974473646414918148342589,40242687682542145344173349928551230,28558890620151509451813686522528576,2466209906473001714268903162689,3486190284213278529707490427715,28558900523671823842946676698170180,28558900526089675482175947128750917,1257825668947667377452688720711,1882543283019022957054228815501845421247742971380780598505717056281632449589527373,27894738026043368129358,38944454999495332574027354762494799,36159455849409736721232,5120268714971372010766963163985,431060048281340003435027335067329630413488736492962652,22432988333231605138269,751366040181198355249445651310438463997031452672377701,1030068882744613087672879596391,5070913132336810586925625688936,37930991895589218272105,36159744079785888433002,36159996281365021180779,1030072509964793883887432647533,33208120996367168029550,41216391910833382162625612026069871,27894846112434425021296,27894593875670920184689,36750328226073862062962,37045439871558485656436,10385237518433897783729626173457270,10385792121615684064395337308685175,41216243335055682440810580035617656,20771099043281406044466639954101114,337644682533533763769576553964515214203,14036685339096487350910137165005692,329669314529122171988503317267643745149,2765985239882804286623818176166197327414142,114988607486937961018789917805312066431,1030072509817219931297756234624,17769450995297411640469968065774465,19554154459810226911145476886217602,10385851542737865000632304926311300,329668097495376792178730826418002445189,10385237509970236454821899312677766,1257883698124860639201553138567,114988526218650262012145631227605009288,319035490404367171112593846004146094986,40242766921584844050793250085782411,2386981745434548960166161269644,40242766921583958607024935469171597,37045295756370409800590,41216273045613673666662430986060687,14036685310082267680159035093009296,2765985239314817513388170656539887715074961,1238076657496312551606000927635,114988526218650261864391506063652406164,329668097495405808612064971131521188757,40242687674078631228906051688055702,26064068012975758010290780044773834694901962428210755759445822516396409751,1030071300891400222110581834648,114988607486937960871035792641359463321,10142403206371126095473237201372058,6848239524921139520844456080760565150485994178132939938978927072625563,41216391873348564340362195088556956,10304662483201372620683320763204509,337644682454305604944805254065981866910,2228529045707235120633845760927,329669314529122172873947085582260356000,166835882852636491126888916632782619553,114988607486937960871179936418616689570,14036695228109691816591184771007395,8438344098112162747564376612684708,319035490404365962186774231374971388837,10304583255039596280167264292553638,8438324291071239033574798873871271,12457177434907264756882493581137387314425349610856776319912,10304583255039596262130870181807017,1238076657496294537207491445674,329668097247779110258766661598231249835,329669314529113710393245820771149398957,9168510842633811529424317878387631,40242836246231324289216501672100784,10385831774387733035052035771843505,303082807244587406207630279030216442803,10036277337309508370996634897422416371295470518,10385831735697236290382133950202807,1257825667914451500360324924345,1677026496120563267219174400007322886521787,319035490404365970009328704911640740796,2060145019929479681378708112317,16876678292701649848690133898380222,2060145017273148534764532679615,2060145019929515718971820098496,1743213024402977350323561579457,2386957563523289040529119527874,160191365585363553801958529909687600067,16876698115462298999028109139264452,2060141394480546692171391583173,22124647872707852085668490796939702167270867910,16795825970994305611471315230278599,1393934830279627669643348809082270298686408,2060145017715870166034166367177,16877015030530797631132329203745738,2050240292608198564244928086987,16795825970994305773653678373749708,1594632405096063985765904171981,16877015028112355696090513125426126,1426202437480633859230027498447,19554293098212818487381336563139536,19553956360384113174795457571439569,1990816752280565271432715060178,18255911872029598272850107732345811,138256507110296420813852592492287378388,16795825970994305251183345040638933,22123651519956468374645834919676395627987092438,1426200023318937977042495980503,579284699627738142619415015625961223722082634474080431799513236440,1366712239546580363954373175856447019926489,18256080235503637004795047330726874,16876708003262297532086269615031259,16876955606990470358136283273380828,16308770834673093544594440758871005,18256218884788332547777317101388766,14280401111625078535134497322058720,158859622352872861802435217420427215841,766335104433935867469583430496396955738214907182072802,281816538684227137607647391347250873315,19553986086660648848836117639218150,30506011840789780536657630504731623,6155190601164376991564922722807249567916256227334805898220,8478221253775263776923389667756245209205898988077641211071594457223662053875486902121147654063086,993803584331349173352311998863118097360033527039116273,1030072509522072030516449919987,307732021847951258770801432910556152820,18256080241548266697495104807617525,34401353679209041055179220847969270,16876698115458018921932099970155511,20771574415885778080750279213040633,40891803995050889471722377366324219,303084186428627369263987295463271941116,249905249039367586058801637076544177149,1733325222779563420268831982590,137589296963945678292454703388491793407]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 50808986314418182342196110467584353959255126782758064369374063088109467470266613342082897631239435940291182724920244257612945778291625663282076820766630573557653627477872955340106973475477475078663539264909134188279754388751293832764828840701908750487517501495565696945088417097835061941960595895724779513454358065240859348942604478124114078494604749116976480629282476654926731293996389372903647356302422372047346403648877945401105505112948775108758024785705832829534139287399055671334495358488257030768355660034208753270306298375732766739279459643319046818652245501957027547722001617461131324408169046978868531183883703082825391771462157988505229312866314269867202790592929067564379645204220037895846867209332039104311970912574802314942011592899358052762907425830310468955292935925365473961166535996432104471100672653789062260658776436834420748716334842165498522512387310020543669355401000235658653226380611583403004930819130889056550623696652195247748343301479858610555429034394930911982766518004540708936137053790748069639437281952449717235915846370133859313570709587297264072357212832155846208710519548484398634658981921567085409173192555144445888660781704187688846165157179983576616145826994984324268849979732738723611042697803207104009805085052657971254228270656663212505908922336053638498728594880936837858563250730081862931461327780737540042180317252462556971531983978016255176163179442760207064660271524926337245408822416737340007521419694131253867966565552024244731319024695919080178648900263090878153132822479857272247813687644631944669958543322981921191312533717560457766433402723595905898474826858848542316927842793702589438514338702671509605451857531967921012875669491571431832185813918023116551862450811122215899637927049219528666217736542742967589407606761787081999475939453734167413522620464441678451679562123587222382389189904164699732359741588623739905192938703667562444377837330847879560539974841252957517176241746673701850248934830416734490736180107095879106742125733060310290321779530252298536054082202388254055913865846279117818349681808820271453573337490734472133091614912880678854313234438810405585007325910254752435380385077247254979208405445251362226994165456685563560973033469180736148996021454820921107942013910471260622026297742414697920839684329897962496028675099473759594309613831043426884550377404545874773273181819836979109590027184045058627883850778363205897172699323616394549178698832044537158747878242457491986463843156204476118703425557958688622322240584296775472868915637936874247415556146673254052806546145772738080124694174443485631246388726714679643038039791859006674484962606078612218778765155062771096183830373889168901810200565488423771345059368525685320226592994310295886718228406407643215369983017145390963624530158460466758892834560854684213553249004928427530464733120888808912177215966211837387089075064828869980945152450977055608983925631055390884685473615684895607001041950438950589466365683246345619151592868597050145793127003521036667555595781345081181030196798979546691943081690017819639181804089901649909099159919775440544914558634338610416855238903390023701649348628101872168353405995205670390179011740773689716897085802939153683748935762358048082359047466529789648761387948504552989830452157570216331328483590922356419973126499045374674126681756055733735760604408103904158750657636763729590434750808904725430912986230758369176847154601597154814308450959202232584444119581547670385113199073918325580505160368924547493577473201814570556958276475059419634441149504413266468942145765904290057634500567994627055748949149286714086199876017545742035990948798782451315355428200452645523726670721614658130815768687596964182454629045968537127524911661212029722892051892322852469257471571875263746375042110567637859240675745071143314076195457470910849800825793940980538706427293571817691323316950902905951935578805826529481905465351962744707141070141897237081244222196051129074838691750934770413101273711227479536331511116889831518773940236947362857247742513031037968057899840196253407822861092633461199248857574671553701040447362072672850182083399818034998398375646045225784413401636609234278097020955192461624997258281432564666222702341054359792876163599084733549373976090314401487463196572093667317910068228194355962380668116760)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771574432812362868853365308769281,751366040181198355249445651310438463997038049742144514,17769450954189063544805585582670851,244591987909763624186192000229035131909,2535592581244467261746941903880,1355829187359520482812750169327888750986251,86969473086653667029468894638366905088780138464273,22717804179437491446957286592463984,413071665744232593445693144957108376264306676200798251174898812022,30506011845625926032568558944961655,1034939117892732823195031590838709035751795214748413207849360256054676467701226307962745767033,2535592586705838500459817059450,2387036154918914060811007280251,2535592586410618535487403050108,2308635765473929265058270472527553338295422,2535592586704703454788411049087,20771574463039050188133225646900352,20771574470294229428149810170020993,2535592582129947014878112367746,2535592585377168447026770855043,2535592585819259739250352571526,2387020433717107794705136600199,2387028899739980256014991213704,2387028897083324850227645105289,18912425885119998972566907250276540639133418634,2535592585377042346230762030219,1312283014090218242402393209221014054519948,19554293119973778622510648705795214,20771574463035508359166318118290575,2466267939044485913588917716112,19554540717655698586675468476990609,2387028899739619906485035320466,2387028897231223062003377095828,20771574454573913101669821623944341,20771574467872097117430748182856855,91719353402539904773927235133904746115200155501721,38944762012251852897356971795596442,2387028892360922129653771650203,2050240292607766218680700519581,13535638234659092205241989740603236411585528292191528141987,1225154774826340323530076837660871300236453,149554945094280082065559848312059217084,1034939118742665313881110101057495540694966266269706117801735109483833599833234056664120935613,19553986086659762324131323880916158,9220546852597615349321392428715823570864161927873434272962,160191365585322448404153068174176699587,33207904513509890311364,19554540746666966706270988730483910,93546854973506954994915663637617016742925465830606,2308635768394774523439911982657239289283794,11419250252566931770781377911147427341974127828,19554580338991691264243139458221276,908428601441559380768615025889238246304030544741982873116790605022,2109658992509538397338682901727,24942610376724702676192,30845568350569387115746,14199400225018742864237818748093668,11115879665784835340019556634182885,154930369843427780162522978261116411135952104834278,38875138132831876710425859262585063812815272807025570998413752697493144811,417984559354866015987268314122541964293879649738166762302222655418757779309818,8631721346824383962305297638138914623973039109567657821438,760293816666267039733124122436510996997803134168379026295161898243,28640555109120595478054205842375942,35569520300618982999305,750416771756576750403823570099534277983581925782828607989755790608,976644644427870461183691931153938966031315138999683691312030736434933204900016521848250601584483164079383,93546854701269091996149197597714252322470835635494,1860308495297298378662064018718533361058053140511163530711708384932395597858719104,5909904499964666868616462507002473078495616000661329134993,312791155722771952282320410654135195552824342457756901216587194040636385308635764293066456637291963451574274914108927]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 8059322914692155055748708769081042345654070320780642132065807890620937963716515941923690268582614935083417801033051308166544769048447147323014034863844402103839703597204265261912603020718466698123407151945415769820664065184296527483769299663072195540506346018546966608083332433893198697416539551275550348328031424891046135911416881849105892697183920198563452328419114617334470549087721946845069780644390554023023980644758030078309326563783986926683832855937066337946235271887016003693388045785831583784092907764014259751950680360064861040365074155629820972988263240394618526719306488374611925225208285683431061957033360457074780171377186209412172681670204689871024928201300114355985403083929748001939152000585784809769537986069341442516728554841705589548158491551432718602171965616087996193965589580124699447769160104213448487790878328270560283435255202857195930130436668201317851354793380309001938685608923860978152625505370349796976008027311880778752926109251417159910631684487458012160541821551656448491749742958375059041337660911236023736835924173975293288172151666447879654393721341716442728496641142964358696922341075741344662091387075839067647634767283129642494336355586140671471879756232213848877189612015798242017077504589655727751601125361296625092617703008959896011098281753695212739549974971372366614158831768203293511340302140279183200662790134628952428261161629474070484556904780033922695679394868234652454557890260451413012408782142758101800697628767218379517934414559260335348425703130759243406359288488456366850309540523512554654158995314498598815088999317384368956378041628738159792977469919760869871798398704172934079352084813268589251647039164419758791372525719726459997513087356396424237148683669733075481825918386724662747752953719814285340816701041893391483070485214505760441525955164335083077617132916621587062925090923781633636532999219617365995931857824504900094779942334424321878632884532847987859303908061602565458408361350070278183958360029098177725628336409851093635066273531737440930456171420416123372324598168368487950268970591961657407720495168202500446607817371251066804448549865135382578163106158965883229657818305314693579471592144445904372494092347793501127036010957171363811822623456930389030666971002866517808625285087793113966712137821975256011015161575460549227141379833047585300141267626173062831950849695080371618378880484756229827252954415812317556531761589849797434446868140174436436818472682142047355588194953401669752429064106790505789364708499616655049470812379900547212948106419376484808892240413118513626644225600238771441271098663737043686976974674425535248608348333929061436993142798873296659244198947726487957070632273028192529417014905446754104424777435505491617152579868372238428925161854676471443223640640038207141430978304374910967003505565853097424067403137114459240116217738464592358885047742551086515742330890649131468561797368229463528837756310803156873703243587621599252426277158203816871699688657105973639801196743538712134120065742448212416624098573320576408664221402706108111570815540956910983117147695924809639890501018033076474276797354149523377689418658618794338083707757572107379146165109956742786)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1505452361840152808872506148510,32027421276050601658044,751366040181198355249445453213432415977655274845095635,141578360234415486071618646650701596377,20122250105261290923157007746746076,5345925186646294629496745712476491523672036870008469047047,10304662530352136132988642660042505,17363644250171410975505425225271084,27720662375852401138914616309973459137502590681843168392086327042838218543,1882543290307995027701720613744854581011351818028242773714819981434524476062680968,34401432883192596205320257680295820,281816538179117375482170691479006726029,1198462582880386551709876930446,2386981746467566628293896161168,4199373111202884625542819268497,149555026223918496524505253017593333651,24989711337899243128920736365397908,35374632025900666409102808116217749,138898899244981997111905223569203758624891710102531371409614094252470749872323683560713685680800253846,1393956763758512602914436763404457285797785,138856393785606277432975212465941412148612199729050,93546765677970686946960727665432462359004847818652,1125538960938859049266048582727226624503501832736851870,1305170665681633774773244347903806822272010463199479711,28641218584525768019386230357018533,10750184340468047047859177008174673371253458855,18255901968509284061869900623792040,30506011845625926014483791153514420,1350389320245119387620970065155448862525366,34400779250852148744550660891592631,299837365283146665667086264,73448575689144059954395820878790711063065846728643,36750111921336394303428,33207904660843374692293,33207904660844985305030,36997254528934325643971630650214343,35273831906311351683016,33208157025151838963657,35569087902278197299146,33208048925565031925707,35569520436958424844236,34388892651104552732621,303082807244587407240485690026943432655,10259578839124285445173376966604746745434458064,14199400235902617015631633554360274,10437984803371310940449704624253779610033571795,16876678303581687059374786375862228,167352598515650383520074861032579854116282375456725,31436800905252539320278,303084186616800300896886231428265265111,1713513346447682839760635185112,30845568346171340605401,2387020429584964965630153967578,1393953442067637859571796745595894727559131,281704658130170384090777564,15421794621538114650717939095303574330132161307021481794217975063488187278763174774749,281815159094112615569076462393318033374,6972804756407366298735789646738559805301927264566202125562414231577077938236625235115118418055210390303918047,138253748662965358906790599749817354208,166835882575316159448313046954746169313,303082807254470370060613257721325144034,14199400200840226471945235253970916,303084186616802709451366451935047174118,2535592585376537881480249591783,20771574463031375784044455466223592,2466267934911910791726265649129,19554540707981340046257289838577642,14037101257937091187628274021418987,2387020429880184928405155334124,20771574467867374714857490882349037,303082807244587397943326672479282907118,281816538297955991885722491421754771439,751366040181198361230971632342559891938062422556395504,40891803995049708447657125722310641,2535592577112324327131727906802,1355829186628957499554653143207486008444915,11196210130151411992129318538610008848088025076,303084186428627364541026205500344748021,5909877554623105873802167684112255932237226934731780245494,110892162627347379685932815141520731055036284954654981503961079,19554154448928418254548197777721336,19554580300301932857607170623653882,11196286334790706688280293825783750839715350523,160186172892318265301816236632651089916,3383868274427883175004067080365038564734205646999281507524333059721213,20156909243157817196887073172478981585720114995185560380431112519642634316137867364350,26064148894461866621297962458242869721594820115352423216298994913105266687]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 37771539769729353131676788075864858359069870540589385183683843145568475134633677641430177998110825882989073162199307226079801468028584613604435688239585721509494757041820963741904466984571847758125357961228799582775196161855594557623138765033890278655003138188512076034603122831177504591700273133228384146375065342603015616538443231859091579764013993891322512500248179836468116044047316251040166028589284543072581096780430731002219270944916262301021836800176724419527358190630061604861237826704245584888855367618126875777825810878186972067388984739831596324132066697219189360453779198191717016524457371479619774194912965833437505627691971895711593036901539356882930030193902882070929072834177531428897618665877656006018365316113931635762610813641224091969027880219354269361542085047819982061472631744345218921830999455975344353595070373878287658890794768761368533606107648407128672800090123301259902855456157837922913044207745235974719403267304728556988077039048356196337913395477592105711127028624382457766495603616673501938519632929846580152574201569530316013057855736788793312579631449009293636405668775848344388677752581980421233035564533480107282707450696545854128470543605199834618079390145327571090314418719172837611760428073248951255119754402942093642143579049271623530028153966028774905604355719619067241158358674452298985223925135263143427399767268760085703324020234881700000327879675621768446628459167996811861363194157863961884101225152793982386545755499547072301304564642255324071684839524819681639212698001843157930308125282940410295048123587420073699485519621183609574707298992087134534799080666613497099262678256267423688916227452305211989021132829150078795622817518280350542494269179439765621115837974169597372021662363713459311747706810640980534926765678252511612392499476960614340061923300970090845633319989637771936271582587824032006574580825976384564831106578189362985291624965502087363555572688176162976089457041540605349291905562902978144615086416162295718165449278974318035658345368936735256714233252423747489426134355331367456758672107982825405452174647159696510765390898962570159265203441374295417966486799671149815566194297224656999110318132765989032330185223665513467074087838515458997799721020098460484433200449173229952070305275263548387155102208052034287538672457844622334267491333752090654146238837648944498948135544941844687521688272761522574329368045491274197721464166912550570920776572314875605375556235958550522705523720326659755798046707330041817109749764755622279614849614377815474229120763464550563683413110667740309266137601604754191831546412809963825436380489492396304382530629198016819870817793412984540989230003710536186690538479486218162964762713137039442498995427735658246245711254011739497571322107960151378290381682891137566393756286208900078899819225746229071047226020221745354414104106346149997929492824386023356229249830524679154814254171332204175813964839473405427528798223999774339258375738921402255314387964720574242703348705272471505345575418535349171327223710735719024404248215209345819057214761027693152076403794228844583393239669864279770653021247120666188182444572704597162126302853145315910997639144477536848146653732533326137823655586204697066645122189379048699262727842462376718681891044866091849216)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28558890615315806191373968258943097,15578148468979770443927650657159317,126335341539601336313703196159326775076571945958741247979598841683880381300990215423379670,126335341539601336313703196159326775076571945958741247979599029850766352678792000090261827,126335341539601336313703196159326775076571945958752145656214928216671970888755985130834428,126335341539601336313703196159326775076571945958741247979598911008522581282285609774336511]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1891306798887968268790746116375224769311168177951934726115281014736637411768393544522608742832327905706194546261872227830288242577848606789154058679874073968145066401446535550122587471108802390910848103304650216930906184793430629409211120126081896356350073633190266893297512856631032424263990629976109361296785094265848578774000703089471920838573896910031429275976568562321792096726282884764977056331565497675926528879825681435917528923229388335485681452435854539524179868309633844435212781147818321875200808761791588075609518353881175489628001682713416170088745189644656071551167035268418645185248477991275931036171112806798692310129063195881723898066340626629530875280698537495790747918712779145671950805059294721442957356775147094793231367857822446495865657108416694968868187544342958006023552440368817297281774299113915542056031472977825870532896071086751720423452669163478229780625488166784659810580378930867945549415335926604723880419949338368226992438535114053271967227444123379056009031143174249055866694737124824007667423893739191747543104967968186870165358478157059664387510136485148963606168334000468669112785795533587903495670984460048147394137153833244992913673659301849946006673827197580264292539802303841310486483756168868367065608967149956648115979860755520101680985910415231078752491951652371779175337703868662353176291047490089046536363434289262979649084958958472418971969359298886952281024053579940203584422361592927651332395867765541986084903183328868393744010966952223457572668046675555820547159906414617309306386738106114772271479202123624483166394235209368029990178919791478324635217474059516961116313432718889454090442412316623353471008179821127364948973371843224522696198170943337485466709781801695212850337129923264955176168611864127413075721986624802777520423661474709451433450051887233206993451151690380797699264668829504910515206924612580357478245314912871866893516158235497905768572313111075062155152433950976045991102497574065286638280505150815889239776655314938166341486357196165946792596058395080710878998048317271644004455307656009186271328346576446518095667133243555027960953554227457005703095498429564496009633141356507746752673742534359554266798371799497619432349873419644931490977547337305211550704763984053674203120507719622075383429406192526536442679155130482917510454724303665969797188145916124641931837489743918114947467416899443231527434590288674537929307460625438765451796598655886196818051129769706691629578828959728050503408786226355304971105578619678933529826993149056109633388926370136656934362705926002802321793058745794939329387972690475515920122115127234295078362978429605911160761002397536697579076423752530693492048243790618319740055038747245829056998361839079079123481400795245661145973697386528773313148905850356355290514391205923985925790270663319213245247071027197143505694986910248629978048287868715534528155150)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [15421794621533366249231347187417819223214348871916656247509618180523265463570495818280,69453588596499879211936840316399083766960694361764276302348933120993836662972234807470951946300541484,1034939117892414147081856582937204941427277381294008314345221991422769555145357500772276882148,1034939117892414147081856582937204941427277381294008314345221991610936441116735302556943764442,408133543515747789303618151393038870295976075118030126015276764144,69453588510921987628192310292389787113555713641407807236284618496063942694405251104283576735121918968,318454861718148772272154686956880233278052446896376163572365039007855960247295]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3010318222823425305647470033681862010422975618972991577373165572894088340339188826766183531757916978747549220022499618854262650468929667452846408813333169443635043059327325982746893893219034408912792973539458718572021749926880664783497216205545634705195265614927458480030735022648303159178992320433157290506805372853527563005350312703123978350166810956143898721771424360113468664265126927856349521861068651983496661625891493093293557639433812553181790247662162221656907896276808863194513074370839609637328174113651920518197409504279297649205569654967998073932175268384834738455441600378619582718797412691990320807379878025601646119052347289010413988113936959459357161106467407392439167258104535596406270551594338208173172458372873024203209395684225293360485169045095414869425418749821076111020751450191327779209224026103877998948364161946949547915186366362763825885905663145218044620921023934851784482650162315377205673973009290228494308642432055450669150395438888894223269455237725947821386473452994262195391855305470726511636692222296834156171059909162612919219458979118789140324532022397534500278029348176687169801363287029716960201788376056479717584871527726736663962078361576454781568381237944372577796266866194456659759192465912384230814317246324027130181450742849635069771202182033841328224574780067932127737673022173184054137726484636019827887572623472244736681622040519929874202703181181366243983941788590802711963772928391620144457920525605014674228837500923312836033745397690011797629205417774959256818895804131980856934555705809385001594235742038321401231089533573201665660592926569446433907016956522068419478005460375030853777388829704903211488602310851764725840489022546276966214931100587741333515343947917932856039026576272479931175135108489522374961685709368916099476099391815968896716785376513793928973025540251615441888985699265230577857662246845834583521471532177427130471674314998689086633340373794321739122771702704493933351233390120997211414610883942028904591303711853154842026983052292826023389084549339220999221686242039221732460243152808596856463693191911557311850277416945749120207656665808446498723106215063989933016295297646352106552505281982018663227406662410644103390787694593692589896863748373762317074978922385233783081439001989272750420777824738346944473687491961762712228818168494946007850502798898342820762094169251199915796075985587408309132779172352915389154123486293944519249822045256578061438098852403560969776685439250272952876014986268859518994940245137060046355654657213311377003296365630471507148262464921710577173293181764218193561048282823899816984055321809753783615607949149283907684596031788601007701076369065035063770039658194034890094393545385856788902078696121238214576979472099819252107053835261430669671798198369567460286591525655753937607005377087503673800914869668363555821168044753905111051853151393882448340832255733492832460511116725450819538970931870554704164889574491889186)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [28052081000228269161514572527591557099527674686621237808266186413643517317]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 390 s30 19456 (Replay.Compact.unpack 390 19456 733876627442194163695204543135254723845565369667939883618067433674707374096585057842551938753169909032577480420299822584056668261297363441843620584663438526650825435058286273617498886709372331253666546196305663238501855337048379434523688887522841455854245920357387840779044375916710217766047534452958147678053900662542779072002661612393441672698870135373539616490111555867653259936608096143438564189867223675830706567350119473663382510563382070349823166798100407895761952863155963113248724459705374883010797339879238067262798659266166505621711867757390928136569598011347877562211632905127082925563884161271600763664243017823572848916809754348485366241409677142780280295457955976182108187916410176895762673905102920122238244117593702819614486101634274790261756091446936196074253842295267169045826151615861375690527370978792863240014981271931932735133785971136535171923335764019026576152113764094811841087653076731479184134284608220641921093176209930033220871175492051360517744395978077807436625242023758896813767564377443909172074872711999981470318576318591258070770420910918860706905856962756348422086398416835303256712761735169678411188139977228547854753534888242627957616620889416422905428121031412123072163857082351057814896811382652848591024225830424663310830890246807881079750998032308053647053917915711670944098707763764106977773428202790036933572650022992270008938248470684729782035664646344418434495674632495944585072066377571894836476103977422935986991326809354883991911081676694193656416900696729609376482010575906537120811038603915553720124067377438620680478594681505696853222884006984967149508334776396647539564001638834376120979789590675212599927463533668957551768713390064557787623495974487707487178085409928482312833476914982561746981553843198809530964460679120830096036642005770716951047299210111813212743446064501830545793650403040426579620201157643981232423896553486898266740248330282978076390323275348555048637611783307207609298959414028478375310212087473692597071161089108369903480722331628756879747744481476204433140216504731762178193662913407025740229173215778447689869877727070071633888045113157252963110377303421524426441352974138486193465783489665990842811574718649175751340291318324355737777)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518502476879086935502116746340921254534905376608354312 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))))) 19845
  rw [show get s31 19845 = 32566525313674753300084518502476879086935502116746340921254534905376608354312 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518502476879086935502116746340921254534905376608354312)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518502476879086935502116746340921254534905376608354312 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518502476879086935502116746340921254534905376608354312 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=110 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
