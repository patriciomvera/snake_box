import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004))))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217805837) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4342031))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745549)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 64327134912533) (leaf 4342037)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 18143619768329)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84114854322197)) (.fork (leaf 48932092846101) (.fork (leaf 48930482233353) (leaf 84114854322185)))) (.fork (.fork (leaf 84116465000473) (leaf 84118612484121)) (.fork (leaf 35737953378329) (.fork (leaf 85218258296859) (leaf 85216110829595))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 33537319477275) (leaf 51129505521691)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342049) (leaf 4374817)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4358439) (.fork (leaf 57727112241161) (leaf 57727112224777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 737863646672391243276268879882) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4358443)) (.fork (leaf 4374827) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 34638307680295) (leaf 100609542250535)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542185))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 34638576050203) (leaf 32439015923739)))) (.fork (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956063)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672799) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 35738356162593) (.fork (leaf 35738222010401) (leaf 70922862567457)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038))))) (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4391239)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 51132727140421)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 61028197556239)) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (leaf 44535523156041)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 63227757764691) (.fork (leaf 48934106603603) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 48934106603545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041560) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4227421) (.fork (leaf 4342109) (leaf 69825364451407)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801751244899)))) (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 64328209031237)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 61029942616163) (leaf 57731273482279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227497)))) (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (.fork (leaf 70927023743087) (leaf 70926084153425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555315)))) (.fork (.fork (leaf 67627952005219) (leaf 68727329415221)) (.fork (leaf 64329148440629) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (.fork (leaf 69826975260727) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 69827243696219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 68727732084797) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934))) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841393))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311358775427)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 101716168220809)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 114912857825423) (leaf 131405532487823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4473237)))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 105014032031895)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766673)))) (.fork (.fork (leaf 102816619602099) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (.fork (leaf 135802505322675) (leaf 135801968418983)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 135802505322647)) (.fork (leaf 105015642611767) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4555199)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4587975)))) (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))))) (.fork (.fork (.fork (leaf 4407755) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (.fork (leaf 4407759) (leaf 123709085573321)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776)))) (.fork (.fork (leaf 4587985) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 136905641107669)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 4407767))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473303) (leaf 123709622509781)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 141303956119769) (.fork (leaf 122610379350171) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4440541) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4587999)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 133606032564323) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 131407143526599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805190037703) (leaf 127008828350631)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 1208302022488926717672722595944)))) (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 129207851638955) (leaf 139104127639725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127590573) (leaf 131407411798191)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4530727)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599635))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 4407799) (leaf 141303956300021)) (.fork (leaf 141303956299961) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 139104664527069) (.fork (leaf 139104664395965) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 110, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 98416558759961) (leaf 117108256710681))))) (.fork (.fork (.fork (leaf 137998977949721) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 138548129792016) (.fork (leaf 1204259) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) :=
  ⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 109963242962996))))) :=
  ⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 138550545711156) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 138550679928886) (leaf 12885450816))))) (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 138551887888456)))) (.fork (.fork (leaf 116562057658446) (leaf 138552290541646)) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2465803) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4137099) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23019520016) (.fork (leaf 24764350480) (leaf 27448705040)))) (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 32280543248) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 42 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433171) (leaf 2465939)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2695315)))) (.fork (.fork (leaf 2728083) (leaf 3022995)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285139))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3743891)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2433187))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2465827) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3940515)) (.fork (leaf 4137123) (.fork (leaf 17516838958) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 22 0 1 0 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 27448950830) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 19932807220) (.fork (leaf 20872331316) (leaf 21543419956)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 26 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23019814964) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 31072878644) (leaf 32280838196)) (.fork (leaf 33891450932) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449016374) (leaf 28925411382)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 32280854582)))) (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20738211904))))) :=
  ⟨⟨⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 22483042368)))) (.fork (.fork (leaf 23019913280) (.fork (leaf 24764743744) (leaf 26912227392))) (.fork (leaf 27449098304) (.fork (leaf 30133452864) (leaf 30670323776))))) :=
  ⟨⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 42 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4137155)))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22080454728))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 26912292936)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (leaf 33891614792) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20201455694) (leaf 20738326606)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 21 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 30133567566))))) (.fork (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 33891663950) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 32281100372)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 34160164950)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20201832572))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (.fork (leaf 22349316220) (leaf 24765235324)))) (.fork (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28925984892))) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004))))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4342031))))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745549)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 64327134912533) (leaf 4342037)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 18143619768329)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84114854322197)) (.fork (leaf 48932092846101) (.fork (leaf 48930482233353) (leaf 84114854322185)))) (.fork (.fork (leaf 84116465000473) (leaf 84118612484121)) (.fork (leaf 35737953378329) (.fork (leaf 85218258296859) (leaf 85216110829595))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 33537319477275) (leaf 51129505521691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))))) (.fork (.fork (.fork (.fork (leaf 4342049) (leaf 4374817)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4358439) (.fork (leaf 57727112241161) (leaf 57727112224777))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 737863646672391243276268879882) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4358443)) (.fork (leaf 4374827) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 34638307680295) (leaf 100609542250535)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 34638576050203) (leaf 32439015923739)))) (.fork (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956063)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672799) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 35738356162593) (.fork (leaf 35738222010401) (leaf 70922862567457)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038))))) (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4391239)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 51132727140421)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 61028197556239)) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (leaf 44535523156041)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 63227757764691) (.fork (leaf 48934106603603) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041560) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4227421) (.fork (leaf 4342109) (leaf 69825364451407)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801751244899)))) (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 64328209031237)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 61029942616163) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227497)))) (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (.fork (leaf 70927023743087) (leaf 70926084153425)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555315)))) (.fork (.fork (leaf 67627952005219) (leaf 68727329415221)) (.fork (leaf 64329148440629) (.fork (leaf 68727329300565) (leaf 68727329300533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (.fork (leaf 69826975260727) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 69827243696219)))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 68727732084797) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934))) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 101716168220809)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 114912857825423) (leaf 131405532487823)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 4473237)))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766673)))) (.fork (.fork (leaf 102816619602099) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (.fork (leaf 135802505322675) (leaf 135801968418983)))))) (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 135802505322647)) (.fork (leaf 105015642611767) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4555199)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4587975)))) (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))))) (.fork (.fork (.fork (leaf 4407755) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (.fork (leaf 4407759) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776)))) (.fork (.fork (leaf 4587985) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 136905641107669)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4473303) (leaf 123709622509781)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 141303956119769) (.fork (leaf 122610379350171) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4440541) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4587999)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 133606032564323) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 127008828350631)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 1208302022488926717672722595944)))) (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 129207851638955) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 131407411798191)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4530727)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599635))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 4407799) (leaf 141303956300021)) (.fork (leaf 141303956299961) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 139104664527069) (.fork (leaf 139104664395965) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 98416558759961) (leaf 117108256710681))))) (.fork (.fork (.fork (leaf 137998977949721) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 138548129792016) (.fork (leaf 1204259) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 138550545711156) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 138550679928886) (leaf 12885450816))))) (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 138551887888456)))) (.fork (.fork (leaf 116562057658446) (leaf 138552290541646)) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2465803) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4137099) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23019520016) (.fork (leaf 24764350480) (leaf 27448705040)))) (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 32280543248) (leaf 33891155984)))))) (.fork (.fork (.fork (.fork (leaf 2433171) (leaf 2465939)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2695315)))) (.fork (.fork (leaf 2728083) (leaf 3022995)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3743891)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2433187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2465827) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3940515)) (.fork (leaf 4137123) (.fork (leaf 17516838958) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 27448950830) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 19932807220) (.fork (leaf 20872331316) (leaf 21543419956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23019814964) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 31072878644) (leaf 32280838196)) (.fork (leaf 33891450932) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 27449016374) (leaf 28925411382)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 32280854582)))) (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20738211904))))) (.fork (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 22483042368)))) (.fork (.fork (leaf 23019913280) (.fork (leaf 24764743744) (leaf 26912227392))) (.fork (leaf 27449098304) (.fork (leaf 30133452864) (leaf 30670323776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275)))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4137155)))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22080454728))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 26912292936)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (leaf 33891614792) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20201455694) (leaf 20738326606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 30133567566))))) (.fork (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 33891663950) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 32281100372)))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 34160164950)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20201832572))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (.fork (leaf 22349316220) (leaf 24765235324)))) (.fork (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28925984892))) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,36348583872420101510567642270797841,337644439144631823594504201035474407444,26611551472501694385986224773140502,43974660955555465882030788471492631,4476666847251496850742612987928,180786690887054981592196098807461842969,2795589178279578608743152335584827031729545696354209435687,43567507215594198805125342282715177,206045106109574001498458168018311352362,32886730854116157514563312765433374896712696565806,25151990491887668129870123727786032,334986226631124635566015799560618381361,149555107611017002656281555317992886332,204715716399240931661029344854877540414,43567269502090665129625028923592768,1355834503622278357958254397286919171379275,1355834503622278357958254397286919171379286,4753999269073820604872522731607,3169205089899514502266808701016,139864739929,271180767299596173712047713839458553946,334986226631124635566015735788138664027,145237708892,110339657822,3644650234838908657026756776031,3644650234838908665822849798240,337644682622678749505226878858565652578,24989711405599679413259709092335716,147387617381,42269670743487100654289191162679399,26449559607646075569163022626820202,2951377208353343733151826251883,149531234412,129667010669,146314006638,139865002095,149533528176,136650199154,140938743923,129667797109,146311647350,146312695927,334985983202574757716887362800646361208,142013272185,3644632100508856551023087980668,142011240573,42918648374063510722972253082226815,3288099320137791868688260272256,24177731657999892822884622046400641,3288099321908733349556975440002,3268289863133344097525284802691,47375869029320258097284,212692057929625910616795628322530791558,6154882267793533346930356730734165266135311712500276596873,3169281252668872079474821173391,26611640623527778859129845882032278,220668398984603230484223859161219600537,20202993461656632660168403024515233,196739374274607258476056057037340283042,25962752021863400093072131648688292,25962752021863400093065534578921637,25962752094399687139706233443356838,24015492156778941549673108508283048,36348613611995264012430942070116523,24015492156778941693797094019338412,204715715834702797636837746145349112050,112546911607397776044286712184767738778019303297268,409775834246020334673376636595601720888878759710776537064666337535,20528264767484933079011445046907140,165503815042186733374693632004379283719,97708643541792084438637597717119275275,209004190203027195483829063202642501465242642108880671530757198098,30831758462400725410223732161384751,265862476172014914599720371987679809884,229802426671023643385203291116940377455122189521692325690420291096124892385719,26936109646286007343011323707789752,1807715528376092308027882575648795357778362,30550456621540671164859,43162096766047774152942870219264444,35536663516926062324146206993486269,24989711368122979023220606944547289,6106135753231162849120967144847082717930081684921183375847,1882541479289187467684151895179906077152693308200700111564702932159287721100349937,26445265192654440261366215010552331169699517838009553533982432382856568403322843756717911932825683040052564232961922540311039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2063957368480357643290932802284877322219168369508345385269229224358732060762664950223300854872548213624268880743366797604273278390818961586615140054774704859089761625705993202142584488702687956794355356408183204420934556971140876484219080114551674883420583030457449829572358030729266973218768141809730989338545656628060150882585211343780579400732787751995575892464614723936417084873096905246449247103088530736010031068977673034325173173450302008287144906153795550312133328298796958902503301038558600622435083550074584367180742919635698040004750513805227855009519214162479996994653668137790377607813767516352508817530278188460350170114227798500327667420683596449712490147289651051229165634768585616127892341546697317608098615193106421245052895992357872896723974050895245290399339635003094515611421573659915169014040664012859299320918707478919560931820363212427702757192056543297358139099118807842588078227314683005966658736652832792204675078180703806031672745668499041545848520432620903720439977066432454155577687115692259831423394189443315723399505571402540103736796069804088796909585097753420100503032617581148904813996759304489939987181572008493757570442931198935459892761847930916574555123705758836519429000411283590771784359362999569241737388113716660428631834141077679339705161312181272972276198890225149020992074564240608476502458419243850578780928508890570967921453157111084747120181058019322233677274646528143843363078242824760798052453177187359845379351320769101538322045687189988094908257963071094075692417646237388333788814851217131338507827525850867214447469061882760809726108866793104435100192882868565167865978486223492906384407892995190237536467713479991691809007504609398105423374589139190933962297494182022275911343509709665537462553844451418492986816838254203339571967130518915648378969453638039576007997905937889692467955393329066428126052731901484394184830012045269778453248648433625485649058426808266944611308775811643991987422996162729086791480011998671950524624018242446671243923558839310230088821421418780585846192365979638845956555682108495729208426042959471716115255932404256477251474597198013790358372106480284863827115694015900124378523480042837212064799610051712167748342165030876670543336530352765353569896593660763318637784729444365101804581268244027614832906439102916717296068710950923275749630856355971719435923465141640174523617731017897044934416065886377407473652410296539562282446661018177251137209545073725920018594273540222561227754376859293092604787181797069723016654776186451515602213486644794518383775912510804969956012540797579948876237399065455448422485805008512225113021525636830604655578939964875731145484316925463972713087076715818888139266806551735178308197264368526117509418790548828081620948542397258934687399985275564321506752564792814251823996172494595420860769677237538927129789963023942745793148108831122225192935461291285235398767457413709095625499060795700474950436018108666156699192379014261255935265954455402496857409243748808952645457378425604207052462211918780102066037219402682142305363401361659481366254313042199766476563862186141441960272573285082284873455635030)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290158,220668398865760987745790957904384791163,43242750948432238402841872903017114,180786690857339584946068513693184037539,29856964834787578064664690595205809,29858083935000943687662457752916698,271180037251692689122488069898568995547,271179793743935201531046476141237637852,265862476172014914599720371986606068451,4753999269073712500876392764132,297767842154862020708585894520412967654,244597423605431251003613933502228599530,2911758290802637286683556647659,2341300877963929563555027474510490168103660,265862476172013705378752852179152278253,29856974723800044570451421764784880,289791500535351403257753963260164870898,2562382684153591777454500220721593506942109082012505175727686793464800930383720708785397683777826925910788102783355687668,312790854687266088736746502981267704919811801710367417238693827207584785078962177136107672481331414240231180243931894,180786691213871151963536491380830638839,289791500822561956476607493682885169912,34887794776707811614253449079100154,22068687848796335998934887491474173,122047429718497046194311240301905140033911867413250,42594189297145527381072347183256324,212692057483966287548203083734434747145,4575714140242945341170752361226,29856974740725743986883371311043339,212692057454238801643915383324452229901,1247607274914790130219447103153628941886181365601771396410307375361645960063682475034711033857957825712910,196739374274643526250824648695112405777,206045106198739534249954757431967027987,23447356888771741744569669006988054,478950532729006328413018994343735838682428207727448857,41945152189828673927506035142103834,24016036850396227171037260188619548,1408687486448463336240141428848258506107578859325614995989843177173851058257997158444123795625367639351719834866277311118325818954525,204715715923870748239973569215937516320,999813279286761791826310117152228161210990778504024867,291121134486348403863161126539186869028,1229689316977367696534987564909081387661208201623894200131107462553935625094241187471664013911784968786726,947481479462964366004749837557457408617880868972328358733708835832497849325540908353673449759562472198954,220668398984603231369667579098398331692,22392612138036380899976930207601453,26936109663212001835288658740384560,38944454997077333451023074685096755,380176407275923842260080016913644009504578146004177716,1220730338008656491629304760376784879107850728094163456824589307913276821719260319689504790246565129327414,32453915510862602248077773164024632,25962752096817538833002882751959867,42837340469862738669863241236419392,5268800961895575607762986799938,5189572799381311270169442849603,43486615319706200879726026239841095,1227449572235189904260977087218490211942215664585867405429289275216168197332800802525647422726379950674763,1236408551203901121103206856340763989054702246574806003568889231620023364817521446307170932699466379137868,45110475893359959425771834543510351,45434994447018386152554990564086608,138791326545,138792375122,138791195475,138790015829,138790802262,138791850839,138791981912,138792112985,138793685850,41944676733798531495709248820712283,41944914447302065171209562179834716,139867362141,139865527135,139865789280,139866051425,139867100003,42269195287456958222492404841288548,5159862238438462143571863868261,145238496102,145237447527,145239020392,145236923242,145237971820,145238233965,145238627182,145238758255,145238889328,145239282545,145239806834,145240068979,1211771359039945262850528026664533833436235037646017003851907549746225290124799899908616993965612111860596,1211771359039945274787074991254511101995364146105224858684989351509421654234539675907981280273478700864373,146312958841,44218049870799285927118155486925690,140938351484,140939400061,42593713841115384949275560861864830,142011306880,142012093313,142014452611,42918707850803954107855503203832708,143086883717,143085048710,143084983176,143085179785,143085573002,143086752651,143086949260,143087014797,143087276942,143087408015,143087539088,43242988661935772078342186262139793,144159904658,144158790547,144159314837,144159576982,144160363416,5318318563466990818758951768985,147384472474,147385389979,147386504092,147386438557,147386045342,147385914271,147384341409,147386373026,147387093923,148457952164,148459787173,148458935206,1238648295946078913377217334031355164773694783612832798270707418957790792578961831253187523884871397249959,44867086978116139380684467528078248,149531956137,149534315434,1247607274914790142155994067743606210445310474060979251243389177124842324173422251034075320165824414716844,150607008685,150605697966,150606615471,150605435824,1256566253883501347061676872275902718998667947590709994549907331765501127548403118816234543831044254176179,41864200768830801872999792976761780,42269848960903835281478738002482101,42594367514562262008261894023058358,42918886068220688735045050043634615,43243404621879115461828206064210872,43567923175537542188611362084787129,115653545419053406296586808469196280762,127616597381139409817474135336864093115,41945350216704183943947613135672252,42837994143311386508185462827783101,43162037289307330768059620097659838,42513000181990477314493308056507327,8762595218031459531729805416698816,8762595218031459531729811590747073,42269611266746657269405941041075138,43567685481380364176538565123380163,115651598228505712549790953035593552836,167492788613715547790515867301322298309,136919246339342239578329906315002254278,42270799756893072633023721590887367,42919836864209926086590033632039880,44217594224227918884573400583508937,44542112777886345611356556604085194,45191149885203199064922868645237707,45515668438861625791706024665813964,43893095480028267547037878207058893,45515688248320401180953658309940174,44785739406633699313910045381366735,44217831937731452542039522345358288,43893333193531506056603218662593489,44217990394058842542234905365320658,25963197756440607443559670334100435,904926329361586094956401729940621837890241462551276120082934815162900731121335672126917822618412588831700,909405818845941704372284504127096339680064813908388318119555115580736977090348756056403566446231125332949,3288099321908733349558587888598,8550731803661756192331688195435425292459830665322066340565585314109006716054355645605157457341633883568968663,8550731803661756192331688195420603905037454192307849254484473261903788158017153653408106886588621002975056856,36672854840490146402280107889759193,2931578632419250345192301827034,220665883797424726302504623100560577499,2931520601028285667213412930524,37159692081219339868212979138925533,3169281252668908119266956415966,3169281252668872081673844429791,2614616409171798506208734876640,4437086614293784211702045217761,4437010451524426632295009489890,4437086614293820249297304687587,3763492480381300689683561190372,3644650234838872628229737812965,4417277155518394959670354580454,2674044787859293618926168249319,4753961791930654664802058638312,4753999269073784576075503768553,4516285764802221305012859180010,4516285765982939033117443494891,4516285765982939033116906623980,3307908780684068547398021354477,3307889435804919377075756274670,3307908778618033211142551573487,3307908780684086572792720856048,4991683760158784831759117456369,4991683760158820860556136420338,2931567749578026538715247285235,2931509719957967308410813944820,3248480404358026903089242706933,3248480404358026903088705836022,216680227991626146631373964474400740343,41216362200272439403626001102967800,5031297842006212819711761978361,4991675297235325671585865274362,4991683760158820886948710454267,4991683760158820886944415486972,4991683760158820886948711502845,4516285765982812925730270483454,4516285765982939033117445460991]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 188361782238054693062514479209561319211766512679687082459234504357611939374911124035186152513594989981065759822304468606563626811127567773869481315989231621189313929222398182131588940239863517658483860058957862170290111869562938162211259277682889002108739766407370062391079541365550621857763978662318736856862469720483705569059645165670977354446874252898995091463828200647198138823395853876410065341674300744918975812281705363469870525478947975147569532144924022552155572508377051051056673795786350252203427254765739261770647915819347506697914568025939995169773522033239070992915927871485425588886614806025122131937770388403214046607908516769971384817866645849136810500896042495114082832896994597337708631240103247388025225684883109877096787689786649531017062558461223286821775544947170685162152378055092165105414250424719119556441604125856098913653631720854362028906190789015505027281759116099728018680509591460724587677245694312125283289515593104162462127559804572927603460290870658331322536069526441232332690027672226360139471443338324222309647609357691262575627264934666253984210305234040744637424384932549373556838971301009315765370035801905408239642600592862058668679849284044900170607432428120457303024867349305878635866290133939692183398168635490716400709021701977640699127417053220264679717355515967484344443004167773999489735835455043227379761303244390498516847759852205463304145389070136556675715636903482376794229073740789308036393871766285872647860590218369275512308401276453782785784924478232653944478461153233735596871876305660369067045388268145872347696081262530337309615164379890881112161243186483339748250540054441140687383347228051945138048211422284079120089428367481897067171673022634665948061931859988902197516347185549883011111844377486054302150021029314179168436037843123007117776759441803925502583738955281622945151129672531276449825332879101952413968033611155615974157838881761850410212117551055693861219983571266410743854624266618532850627648105876816293136729975025324812630441413380364144676577409743078612100934346330930498296719994316377619960458944958683195008304757278237161088901753787739985898570522023204671704385348527934002267171937890160666926059295853217414185440201365519560466169059984318589656187029934659364091640193297478001570971119858656835747008022368124507294110448517214644488068766745950444047024466565627377762093839149246002893782502583023962904499415295172364912653034529298943224567138309581581886348265535379752917122807880276440567737162640962192287456768838993076668889393516960124908206006904490137917393277417981119386621623339599979379767892658556701787042883548775735479226345095208657463543859442366045904713201580929701746240411479948898276089679107294140543334108189209114973175153226168156881505670994025676226759332012284286887655581151726625969989075830480037808229382591759416176784329475352105779510116261470610881418771589621293290506566064360947709827280830746162498927628889465249209860401082599159702374826460155712024271294646849639399067171578737436009172424343435135269267937783844042326978049027189799279572481117067398429876917085655497875219852663061361680462275518513606532914761404815106852385581575236184319660579197894696792968384464753176092426448727211715079296600531198072230747982783333710263105831280285436664937420295000961391101205856392317267337624291647755911614047822645221139318100676303672575193380240455201053842362279218974629521071596614069366318211882989721230014494481907678392005202835173887775063566335087525559485848749353828263184292974256713262916001971635013722227978730485076864583913030556656138011984473206823701859552145555770148375987478819066787649641864716966787409536941493811932882590623827130737380693688837080476502847925737125977743383176949697004953898933352207130299013886524041337554479503627760405767302157449384358762460385271132972019442848501364)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4575694797429831507103957062656,4575714142308998702820923479041,4516266421989107470946063881218,3288099321908733349558586053636,3288099321908679299764377228293,3684259481425906158219733636102,4753999269073820613670764811271,4753999269073820613670763238408,4575714142308998702819847902217,4753999269073820613668615754762,4971874301383395579727426819083,3446574990340905884941785371660,4892646137836059539611008308237,4714380351523042100809141457934,4734189810298395324043813131279,4833208089955706870690890388496,4595523598870706597417238139921,3406956073380423191238183490578,4437086614293820249295157203988,3169281252668908119269104423957,3644650234838908665829293298710,3644650234838908665829292250135,3307908780684086572791647114264,3307908780684086572792722691097,2674006099871630507778622297114,2931567749578026538715785073692,2931567748397308810611199841310,3248480404358026903089244673055,3248480403177309174984658392097,4496476307207549781085215986723,4476666848432160529054062220324,4476666848432160535651939324965,3644649025913053013600563106855,36348613611995264012428742509990952,24015492156778941549673108507726889,26936159182022499016046890506032170,29856974723800044570495403303638060,29856974740725743986881171750917165,25962722369331634563314672255538222,41216391921713714539212265485669423,24015492193046716318264766279849009,26936278024265237448948147340842034,26936278024266122892668084519572531,40891843652658051479112226904380468,40891873368057206489992163032306741,40891873368057206489992155247580214,25962752096817538851015082238055479,58465641185927091345972810622146091599188801688632,4549711394572603867728902718383357571207631930,34888101768912445249870628528559163,220665883797433188783241912310643987516,3211666669366701461346791100682493295813825598,2341300877963929563555027906856054395671615,354244615838900883189965544579389297729,29856964820279730287409215859889219,38944771949623418457329287430149188,265862394982955378107340423002442961989,24015403025096113002293316307948617,34238985495089327314007140776121419,2874789851868243486443135362184751184417871,1481023850745019859579198114395175669470288,36347989610424589072672802137445457,29856974740725743986881163159966804,10055266895750675695709406654011166175193327087282007417562566079243718052853246663805077349574397992682755160,91714892801540740355956259979051239932860737852508,2814898823222011153470953464510555282019424,4516285767311230720409044391010,30830530399283615249872336041448548,37484250257423127868046414793086053,265863855375867962913309200399693517926,3479275619725248328983523385117586881175983208,38944762012251852933385782236812393,38944762046103104066194100110496874,212690516020836410021178806148493481067,212690516020761455292052988652118086764,2874757946501646635585979363391870945530989,2874788520043643710325391624171279861748846,10055266896845168929146400058664793229465411211623757958913616344218163685964948368378608166007994238183249007,27098557110553816461373319267161201,58464347726363382975652953351218050100584639698034,25962752094399687247816819930993779,10073614884678596198543566256189863068330408787687507221938416439239022016275212133050172559983032647538545780,868893098436704487309668820865621686774271911361405482066250110070,2562382682349782626753679829150724044974881482095249346318968419116905930099115227477397068871837705872983542773967852664,37159692087263968966286125012456569,10293790751813643063658205062138863414646879026647662209817224967820166612379706674624894341081604713447789691,38944762046103104012139907586724988,25962752094399687139712835882325117,29856974723800044570451414247576706,30830530399283615249887734573470852,312790854742325738655618438798672891161158651753282035855867250044430949873277595765865526979503481594880542269084806,372204367015233805325378681560091399305,38944762046106646003185838929745034,212686865177187307444816908431369081999,26936109645077081523396694264648848,26611383109028836191610010159289491,66696020751470984733766391730077383561898155393595328294098072,61873882743110768079272927116355900239228074247995471080002714,29856974723800044084053858399327388,40891873368057206489985562741314717,5665069926916418109239340080740348069509665953,4728248030571272513877362856824835262816523427,26286993318060046824709804441834660,41216362206317068501699146976498853,32453915510862602248068972507731110,4516285765982812925714162160807,993845963730392202492330809936374427959917805433885868,204715715923870747649659740058528388269,4516285765982921018718397142191,40891873368057206489992157663499440,3288099320875715681430851163313,43486476661956663344217073532376242,41216391921715633288841700593538228,312790854779021717058339021923215440357136789087532969161946084469732700472716860980575775492423603321055889808528566,30830530399282434370021244626441400,101248867491562818833801255342198914292288746921722165474497721,372204042546194121397460360335843202235,41964343434077515671583358318487119015909215471751606002810431728223851708,253903155390880391863926667978708063424,4991680133381362016668612302018,265862476172013705378482625205320029379,751327671079381300143742187551609514912241527158019268,1481023850745019875295676635358312045745349,3114405128404368115794575498863585692045426701708126655687,180786690887019922300633359198328100041,29856974740725743986881163159966924,40891873368057206490011954241606864,38182477378816661122622988020050595136944717110083883894980742383989681238548365050687120333189061717663831659730,353595011675925481313622101479824364755,4991683760158820886940388955349,285800814810789183522546254138406311126,2931567749430452586125570872536,285803329839493228493781202322612229338,36348613616830967308897256181634269,36348613616830967416983647238526175,82523053135287060258717679388292678480295993742139797629801449906504039744473622494952586662833904957902712575200,45191318289781158529746954191279330,41216391921713714629284258033079523,25962752021863252519134941309998309,40891873363221060201438896029603047,2931567750906282192812317611240,3248480404210543035688134415593,180786690857339584945564070951157765354,36348613611995263976402144514282732,40891873363221060363568482614940909,3248480403915305045320213468399,348928272010818129802198241841128772849,40891873363220765053538114991789299,191421813670335941789598308388315862261,2814900155290158374912647394560452309619958,40891873363220617479517355325953272,253903155380974455616898176337311634681,30830520495764334128664042811561210,26611393006504373730557868005102843,204715715527663444600999124053932512509,3248480404358008888690196354303,36348613544293647046401456796636419,397739251164516792961963270,446096283949101959950210313,271182714529760371142984030935738750219,1030085803425866628615685379342,11683460271360928952060639893886225,24015403025094932410672598896252179,1211811549938984931019843855615594982733213003790822471036577010591040474018223398508151816541215268115732,138253991962742876746046859520825103638,1229689316977367696534987564909081387661219720959387070346166956217863240480529392618514444991999514875160,5538208122125997996214626059136492221567065406264916179935811216635769251839914947011109430290874556381174035860355650841,20991038927651502480846253418225301073746220430877134659866431303684680948686608221217166834736333612672779344947239064802586,40891873363221060147329729265702171,354245183993966258135752028319805183261,289791500535351403848500148974770361631,58464347726359393263394925259490179919842860406048,2814898825899734948486219871193763530478881,29856974723800044570495402229896482,41297402677987046171928926058321188,40891873363220765035455546491966757,236968727547448260767086522290024252662352056466834517009813837098,1238648295946078913377217334031355164773706302948325668485766912621718407965250036400037954965085943338284,289791500574969112473386972039515608367,289791500574969112473386983034631886128,135574230321,446104400660633770826765618,2814900155290158316873581431276759979201843,343615741612568149783125404800753407284,79197345079,29856974740725743914823576639247673,180786690877151461277913056608269047099,337644682622696886934710375181049500989,25962128096455789640779783964759359,285803329829580036330057194135986017601,121319087369427989526499044688662689905019254314307,1256566253883501350544214485124372975420761598526480626731165074763783565266513161640738330379073559303493,36348583901434321181318742463747399,29856945013239396941294192498840904,3644650234838908665820970751307,353584951521513355536728045205090014541,36348613544293647100473241506714958,993845963730354090201080174089524756296421469681980751,40891873363221060201438898713957712,26611551471292030570492455897830738,3169205089899388377286107469140,22068687852419423748623281525495127,27098557110553816461373319265326425,271180037132850442251912447342781666650,24016086405474498940258565040117084,24015403015424706445376282910922077,29856974723800339790473566635857246,271180037271499730046202059479529035103,30830530399283615249872344632399200,29856964832369726425382651124258146,24014927634359181999515119844037988,25962752021862366931282223063635303,212690516020836410021160769758677701992,26936109645077081469344695127151977,3644650234838872628229469377899,196739779833647096794409754901029819757,289791500624483086086589599843102627183,353584951580955029456525739244800513393,24014927625896258540359344638301555,29856974723800339790473561267017076,24015095995414188626730668753360245,353584951561122601090581810463697343863,1043790503376679222696739281667554187626642357459454254697811677478489765382903771753624828373802187593083,26936278024265237394896148203345279,350936555684355638941192705867319154049,40891873368057206742228926537700738,27098557110553226165562959485932931,4991680133381109777697224824198,3169280052597579692217973642633,26936109663210230929838783651517834,29856974740725743986942745207379339,36348613611995264102518327780742540,24015403004542750683297541253535118,252563623901301424001009853841909650832,24014927634359919941346655232824722,354245183993957794326849152608494523796,180789044280397931634582743388680099222,24014897915335315691232747059418520,40891873368057206742160748763059610,35537247862103076625400500556862876,206045106109574001941288112178397484445,25962752079892577412450068075025822,25962752096817538760938691644265888,29856826167368552865974546345760161,36997412994933269685059215350306210,36348583901434320983125169118156196,10055266895750675695709406654070451724882832979338875761887014288064592285002054632593279632586449515058402726,29856826167368552865981135898318247,312790855054246033474034947758560024912119731656305854474001925968536307750853726557946449819152141076974894644827562,25962742176372263003291684005385643,20991079307324638012649736238245047707952531477924000530799433136153461500854808784643934393798806662855239512948283652806060,354245183993957793293813470082250151342,346274602856122751956330644648507905455,359053624936848659371365810,2703702151933648721566110946740,24015403004542750683273349849847221,26611551472500956462171267321206198,14585821417770588614167247081134956730993240884736855467946686912021281547840321023438464718312889,1756051346820434972404895506911685693334367951497526464445675731518286784583116744061901444541,14385572633153003293940903992620547301349609069596069423613710031166844268713478934591380211733954,162184233775764140360870569237741704644,25962752021862366931282220647486918,24014917728420573355390289171453385,4516285765982921018702288819658,337644682622688420911333418336500749772,38944762046103104012124503417591245,2931567749135250637747737105870,271180037271499730046202059476307809743,204715715834672573900997489475398571472,1072907185024921413732513569859267556751822125276676587521190027249666558221369697294366875690639059686865,22068687851210498055109441380160979,36997412994932974555168432090944980,38944762012252443247195133672199637,311059554472671179879322269063951554006,26449272401929003310474641363015128,101248867491560260447672471904780559231466178434030047151920601,29856964820279730287415812125136346,24015403025095965428340726094665180,23853213104340875800282311227020765,269412849394183482057630422354510742272736904391792095,36348613544294975410161736666748385,37484250253795317373500194782680546,2901971892952276043554826052449351789286883,40891873363218994328232227413595620,4991683760158820860555331114470,38944692687610242995666169492968936,40891804034950016888066559675471337,40891873368057206489992154441356778,116933333969600480352173641170382078465030152787435,36997413005813749779671864846849517,227315350190566762419493051415436924399,289792230989302851790598324310127547888,271180036964461581656105927390750479858,27748455833809861944499745350948340,25151990531790484444605299572282869,24015403025097441311990608369849846,4991680133381109799686920508920,2896650335486922270927977336381814061733369,271180036964461581656322212317681587706,271180767418438420582623331999615292923,29856945013239101721331419107988988,87588128282404276028124439366360102784525953704921401427498495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1122074092480176941425417706114554287655865624109303610990106330725647864433626879664096508799360785491193772363400582490974045108669805912601011780599086352750513144380153777673642639654586370748430003273102686002953532799354259497601760567671486467825308867297346271982248251469689953306348030324501985894454262202057910387107550557460216920230828604035439972371206179328880673371829401527983420185277902778003941084649588717979475192654108599983634848563675716869262055240004052378692298534486503284554026470847537295829874999876219097865286267616481840369017349504520116193597035362478560331624911434507980928467883676078923438645364617441246019788382971743674786896249340946555231246016704487269491079663173406916229739035968428671625208505280949856697518295287989593303718785913857402009579803922124822124240464556014553499831840052413487717738365737606124830286787033351555098713495396534099466638307813117090838546544555227126847552758313184360952518817642722922717468728173549733684466949399727681173329372070573279998455507840652296702069217582794319867569068653515423226526403832776759295806542127255165519433662967400983158243771085104176233149805498579714166889678962182980663989344611135968601511879228413217779882582051193670657340339853931215347247388577781412085962915033211744319052089664065775155221777706091455217264725264338009053867056981146239341609971634799261153710968760888842737060061226077541513241785476412850166389409568702162157832212931762308005312214171426077818925013518183437247789898440565240377602229050379152542574065857230843255063628968216019880292319224040473475368854250564276330613206256868337872993191042449498549482251814116226039980124941582797495514526096713123687026979822846776539677196743831157084642346480491901237466412018504201332761487276726789566252546054200602603490063338238860226161300902932100917533029899987838879357858878411813487669803082124922296752316916055481421440803160973449209383666356194362488616095188456883578722093786754339726498709993741213357214733176634048088521333869198980352009123579436705288263898179157481677931483872847616402738149103507369248857875160708171641716087025947811753047245576195712572165048180856143770205768205203236232378337619286101110875153434531696603194933590745985879288642952237645808327160739531982370859596318820506021637915029943475203351720450654064614509822618433341182224728818743096249127269189647954695203507089951810273185472306058446220204554159496700687962053440577805386184657798712842334219611826060545229971209613990861233852132668234391028334549633187081621327061541806450298959088182043667792209748565833904742706318610583973573801967449989567186846006893547483053436368052950827849157502742131305670533736144579315364717888720060986346801866959971220305787837106295353659196783236600383593666242572755682875402862181399042870415191597645008930726204824955863428392391675967736554402578419820198621218648436460429046866116920044947680092669538944724299468653591422886235155547368372406299625485257593232814022365464053698034416829791327059100088455880733290823280501485266612589419024084805477280305044210081430834648579071801700944559751190939520615634387480992237391834871134042895106673265506933168391140219611053408230196551323236267390345627401738428735091367510506995899179318604938617288073920409722681827723868373737271974125714314461746633183783328521294641239250537166166820875487129629005034439499512534580770340095496151682798703922612445781104211436607595052901929863224299175677891962424863708417302785873173172177593984294418034466615950107468824039815537794039818833794201763517383123496731662016787958448095079310693202374482341441971403445020434969707254059283653990997120487064338087017671991126012035545587228784109879757991428799971883430759734905895025511780570547746995652313410725403095457730245733113365376121094415275591340916169143617036416384639617798723587543798833136420819974134585038638058088604113391139011441121898290622076660549036725714486059803804535532386095361695919757322806709224680765147187521001622325675844765491923940747457027718088937812172688746746523757484999975496156367793185852359590)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [829421885018197189747188922314487992687526069657001245247674258945,1742442454764204881596593097510663636948484,14274088619335996136739944808491782799710492167,271180036964489387983389212711083316744,24015492156780269859370401106793993,265862394982954168886372903193915430410,30830530399282434532166232964994571,271182714549567412066698020513477563917,34888101777375073651259213396514318,2341300877396022094652780702639967132096015,29856964820279139541230102888584720,34887487749443295939819111531877905,265862475835275876673440246468148991507,271180036974392908297564157524103140884,271180036954558061341822885191557486103,271179956003212031039557772898600752664,26611551471292030678585444024489497,24015403025097441221909818387502619,212690516010915964745421159140854601244,354244615838900884223001227105633670685,5659251085161321836354747270320059331223601393131249140719638206802355695502743681652463989026556152348189718209305351714,4753995645838190659735691204131,3248491284542811467755845096997,25962762000337853134059480454010406,4753999269073820598275452966440,204715716399240931513455381269547980332,25077355767040749266763210420548608756480018350886469775760334508628152745836901214859340474879452153014369085839691963345053500435437106,42269383506330724808859309045880371,44785739436860976929011275919660597,2941499083746621057438617540154,244588255807731550514816648073551582780,9926830973255231678837481056256139919635907913716352960787918759823180396693822545128048270259761782137656893,45615444409196696627556248896414415425716113672842285446370560687962366068711656268685881296035778170241318925075773992834624,42269383506330724898931301593290311,1238660052585696402393641403585866411457465288088075636515051680068684970405101028062873581601170980443739,37484250253795317373506791852447324,28234342320872701009454100571133563,151203619700402392870265653961400405395579929815912983641355200520937777610402438712689498720057792151,36348613616830967290882857672152729,36673023200336669877675822262916762,271180037271470711399096520520044910256,3049095516132774056459739129932759820212067,18457473107959276473395769381933704214794828748409328795851798127411229233872312410630076370098022,10128658851462357984080952922660832957298817166935392413522168922104099584888078177663317943273922014652503912,36997581374121425610610668426499945,271182714648602611815201425556213864338,3049098175319061122623029178705868187834259,36997581370494795833821169830860711,83125069011206348213520081346060352356494542911669708028083932228754823051913224797576837855101894534840918841256,37971087498152025915734948577941417,22068687892318255800852101250422698,1210125705405804216506417331340928253048257116705196383196453924051453319847053426888219400178,29856964820279729855054855540086771,271180037271499726651875011740520159220,271182714549567408672370972777689913333,54455112777958980425718,1043790503376679222696739281669363439020975423012947551338572426038697108893304405566741353123925830244343,1426203646406363384273394833400,37159692092102476167878035281909753,21905774902143333542426947486849018,23853123972658047252902510973786107,21905457970150020451226353882208252,203386325559850936588295129537867519997,36835133924361464179372770690439166,36672854840491327065958419338991615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 451990420529950944776736988634623554486968931277618508365902628933555551447912137206045060304312524886760866629368935942211031849933397337228785476827991477747321408770326378914847109364743666112640022654438385460291190582919498228730915436824493895459565938276583180785230097093920210757575278941469359822301619233010281132208344640343845832503081741650909430387796861081777741629264499113904937992409058498133611109318469433900723947644502327006054366490188927474244937379145718267312515097963578381589460821433583630357441184538572071028433438566130149316128113931731025603844040987320171538856310278753312558171542607340597655045795197217912003197607584239315639654334495053704332109641648154826602912545864977865804420710914155721988646129484758693500554691332070580169834180506568463840154428841198339705511954582309288127128513496401195746581235537155624677328918411282277149723032017136477319003084934659233387128728359805812173131985591164145468318042237006252569444745202760679045898761498276397596800740150313629611002304867357418051881562027702245242098418113370193556618316507641334940714194613042813107538133767979358826756796352106209416925005089818554893597029633783852225331112577911131032653382919679067348231997437274555728127950077953728680176618661012369824235050979367596488065027205261884940905969625241121276902890980083709063131329067108366292386123199879450740868136853170211915686014254522874614861965921190569098962850596734442911639966235000685105710737150976211805735366852744899258151156182813581499155655881011244437449260432762450111334221296231532545329706858747924573057469833412831745136536910478463749871773043450026520002280315990043704671449602240259877523024495681417974291638547510977621516481218444563171755119417833681287621283609287627125969586732027574930748385531980663299483944084131077538582168003944018799848396557298903710702259732741024109971680182302591416398876316105296842561976156731413372271586722859059466669184691606557671284822699125524509265001101518679127591076034293838856619660150552022270618222389495886217844584400899374768105430636792414221915759624954659913524949921457402442395072925040021207844360896539991332975249879129310370543449250701146382700901869203321462906482766095895354162104020135353821632166521132545345371874415539586475551790934117751754512675864240275704467705798337047031072861900219783214617657162231054084464938924699787772419499504031990243486758468787688690694639653891704570027853064723616701726299179512212663901826408929191920396114250133825704703657321775670057757003998851031755951397992066752236597475172617906447126976644032901545372845174234806564664777466513099640071654528953862646383135223776713670437304807550224071952922467531201837393057204349502746074144058912348624983252672681784132917094180016227098322563974839701572918348817843107239906165828138739294265558290442412853925978440334160950351714393780026584530036278765805939272190463741222427685155178788991300307421910579940696730341005827222575939087866929467962054104242215572962767889056462429386429111494904884)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169277632975053047279622985730,29856964820279730287409215054583811,29856964834787578064609705617561608,29856945013239396941294192498743307,24016086405474351366305971874011148,3169281252668745956693143197709,2931508511770089520916028692494,29856945013239396941346969056876559,29856826167368552865974538828552208,23853213104340875800282303710730257,3169280050826692261144004302866,25962752096817538851015081432750100,5239102497590665219607001962517,5239044458524485725745940961303,5110298694438806177156432042008,5229169955971864506967905409049,5467009204911340248280034842650,5397655544949697129464526444571,5556111869978225804651614345244,5159874335076400882013458012189,5556114288125048972284382124063,5358072899601013922925197596705,5397684562711358952885683886114,5159816296010221388152397010979,5318272621038750063339484911652,5278658539781617894542712936485,22068687852418981315028874801879078,4991680133381109799695511459879,2931508511032147689380639905832,265863855375866753692341680591165986861,15577564092362419610404890259658798,14117230579138834586817363022354479,312790854779026199555560151008758349879042006945106332799902218233323974209691000072149898024982833748902475135555632,151203619700402392870265656676713127538469981105798985737468835379793490294298147158704359692749084723,14274088619335996136739946431877354068587583543,8141604095638547941133592578218770630427721709496811460664,993845969037975008912787837884496346007271463129815097,32887310717063413337113088666322112093838343510074,122047519106602082881585457265569086092315010897980,48552154674371923908669,1780495778536448805440116855172598231266985572221517699453309416910539360180276784536102213694,43829788191502278694975,26773830569670458164952863059580994,8762595218031459423623622881810499,8762981469831269181649889574099012,42512980422099431470921939364714565,43162017529416284924488251405867078,42269591506855611425834572349282375,43567665721489318332967196431587400,29856964820279729801011659206334537,38944732301690467110166838530054218,5665069926916418109239340080740348067630389324,4728297049178066305686955455784187424462182477,1666118846724368421419410788357719806023759,180784175838518508550489500568850274390,2221506863867554576318773573476815794346071,1210125705405804216505533907808539060883465467954824923938540182103015510367992623787573090399,37484250253795317373506799905511523,38944762041267400859782169448192100,43893095500583696027472894103885926,44542112798441774127815972010236009,21905774932368840270103697900542058,3169280043742926342063968491628,2373971973440353332822661843203198518171758,29856964820279139541230102888487023,24989711405600417246976269611571315,29856964820279729837049257687160949,26936159182022499160181877307218041,26611551472500956498200064340236412,271180036964489387983281088936362645629,1043790503443457336072936404549415625578411657888536788219729148207051065104039733335583057026029963024510,38944762012252443301253734980393087,29856974740725743986936148138629249,25962752021863399894898354881599620,5278756467495661392751661062277,271180036964461581656322210144965105799,99063208072,180786690887057399443330880924664699017,44708025662974617201949651816593026394055511596461039269069482286353646696176016733981469742166633364151931783325915000445069,40891873368057206489985558176897166,37159692092101738279995128829876367,4714380351523042100796253968528,4595523598870706588606110537873,36672854840491326939714692990802066,36672854840489556052283616873846931,38182477385538357141070827703678471818783221749230058731219628385822022150780053709097112103306492646109959264405,37159692092102476149758077211941014,4660946951124758027103561556083920277510491117826484564455572177001098354308107707624029069627142383798950039,36673023200336669751432079271696536,38944732330706458010655571869210777,36997413005813306931700094663301274,29939352223910942367057103097370779,1481004571746467187767210688394810408147103,4437010450491282843585693620386,4516285767311230720409042426019,26936278024266122874649279373809829,350923493198474048044319940170211465384,1595471651057511637145781069908116348316134054427728041,24015403004543193477223899436587180,265862475865002155865607708504244787373,343610791872621557239770770623390914734,5457522663937331201405767810415760483886268771839354319676388231471145827497166830029554929855074139377407272705245419698,37484250257423127850018807111456947,116933333969616434252208668891460359412122296522932,23853123972658047252902511779092661,343610791872621556206735088097146542269,4516285765835365080527230212287,29856974723800044570458016686971072,38944762046103104012139896580643009,4115960694337104698535242048246903283389851046564400373919957971694904739082600739392410314348636793370249072286225242307,271180036954583449817358817478283368645,36673023200336669805618211311753414,26611551472501989533882590584608967,14674832311350566073012578913120812144191969486,204715715834702798374653448307358865615,43243523518530599723453031593023697,99063601362,33103358707245695955364507380619483,25962742190879372856670636689332444,212690516010915964745403122748622674141,265863855375867962913309200400767260894,4991683760158784831759117424864,25962742118342052648240021454493922,116933333969617100732574493059120497116948065425635,6670228798411354295501745248249089763760267745608138332391,1041739373099355179333773507664016218214481359213566184,40891843652658051479112226635946217,34753566459996380427636555832741417969961038425321494710163697,26611551472500808888218682208196851,2562387610757402074276048503447340147151929095181534044170956068150916321385797121564878439311865805762029761998329321716,2373964665282911193225364101751031268514038,38944762012252443301271327436413175,40891873363220765215667701577128184,1676351158447707021379429871965142916111817388424501498,446097317110909466358946044,1210125705162792719378901636391921811817892370304253376228279055454551502864463297602155288829,40891873368057206688117553503115519,2297891170954439507351533885704,40891804018024022215649638399842569,1229689316977367700017525177757551644083301852559664832312365205552218062812351230296167800459814273915147,89936664846,5457571916745781938804909780723737367739409619034781790443390831995802114989636320016264617085029986995519345081272342800,40729594276931005647652808820365591,45600675622578395650331,36997254528935653899748888864332061,3654494503766829551582275803424,297767842154855974751142071091638737190,36348544258338844324355649970379047,4753999269073784573876480514344,103857689066296004630471642159455290829407697806589199626082601,38944762041267400769710189517478186,30912432514701915903784797619132716,271180037053621070811828468729099589934,4991680133381109779898933352751,1227449572368795035296191317060451041875642746163298321214661810075765412820964893276838847597665107155248,244588255926579839505733129961919256882,289791500822561956476607513468725762355,232140616978426982589831479,343615741612568160409747186292697930040,27748455873707955892749851991152956,167499441442216961070835467190312409406,3179183572912907672899575454019,517868495836902060307058383730722469274446092082190662,36749247195018736310600,555406625929409567760572181243700776638793,25962742176372263093368073793870154,29938094473203659080596152629401934,47371563053654512605532,2941594590952405942802891413855,311059148784861396302295305845073385827,9048739685260229460062138574999869231763889738213681633655,2079974648962092179823055130347431806409080,297767274564311812705067412772587346297,285800165773683075890510620397005117819,1742442458415276322546730273846432054679933,33103031854804450847416890883316096,2248360270018290800717692246403,42593733671128260689424696788294023,33103031852386599208192030580414857,1154374713683981927244197666365726601550221,36348613544294532688310568200706446,14274088619338024991769347297057752874228423060,227315350279702071877889293716518902165,2341300881290383397510003649899393648597398,2177945404152109054947954840167721465911705,253903155390880391863800549596955646362,1829384641968476471510559551694423307132220813669500169468576787695044511374596865484503751070,45367528240915565068531023983894585612467588738616644184477151383285210130009739702252259168064749675881129592560301232986530,83725506937667262871425624889864413735549925015323853194780334157357335478061346454404105249360527474835815766437,373574903601266207319234990,138253748573827632040485981406441773487,2416733410593332912086616512944,446099678294150901181553073,3169277632975053034082530236850,1486468365370321746775119793369729260951987,14318020388176185384215104365935133688061860276,11195665625187754118371030811754408379378932150,3248457433439234608620227500471,4516306319640423952865722374584,3248491284247627533779473308089,5358054767337447548324912798139,36348613544294975482219330707954108,29856974723800044444341828588968381,4991675295168948019971099367870,4753999269073694484289868011967,1486422505706640579242003248976725815695808,168167545084268393155125295984755382721,27585592439823330492333388519479747,117294962603305992483205987340398834979784388549060,84326733838857364211111598918205389431929382603525553080102851608943360720693877794359703813242989194008898673093,1121691651504742548364223573884228810578376,4549891071638355204385110300131858758770989513,3061200655156341463227930959539625092276994495589556796377400973359222794565960240341964265479609238435867108551347088134853531638219,1959754944453883581031740075752623509439514790864120089509289776453724914559450414680241183180,1666421763861717584609083896621673054248103342176225269417685551746694007393529928989831961037,2060145019929749903983484869070,5278679097571677947133996210639,16458891953820091007365321505732923084446472656,2009142084206554078047524597867788462299601,2923821086490274352327569886786342701537746,4415972265571236923769334239126186433024465363,4549891071638355204385111628441567045143861716,271180036964453118732862843232924768725,11419359161535729140109969975728502133705284055,350926333013140101358080030046031256024,346273305009732616400683410460113279450,26773761234146154865581165746690523,2901987845635574478656286654553290894023132,10544766670267242386942714080437441313313413175732075928029,194748884720298308927348689736665649560902680287710,136925250427841938644420574668698065376,26043871814793216247707131812813282,26936109643867417779956117622102500,4516285765835365080511121889765,142237781261931442907707041837365107174,127616273308297368305603006000393656807,40080557174451331428278888808520168,27098557114180593920217206789446121,11182081278511535355100541697078428811820524414494350809580,26937228869813939141776928106125805,4960840836851967364438437094843649439091795869446513817643034909710830,4179560028158991884237173529071,8032388858218151860399957738625522,227315350190570389196951915093632981493,36541956938209240966662420811063165305217582471670,993845969037975008912787827978557441728859292565608951,1069699889406013868998261840378,180781498580257865092398186884493482491,343615579006593158382684746884321712636,167493032161151198563029287062559300093,5457522663937331201409868905524728631244467213515199859736425424154070600815465149916573591728572969233451359912163645951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19735955590390087855647566102006617938260728110362250671621079881492241467813612658028229532700560952205460612455304314304383251971181379476742239866907200280194346612312938251070824491584413797592744332217111398347710921429759239988782814749439056308620439814189473790552647888869145070627339901791532465477315654492553708356132510573040720266964165176696717294749932005122760649520854420921430285890609555898703755329456142824347240199220903118112472862353216572370931063322389662923328645911235315769976870758835646638054753981736212520085842637297270111625076831706326047553900111969710040240657895880399584060764455731068335191511676425600072934206159495834837686283045833646517212163897291595998759337809775212734333623300964606576201549824090107816665843798779448347125779503598686555715107555682463269810421501272299706314994962473188853900764422747761352306597573418485377106960351609497790670624985200700724739324034247003279071193931534469120053294370714931901133189558209440593362173228240931221928978321512878681319220125619919289632264175135357251202276729032526685459048207242450562037356590452512999270448639137344691300571974673823722401468609256838908896089922304609994851934377402796525382979885260629931467096486172034357035540649133744723977803660526918721186357311988627104755701142679517505410716586910124458781185005015790423564069698104198324141519035171226021274609958544646676935260397879166543167488477616501577145921649462001704749987821798212572095305098424149070450869674286862461335742529437074498082181921974212130958157634144624219140342827851155542034209818269132816572110127766755941436901868998303753510783488973299737548983470503871980831621858431388284653487276889133573054927105347365309440505940707053140332206813088066334900134330727656055652158733411397196283347773128935963557289523503649482938809653680887652358964324891286232445776139009464205486471979513946505982984362803315332714938833254250616808063704953569094887287378572473532643052067446554113569768900559266727687566908547565561430790488053574023089198090333453316070026509759157809940192258651032787319962185412478619193113169260150218352557096768147026175418822389409014135399578039094691284973128268983672135301108091432498531782612619737230265631543371744705494171507860588319304530764171839871066727251183141332410935784669919897380682246354942529226991809554476914836276977712231262735075152631722880585584712673944476822740116373324161181179277923925787340060431779988117741441777909486406220500881129626926196905537629597019793750095216868199380020902590427347788190494540525860958373918949637598259569541809314041726627606543590944682908774732978702133167307341851527394753875764219683349330035603547654152445331784175639056588480182342195468995011240211238715303770154758407661374575192076906850529619053904927146252223133221267314958907930640711501130432801726944880757721873453702791751934478372710046260536008514762919276311545817776031596412970907783102669678881117534029290959964568075850009670765011121997152290506935635593028422720059510828942629884796268144413972784399629966444804801559616156063458100909508017264633099756581284332557928858610366401700569940043356668149141815401860296180734377351263031639200700287405114151275358860965596870586384825794182518203922906348989897446589386978333920387944456206380529610580842292968635759714305937304149428989160677521863959603298199755108871943643379866616584176162904849413342426483886843594768344858308636438655065233554278130773818703106380974185929182760384260846410136323179093886143987866783242675710671307301675478463801358278063690228521153773142976744768909982273428603380236509788099087356722699148114884055180705388908064906005596815418484704493740981140985501918613092024427117385407259188411761148520051189050009240949108795845069715364981927052321986786491491558556517568873324182300276216917702489972014283128033028660253568689452082872708038985093151370895499575334143969420448247808561662705605584604785826850178571451405839707496977073457522695455703278834170646575260348855862555670961095662273973377201208899993942781266582761538170354420568205162592840589804409866944849854892261658774)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36348613544294532526174381055449601,38182477378818029055559594132798174851531541003036706889668885241959148797610944328079287199115572717635837729282,4753995642296361760984998615555,1287202962679106736687261877935975113250463131167529476,36429436197759979185421415882824200,1365027924599411942807367701611808677928285513337018890,366248146231088064419150132415309954633119035746985015822003435093755299192198031731978218402373497200962995137162089762601933323,36429148956981105958248067685849613,271180037271510610378578591142101391886,25962752094399687247816819125557775,372204042496676520563914927684375878160,24015393153007870083274670648597010,33103031856013376667005104130005523,26611551471291883068604057329113620,3288099321908715335158465960470,3288235946022119232128468523544,26936109663210968817620531005495833,106066052055261778236043557234572999429020523770869550491703835,25962742190879372658496854553041437,1742442458415266419026415990804232861686302,546329209269126762632302446688593689638892361587204096438724303394,1508709613137665802145415503259554294069479680612375076,5538208122125997996214352886492811186711617091520982294654741280108358355763516564515394240274638468988338675232771512873,121319087369427323371008308165183199401885728610860,3307908780684068553995091122736,204715715527662235232439632857025092145,354246563187936337726579457820912327218,41216391921714895130745019278203443,3248459852176353591022632311349,38944732330706457938608985564256825,38944762046103104012137697557387836,271179793743935201531046476143653558845,30830530399282434243902862874024512,4753999269073784576075235334726,1607513326817116816081049305043037523398722384944011847,271180037271499730046202059479532706376,204715715834702797046487874998929103434,25513157709174282682218376104739414928141933905928956340705872,3044700021253984439774068196242689807985815812123805402433509326859309807145246106899711441334579099308763455150194775266920952339029,4575714142751846661379248822870,36348613544294680118145767288314455,30830530399282434532166224374569562,14274088619337862504674074154776337211437390433,2562382681598083798931427419216955697478786673691056477034476477451528552944228935231411428952458584872719029379772029538,3248480404210452950499029424740,4991683760158820860556136323686,2221528798401520984850725632367132471466599,220665883797433188635667959716672346728,220665883797433188635667959720967576169,180786690857339584946068513693184006762,29856974740725743986936147869997677,1101580558531926037826462344994855955352615709913127537,33103358709663842742498945082858098,3308016377443467717804030368371,22068687848796336359231651895089780,180786691213871154472293705198686739061,196734181541973276900448600354816367223,14274088619337862504664399796668290998189955762,1287211000938231860637267240020185697034149502859549365,167861352789485153961461816754755784391656227598165981098718370488,175401428183101427229613827673078337083423846734523,29856964820279729837040461594139326,112543654968936352920353586962009383450412436822720,2896559281503001531221625884028547244300993,13070103765463135331502226614322835946057890073998031690435,45287176132320011913957624560468647640639497112545423477670522292842644270984414749267646339433080573490248153811767093467844,1256566253883501347061676872275902718998679466926202864764966825429428742934691323963084974911258800265970,36348613611995264102502930590767859,289791906777793382988576456890967005940,289791501060241607873256039778228804342,29856974740725743986936147870128892,29856826167368552865981135899106045,265862394982954168886102676221156924159,121319354978374359577964099074269142554329829448449,1677031148742571843706129654745170036005641,8478225339786434884097832656104500351239323140380695729630824788506457601258759603874935181777783,311059554433053467121589960842875673465,271180036964486970131713954655714941818,180786690857339584946068480707029900155,2430953611362396511362986670682583159193576028837797529155672148739315208894389118,36348613544294089822331010536086399,33207904660844987030401,3307912409379988781548408609666,26936258217225494326579274665302916,343615579333458902830439810956124035973,13384328710065076692818237567853558228495112841604709214504474477090952659184144700119433158433671,666201497062662500171368847522052176072630119689293620453867111469535197045297867587526654655673952019745267150592917,1077398157742562061437709859936479525588255790498676287742917296263493826336574545304257819267215661308887,7282757076214804807458371561787995695514594902108308413412,2814902813746090523622507485805807757532136,125703770752719159187607211191646153839816340675561,1159815908566342449315311935247168467114992,1617106888342304320756791427167368743656438,265091316343343443434024217492034613376672955861595086518819020473780903241514409959463935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6029461593960205274871386251853941034973135812016879726877794959485274962835315787123954550113972867754236401225171218504572688051795548244186318170761926058073188792078018972248443541374012115318235131438488289609914139256896780897104453561169303552304907086567018317925989710395303158097078858864848976071624745216543233220276667400966280574565706125393342304861728199842386365260342005966603921202712905470435012321553983953934313157862974964861375636233000457681860055281627152321818005944348553953339843836994079851504652587197038247476595964959926071881604945950193039847205971625975587983612561740928425108839446822680379215757174377105822989246971986852810895722713699301819262699830876439810708849774169327891755326491870402463278257568292322339877573484528214456560980396327890915817213797015772375249331272636643093662100975244761310172150321526856645707868589886096553518324945542749595779982391124664777289921631968331601666251396137693706807986239844956511793595173028161246143822483250807739683361952844346728316439994515739150346135066850710555984737068627917440061433427342566882292370493648854737300035262380750408714802157407459161712170343779452796818266442008500666119895378599100424899368928309248122845014149581017476505393141434719414705460833318113665204815893095307969854473689582759372220599220205859916435322946813201899616197791085913595449767388229156673934776295291108509157382480326442023979788074688096373926581332075670469251466759162327205725212243277770132794309414022839899361966001861120306864204808591712092899319762275362660108154517836502859803364331199612824908031489269405417610998408502104486333316124812453376878151495101877171254123877473743124406011288604619050172930819954186639223077915351081565265331522251011446734176038172072105518231812455247982911129618144882218050198143468292612700992175039257063015643724089180169456967842608616601781222809014382716719658418428099868239920588301050476648085383695522091218312974033737592772947896931397359234366546283719134015668576399426678609567220814217203508332018752489012106650537887048183611725864023222350054324489966240304999523849954828719520945797536328172525877493504124740798866838491934628406894105630628668092288935113706946280575970915186312893355178164855205970139468507398571393358269287176900448303092480800399145437653563833385741711525498012540591719328485817324534226740559338203883076673040484847699047118736738114943118383193307273323021132095811616682704368529550878879496086852441078463890327322285662189401348610304629854849487809161816572142622740022588274786165990311700961146893446346243071386812393652122445442785968206268384881238512492323330786465415772375268771844398876918128651527491875397875449514664613051871618390075737145507300419024661128567897975689361360480785097180329088673445472621154287185762930325928684500493258904842690820990314787494679617340045230546042593331984040213652083117220072565342608118299958728692057663650462436161100053751560758904216567316605753760620738699981593405839265411731092476062963569006602592678038128356497040285731303951691411384138963667605390776670829072207385208731548731613667175783249899235657105329186421237490)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [252563705030939839641123597313348869197,5659434550752673798148579678301516041189912106087577798843147071045386283285956953378652067547817266556255068894326266966,343614686699459997557351743677466221655,271180036964461582246708094695778294881,366887454814187672286943430155610660006,690804603607919527617659919328354814757175922638634721585446111259297496277865663760085436110803729535685923918945469,40891873368057206435948964282637506,1043790503376679222696739303899635321191351878785083376365889985306326821185892067329480957893123078462660,45039895206876716689285770738169648372947938981643204852712449871296664394594449386730961720216461877985229926680917453151567,180786690887019920381739585985157635408,3268310416200443119517873315172,180786690857339584503274565343962733925,3061393596407071282010211112825435789019420269670132639354981822653179302020429326540770622882306157545028564874050072915471010733419,5516518345920857878089835912559,204715715834672573900997509266607873392,10348721929557946407712505632402277769360350581,93547390294867470473851696932787633774436465384822,999812544253927809734632836563739448069161348711423351,353595011656118440685056017081438379384,46360584889641548483418093193378487192753674959843547569232759420938022526066181752942024506634229321140291719033029495201148,55661830079793778920478522271067703057398231433455448367760632082877652355,26936109663210968799601725859732869,84326733838857364211111598918205389431929382603525553481837362673690929606184400879650354443793737639707107499398,568963797815901824351996104274875365092147811067572401383207127501857159545012088585564357148349701397896,289791906470745565996116862691509181835,4991675297235325671588281195917,319035247253147302990254762226283486607,4660951431707867745091552086219778990834874868265553112131232788495213852322048194733981727935796288713498000,4660951431707867745091552086219778990834874868265553112116258972533265230663031124671525056680413448680611217,4660951431707867745091552086219778990834874868265553112131232788495213852322048194733982023245850848545316242,568963797815901824351996104274875365092147811067572401383207127501857159545012088585564194998969222405523,4660951431707867745091552086219778990834874868265553112131232788495170294849773149569619901809529488800849300,568963797815901824351996104274875365092147811067572401381379269200626724066899193311113721915680525229461,69453588600573953167968274447616621715350074593209521653000399072341886013782411613278340405637782934,568963797815901824351996104274875365092147811067572401381379269200626724066899193311113721931076372372887,568963797815901824351996104274875365092147811067572401381379269157068587259025392614287564359003126472088,568963797815901824351996104274875365092147811067572401382841752092524434545637821465305705014021685616025,568963797815901824351996104274875365092147811067572401383207127501863141638910497965699317359748441021850,4660951431707867745091552086219778990834874868265553112131232788495208407804177459718566313942077380422114715,4660951431707867745091552086219778990834874868265553112131232788495262858299796793012384240804549264289144220,568963797815901824351996104274875365092147811067572401383207127501856494931014196126004393588155354291613,4660951431707867745091552086219778990834874868265553112116258973291534128208579615295576955329075610279583134,4660951431707867745091552086219778990834874868265553112116258972399460759471847385822309418842921175538048415,568963797815901824351996104274875365092147811067572401381379269102623408551675238458524151559647895068064,4660951431707867745091552086219778990834874868265553112116258972533265230663031124671523728478811343768624545,4660951431707867745091552086219778990834874868265553112116258972488663740265969878386034440294285362944122274,4660951431707867745091552086219778990834874868265553112116258972488690962855323553465529361776006174429257123,568963797815901824351996104274875365092147811067572401383207127501855165703018411210131489781097758301604,4660951431707867745091552086219778990834874868265553112131232788495306414442762673135707552592151152557137317,4660951431707867745091552086219778990834874868265553112131232788495306413778148675243249320992342443064139174,568963797815901824351996104274875365092147811067572401381379269200632706160797602691543992181641512590759,394058244478073342975358190996126450480290312110057175988610842564416720362718191070500327314387670442157866282491304,4660951431707867745091552086219778990834874868265553112131232788495306420424856571545087687714511931775753641,454392566466302389269160471149471359119318662757475513300873337376712563657041525434275851096172795317773894439509418,4660951431707867745091552086219778990834874868265553112131232788495213852322048194733980399734194183801511339,5871925420732398971548053488077617443804298520081867249169610635958024425927592101779952864874545217020206508,3228125138764376825654134300640267882334538236805588385698700022287701771749350517029887121595781078637159567164040125869,4660951431707867745091552086219778990834874868265553112128239633141960163145567048196578780311540938865483182,4660951431707867745091552086219778990834874868265553112131232788495284636371442002259231570264025579101724079,48102813046639812374921654174331842099644813476510656505197450329768136097198834497781379913976646499144627756464,48102813046639812374921654174331842099644813476510656505197450329768136140767605210790723314572556763104190504369,1077386674576124399231297705227869314398226834244459635808547981089890270464657289759985382418150947134898,8141586134879060706935224722082992371859911226041766616500,354246563187936337726579473214343552438,25962752094399687247810222055792055,568963797815901824351996104274875365092147811067572401381379269200632706160797602691544190359816594628025,121319354994709242418164930236384027518114983943611,69453588600573953168116514557973401622129120625396550211766573953773471666442271623491379841632148924,48102813046639812374921654174331842099644813476510656505197450329768136097204816267200860598897900284510629633470,4660951431707867745091552086219778992270492034875351705649017332261239925176406444327615056455477631165504964,28571576603686245156992350273454923664133546041431927735864214693790004790118686770893775203804215872291863884930632738264611127167269510506556676867402222650105343]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10270157686559882011160067684997409488850305467325328081803964976760649578247871199482532432167944414014763968566013391137604797873345449481195635479487910481369116450673365976181480571458497482032319615927317593225635095079884724905581763758943946475099832194918370122627112843450009593348381062818578948425191062314926576209675167424211343700155888482672306593600395065052337211982161181397969404787435399979642642726133025017023686253443831136234272478550461171074819505405591848676391774308244651051735770020896770883031037538823217438279322355066037174628965316891946079319511018679120438999813879748383141339084871734346709231504832239891388159780732173010452345332450859383113262131772006774540731852439777216381441578837492334842291565706852665871064995509403626909900841495193399594105175469786973945370393758041894876163588708481560385809546872331208582649671649779572383439176235159302943034772737637157308405615464433369622455705548862199281685504422796495044045940405991121112948316288792363402215661479325231867676818213212039665044175494097979035164071674854044953173958495913435370145660847956116961215777768450784539304218433697778169025916062456740830369648924622698825267735366758308993201142630217534074864405203081487550575303690677976584672793840162428166740446885915364292710095273636515662869212754515446543677472884711604386289931477358575067180888447057707205367965612643367762472801096423414382463002657255481960206727651748551846727521958817771723145975449147372197281138643083112157570057387647535178554034360522081804633449933541834680964634009350519320469604447054372028048306958743407978592454341254809427417968176602020174056258886813635156256801000017493702687315281331364575457598492863228665016601707025500569995899703090981862178009415378625676952944900456158631906506044778012763008415260640411322127305954375978914637469698761081644124856200436112390269083090894749132511349905079939237984490270294966135807260224200223272990544503173556090115456610345795568523138951322210906405297926895052377797827268035788815302255058984728354113699672872402519231408092571192143794093437653091799051330056884523776891773399077757281360575077808791390802189807378645911135548526949712073265281582302494506487678994669287683799145041707622376892870104460920680317860294578581171325966420583118809691231901207358459379772598626310788017768463327162051365727029458559068525088361429587059002295012866336052649150183811115876485517599810272519746264550498794623078615184691584616785750631896592401779914845163775566397919244046012582864531663590313279359635511456085144966247105937140645258316028206221090046337757664819691709675450889156302112461015043497791774896391378143867989549096917178294592486187252864710696604907058504289224853727905368357419906893222443058948728382132289051915698765138225100993797278954420572518720718301445365871391432218616517320604702154925319291466724427644935315133990682369917447825847789288438422784085217634661849328511371375959940908977519453942279682939765111088240821783630101609114568217084998224398345702406195513617)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10055266896298289408726190801108626738025931946715227068886273838155423202455438768881393672808901326038736399,44045416305798143902853413267217603427515811912421054200773800182365189849107896272288518308398112331480915026008276442652176,69453588600573953168324035692903404241114801750091808071622356254416424364806737012330561653658721809,2562382684604511953346802727259878336771863689070826551998304126471110475380704146376783582461919529306455527683541540373,297767274564311812705121484557297425942,244587119963083185078099521256729910807,61873882743110768079272929775055310440910392639517419519942171,244588093548454721301092959734627474972,70273907754918976570609226392355066661813623406805079975437160635121795467259569243992826330472357405,38944692687610243103752560550125087,38944732330706458010653372845956641,212686865177187307444816906229660818978,36348613544294089822331010536087076,221990000487332983556787324546388696614,29856964834787578064609714208513575,1559473404317677024564709586009233000475502873747234349,20991059131031533011401683224435908184882462112300776931935828468082654777521663260525509152906512320849364913043490390253103,40891843652659822492663888360480331,244588337076037384737118945158031220350,1595382863628683746732840535666752228087485845148376755,264596119242419850342838708078596037902292012449537357477057122693724136098698837843648183,38944762046103104120243892710252221,38944762046103104066183092109221566,289791906470760074139114065559625014978,300349757493064645759133734870843357179015645113675633222753000085522246377160,8478221264718500142574252251906325895598442066103146690964449842844955759098931951080767290973898,4991683760158784794366862728907,38182514128550852567789994690312429504679870749698881172676746992728813481678265166251507394221528906789197815537,21696115886713367581569410883856090192613504910596813965336310,980516218044207988565208047351,38182514128550852567789994690312429504679870749702174190586556344441696572407113824863574645674598113982055292703,44045416305798143902853413267217603427516601151304915355097295308482381128752618152626901778409766484674841245570856204214071,4446917597287732660918953353033,69453588600573953167968274447616621715350074593209521653000399072342129402697655433323412376000765771,66263317115045150138188,66263461243426828853069,28234342320872701009443107065667406,454392566466302389269160471149471359119330423333304380770951435049728489002652231363620709934503797803751034769743698,70273907754918976570609226392355066661813623406805079975437160635121795467259569243992826330472357715,4974557773488521622948221176815594360793978879186422245395794120253274,1005714842759587278961113216564505194077732656624210407351210911134881518212920117123980013582735445696358,8238815991886539050375438639422630081163030652342971161880384215102600375625451965155709074402867732262526828,9780483813424491360173033757120348394654051447991883662467770559252570958533507456260127667446713222122545011,36835302284205626273263096877391733,656357158089305564959227395832621580247227596362345637040398484761490681452149157722156705170473985371008616190025593,1005714842759615809401632346688550470213646062090382641372734515053539527034038963954338891777171846700936,5084117238639342385668598464744172008559318739506641834361847941223093047116042927196440339316199032401504475531977006986,122767925141551181513792937068045741000371612546130466085489665927541092804275263372720879803297800108,360836164806599620513729108941449024880997070490332370779342863832119743681715410353192967340476093456718558259230552794180198329,1128900803646213898560856861910712960865011132089573543803544467129983443659138299041657863774818753683386,3308045404797508479761575780290,26692908918480192757084014460215235,4991221952192211511089498264281616058538592810477405720334249297799282499822325441712997143124269584256966596,67492380610020579504377223388709350785125620463671699614592961205481289494672660500018262069982444988573277069253,1005714842759587286421022411816876504706199711610020250605385289698269164039466149938843233219964431343563,40888090232358596698845169780994998751548152303430907660978170247571722238544490018512887104912089440685299703756,80719372436202808243850760702542154735839728332916012668173825124757987304488249219657222117517766644106916896717,1029765290006275352064878274081965292255848034013028302,69453588600582905108025831443392711671027391981099519879920609752667310368882180769068328862649262031,4991683760158766782167377420241,122767925149711262937696751333489776409035989138983518232103050816364033282143290619467840232418811864,1595389806252153703421801825166832420255186735115378649,23775039039284600272171848396552009988085751772,4660951431707867745091552086219778990834874868265553112131232788495213856974346179981185954771396115520659421,4660951431707867745091552086219778990834874868265553112131232788495213856974346179981185954771415906729959390,5538217972627547094835796394296427460629987758916334269443771491706426837352201120110462650367867501516089139450731405279,1580507336640417730068196340067532969695440637473923040,23775039039284600272169430545164982309942829032,1633829188240365807228788765607123003671279847877570289407507304557023906597316541690897604585,8478221264718500142574252251906325895598442066103146690964449843169781323096617819818457053634538,7339764534966044738978980985961397499400356805763139323145559554629750174236758420134501237400792268946907115,4991221952192211511089498264281616058538592810477405720334249297799298836034393638329075868944941759946924012,609280023460963319224792268589064460270824317685230190470489416235263974838582315594879963712459085291501,4991221952192211511089498264281616058538592810477405720334249297799282499823866914751232753835480325241806830,5159836853800137316764074811375,826535263452210327648864169804203555248623930916991195355788359028751787884530965531697759869214899937264,29856964834787578064662482176483313,334955235183481624156939630845911029772682463669705995558733170668108644882801311697771215349383897267555944747868146,60127351070441838501715812237177989867275479990286980173799268559050369375019415498209887070618145529758268628979,60127351070441838501715812237177989867275479990290271986382933100629817084365576369801153803450909580881383497716,334955235183481624156939630845911029772682463669705995558733170668108644882801311697771215343337939931851897748692981,334955235183481624156939630845911029772682463669705995558733170668108644882801311697771215349383897267560343868121078,60127351070441838501715796322652203201915173980586279659605194833858437054163271593802999938257098546074278273015,40888090232358596698845169780994998751548152303430907660978170247571722238545819327677926935238478256115174973432,7339764534966044738978980925267827765454929663260731911587712318827306423585035887060347248178783578904174585,60127351070441838501715811741372478362688297277887583427975622135089681629016024397239899078113553399990779486202,40888090232358596698845169780994998751548152303430907660978170247571811463304684933110554739767543725195975041019,334955235183481624156939630845911029772682463669705995558733170668108279507391978972041664428175718196801030764732412,60127351070441838501715796322652203201915173980586279659605194833858437054163271593802999938257098546074278273021,4660951431707867745091552086219778992270492034875753685374335491264850094104502954734103880993493688000815102,3307929335227123279076952317951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12451813977914567224255774598501964807082971569519445686233698705901778412685898509833837239373540552214397201281131817592557182149902949891663041359689709381888252990618709529029138514105311592736615209817460074605463167026243359029606316442129915358647301774804399934577393249291817321772886721766442154015010613448192828990056128533748072346859572618518377015133393446231836873552981721013549924737835618454398539126552078061602995455254543924826327018832661840992952965377489030998972472095464611964318652203044028639314306649414874183871870805567362682796407956545150940528620214174003716784673812000254610566482887116823861105359281398038064951640653318296396021598954014216995380252537822063083868484828787455107509612988817088635792035462476409356702969230996133806844588472823256228213965654944889825642200941017057776343061415180878989024856533602622585930065079577912949009388091533391860090814700043109947191907968987808855162095279951070370574088007253361665191569572116576856819875892095643968940758117899755437679558381311908009719026351433542775572638393961822608098827443452591804017360536739414842002173864555427733556284630318519422954548123176957185074786843530358307246302226893515254491291344777570034163438099785480897571985723874903675027562315382515106290417948997259037317047848241484267530834835719434956726481040223922191322779005906591257381436661243604492689705035754505740723796738629349521956336344069113960722863391191878947783789346752752588988078189545738997700813941870148620023225011228032453008250298913387130131952017930277298010394403536391497326361455951387359914054892690213297188887931320564838066566682309234164236070244126587109431250653756583857149812713346373942479381017484259004394401569530108337106040867073056024401420235933553295947217540260907573334978334507334142586876977449505333769424457269648007821110086624095614779491941670738122619651399956319322732528463896106512967946481241126528957554002626845939630745334488689754207815960433810375101537738041132941192681911439513026782441481958406922550109267396316356568148995391648256733865915729314043054814237072451103939680218371863183430738371249181161416007876155120155634926421185883657255504162320788509009096882730551941356860611945608373565119696946992979930836433594422977939936004344928662148469399147620592513333174347397291639788010102438430391654686036861764692085223861939627738329295922373728375824637813006860067844900922999634909162875354203381547580189452048213926412115085919298339809096025222751774739815903057399465334641834037724283064650435566227762511647599666818325176455647292925877599357512799727398427577376683928827962563770889357073909596703671181263474202112739250207077991908739914149250819314984394286640772306241865990942206439767095322829323642471677474425338836320388153844210395305985169435219823081694998782897493425513706481727081478360412634978944482496293403675997269157074455096539881261176760940967171651189000548703608545529650352297943925822370678058152684468611177238699648341227889703927428916794958772988706881930486581647823289677735128786468733180613143915631568625473074628582958488356748)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4753995645838190659735422771200,492563259969059541006055929785323342747142531300455090024998960184831600254041214566900161674288803165404394783088641,609280023460963319224792268589064460270824317685230190470489416235263976380055353829752643021869009707010,60127351070441838501715812237177989867275479990290271986382933100629817084365576369801153803450909580881383497732,297767842154862019380240144239126159365,25962742176372263093370275501613062,40888090232358596698845169780994998751548152303430907660978170247571722238545819327677926934500446354784114548743,334955235183481624156939630845911029772682463669705995558733170668108644882801311697771215343338973021582018641764360,4660951431707867745091552086219778992270492034875753685374335491264855538623915162787754167666522006216613897,25962742176372263093368073793347594,38944732301690909958125397126062091,690804603644669264542834854359761589718055445350349091801867379704070926953586259121605159967121852777569809286144012,394058244478073342975358190996126450480290312110057175988610842564416720184246889285712623587735935770267755045036045,312791155741088584236670795450371851386550558561308814465774422328430706320874565531903231706047080999970536792629262,3479275619725248328994404160306048305324990479,4460688102808745235149595802857950492928090128,312790854687266088736746511134882287289890951378302792606747469753840753901892988623773986886996084998311263407808529,690804603644669264542834854359761589718055445350349091802269114215135674522471749644690450617752403526015507494969362,226114196687089681102500313168478868406204770947081200735434377996226643373536668669004231124301584197391921092303432631594360852,45369000936456476638835109623925713986497379673380155763084228518909995628411196878361766704027428932931265284218160874102805,11419359161535729169855591981099876800440967191,5376637732641374988141285799220898855897926258840460717867895530073875714002384104572493054511692092128968869559379533848,184168653947468969988454040925238543268977158266906,101247788698510399139061147743386623089735461782523130443210780,66690577303360200516638482261790904947753847081882024176361501,11539956796951374467675471944742918877426914679428638059068223792489941139782297757683393557469565980125094260875258738852329280191438879,69453588600573953168235096512860779404636178273825290828078232196863143178904973239965273279562883104,993845966629494522153027062612491443690503712255615009,154207973622649109478481197839203606562,453163959348768869537907806321432553757168549762656067589066352319075199952768606597645512534219421534819385163751459,674797839295878568650148326078078201272004790382790043167590750745273686518931037999944765349511669189170930617786404,45367528240912708928809918481259578158304632747935237092872493527800300070000847132169005622320227515589641863627837049774117,16764226583339792037987709406264332426188674011504642970993518588578605039566194389989916711980659352823435878996517783968488111380471846,2009098880077712182611919666799948358328463,20027446818140112539342505393894271452183962055,55467842586218553377583065325863203017496389567053757418329032598843675866455979235535530486884733549106746728906,122767925149711262755549279843177979430289689748242178083834203723691660886524267754668217967319294437,2444809845938492073119463148127756386148842,1486422505625510940827396693403717146354158,303958660165636371364727310667346697176524745895584446327695404275550841775725531454528743100641384943277838812659381309999784435,67492380605539996561533214623785689856099979873018585288680870381144426605292045482303835576433933873726630240766,1365044001697329082816079323645555614450884232020926975]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1280716310247507571041807618881221389179420951647087188715060341030555975823704713390970269245853735209232144004696161875144722405095474021713008575412094331296450772062616494086813879714263656540988080798920839020944435011943815892216387833054085073686518376007131057934217673292719875923648944661510450414891717413492970843209687299601342270154605658059551336426866465498162402345920328711397814386040682899575776554171662954080116004467597383034500850266003864157450431793079984241111114871254907340201387782309793137861520786618240030965271979810629763337980088768391163220695739048011618834412818072673605365872329708055172872921511550045170958063820458265015567656462423015037028682874405229204090666928701294232512149345952701072047140225452291488984713362400269528963772165021306083591023191683315316721484988694981159881934434436133859062022782711851964857561509899352074500772567661102700556145425119398933965777076363569353844953167929940057350213439606148164887529168447699962489781285566974438375969185867130064516842035295872233073983807582200453427189931235486599507531984012848570268864331142089438269638827506022502601984021257305282068121497119081419263215415930108924919087719282205634865209435103695666133845544318315527638290346062590866732469070616962565011292292187934783323996645515808677898991616621583873006018540349209867993567254357160664678030884033312352399709421931451753090338539909703836307599685341579297414558847557615324250744758263586010105804216573683711017195077327734160676160046888063747287951111519768746850182530908101471290518694994337761546672009159620854949671491433711190953446886900371749219544447187465772153312519561961598095952969869908822534337575631281072134415228063171154171652771470655124037461628528703662983323438247318440817649140678000321776843256657995040338505890216527687691599808831119313512440518198922632104808062599780693493071252759961742896213530020304379213693206725720368717876410303685926116505357588873412722346995087196384153498734658273837343931121789733224410718572147429190562663531037716768098536422198810134094404679968813479313744693086812838021742755524853700272584177690621628866988107059910173124771860238379066352751562914666641532671895676069056199938268207140818351826971333923486838310376613849376615421183377918649967877812636667760768979834252808609549171918056323017201187847099504941668004309788947767426492852270670736569538658770629284981332748792440677586580770127972143799892659676528024450271535610789074602889314723442114002548637340099589892319733809452911406924725227303986473403698229682238128038588332516278072177537868595416045734210004609969974796032085864028226781046533853975718598079055796620741148767926074967036254879794747373992235594899006221099839700815511223358488637619285877084967629373125027234132819122203422047460095229450113306346107799681431232722366784466102432082867840396732370338824169434835403018844918552113144404716694573776989481190)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36997412994932236667391085199467252,14986318988001863129339511699606686942174034393095969004374292446739704665420899628010062527702015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 258494252806800629989934129871388685367027542315536840997260477082247095353894213472412749133955811978919720567774856324043955945253947510348948243060264036147592462262199435022239579791441309300611974562489194778541798225208505213827961573144678701759116379456123092094546205357484269629686713440543221060057949376021852070290598950756566343460117195020967224524177263597983594533443469827777021944335118562216363199450630626937664701549087622451470517373370267957985161786033187885054148408210272829498032564430097447863687420003329645393446347513235444403920353858461548080218527230272413238544889321375982037393071362322509697045897077895886577217265619839178338348415732932677899180692852213434099069032520165720882601429901211095856723200983446520116607000245348960535229799723758159540954375927234362553857438429766639727594910375101374443628705908823339421593787486389361965310208664555795276190545633803342105000112831402626407323890172230554194620040617802788487542396814216120315940968812215114632811688204951816566613599878344663744994781775686263869506638507757634803363335551029478554062230823209179144739421269332845373791966560908893890370833787917057392793773136704068801376611773405462476417066589979220019308515947959156617768641484107450138253348947397032251334292287851218288290624891589256843327595664375904840340210429313155458014224423306288831404720517205469333192822911912214509224013497274837717641925535455626737337429070297784352869630626733293586709827176093655711813916338918484818544396908941476501729097280948623233488526714524978614339597820915527209178086462226914915764188224007985817811000746580871356790763770346420914642847131363559806887884379770886219498583350213796181552079911822566779325618583165388711112802035473678253313979431337566414762703847180371815870304286721258076822869102379695033105989086959932051163577853027296823946043166156578581003732446430638101239138614602270005224705228607188988129789158817459347949883465533813261556793779313601518549988803814701013420227630809441004939374194359737948666202507849298522461785137511937916681978765355733491143741470721976235265842072649533151554870545061041449534098906366925148320824387078030408857887184260969515840945460332981242962914803955546349917560500668585130002021531686716519555888932936182617050999209039163916867270409827436849127119806001278833969373493634025249880891152028190088234003791638334181021828147248540610167561338374804532520026558266462906997809604957966746742031599830783208376655301142480365705375900373402454003372768331214536944099590106048017714480469280438705953636515714124737447101176408212358518487067345991039304451500380482436259821404156702230798313936244237350473308813953016)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8238815992434152771530422776934648728301216605247882700327812976442193911391081970942932325338711760696354013,122767925141551182242293771652694142595172037144760912188021100769970382372283385053926438095399527725,5871925420732398971548053488077617443804298520081867249169610635958024425928322278434042408642673084031149387,14986318988001863129339513135169927074611302179525188357995586556570370876861303101815101077955931,4660951431707867745091552086219778990834874868265553112131232788495306414443492849789795473010771735840138588,25962752094399687247799226938992006,122767925149711262755549261749228405456339621378534039391082532560035997494871663772863387215291590100,3044695282804820352188463501499777355300403564867885020553243845202506651332600812481313340006986966930152569015055609168075105084927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 264336208996017770547525542805252403055988170458652353592518531765781118835348401704973699667932034905736086289557363658611186611627219444559196579743426085929422666436326222688487614756342740346636153559313979319927325868910154883716956179983301278020737144469452556818683247159525858702290577930436770075193290775090349818724674466883743483206990483109887912880033056995213742669525460030460346443791017703584026524115613656459130789847844421925773615799312383849511438003036154757558899746418238407685961547747223465809288610242816747507326138814067790314699558258061734042019102237839621516541858850783665546293596974396616847585449513113859703279884928241128145284510355212358528126830636375467349972468118814037160303238011807611095645420601364850704768040125832448265788855025429429904413793230538285804425405395621986411743821556244741457970226549801628986803398038116748695078091287252646029639750742755679093311861782774760701768910709255581543373079535714173985202280847025187291398628662762629600093161271154999521355805404836445237016951571248932807723818739725503356530070696359507112458962764316495278494880348027874666228206019345940577635252535775611397959447890707600010221623629363058705743737222697271690440997243585153841026190439875364941846795198778125525593645948032301633537383084033416555526626411776644278098478105614829865019541924321326414351466595200221910046085886914217340200794653035599947087687956193702820650444368805905036272415830568470569873070431534962599831128984325143364608032265723173361202708611939521882961624173812035687950515465462460786115553761455688933483509578760077724725514357226764523166715840685618761612256401327077608065631785800092482017246873428994645891238231569045751664504337422438124861556288209605702801658713544745343124802261689515895042889193649958640684502177382599443143077792053305252969102699454260566475118011448137625563465129187850011083877743371646179120305323541365125850580714122126828664819155093784585167996925444040798687788068531050721093424377430101337950730991241638628076847856243788436026595975473556683779316805786458805242060571382922792964294294359917876984950944298325895752589080833316253053049613949345459048594286679238175777331433438373115570904471289031738323881123777479842705916789775309530260894943392354001357195004453690354098294317292288300433266234098410065359651208919215707744125118123373785019155797494307241074927859098863030938283320497875345721068826469245557058846668861854143824680265040224369500986531893804633525598896280064291954927272806318082562853176765243847533163398254572863408125252815506155446231479963609560874771919564462874577142676697085516107152318937098286581592146009640683400601828127581386516638695952743410391642360212704616975351283404288795100269827871722)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [100895417901881143511824239478052191802810538442015526776829633670501927043830313390725717841772914339,1829384642090071182780701842147535166983896812476724973188080378771332010399194230268874565619,38182514128550852567789994690312429492919294920831411094456393506280887453586082539267424137937709888598494521332,204715715824816203021845010916611598327,69453588600582905108025860391415021000076247873845772051897573070163476779023190633464330840931674104,2814864261346811340001456716493312160278521,343611360027686931152521571837562431482,13212828368867256417509720811982162493829789989635445427298023451808740550770652397994741260001816413136985841921252311011428284859094240549392197631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 346927581098290260375658688877891229565188188998018210222915413635386082453030272884614337046038941608498765036214862580982074922909570487389822725148499305305346960546896481506643356720303692433392368194468336469080543718662165347298561053536231093520654024596364783424345568931246354862535406408854318586778603862548097685771911344845876446866208731315686176821690521875744157261399205756742095987394520679097053770385199462186838251951754272508912730882687578791882580386884801198858263499240394869623395509892326971411606209150477950562521989028116231800525463993633589735198438791389241203253741044178303106205882242031330977394705154667834979477937737266454117829684461152086780418743267660711128898324683331019609116481376571528515623817618651628924106652288527148044220157534138420289140897621763547072352411935166421749345943790642461854015291542047840099277744247715082852388392982161794017818386330312517442393081277068884033487402607694268525900564213592784973521390634317291960956485482990338139855257669008318087683568163772254908555173087063402779171590124646757396868986688642693650091567825252417133830769113505188881995921908161748746770392166802655497403731363257711711180284631139541237621282986225991053228769196299203434851930586623589925150672637021676653256925096737941380922158248540315137859462198290677395936768486650315871425490808724366848735550269322409867803276989411642751895966713764368845329501365184849285998497261506092316806211216072736700181684686837643720660511633297596556390520988884714989394871614528510394656825198238748729308729389854670674027964613528346336058791069718586536143587434007173649909362723504399005259507781557509025961407481555717243025290947021189161320958872236525783444748811959762287458574558991375725559030547092437463054912464088583867984611263697571932422277215321395220206508245115609628933676437902236072378695225194497107664311668167121589320432756716859070701569046048457274713605452510830188629645915305755472234736785936339021108312228017745578791303519738836141157704433367412380267299623288758864654296857100422194820987133831070521343735204324648092240631024681537844738312469326162147492112652789132907570827977113036599237595147379859557307474878020108392769844206286739667397216329453275304750551386934567388297163926137043797482362061691166169069614592519219770193023307770581869319958861891861426343236405980907132030118600333319841244011789274379728128273477948916737321065552030800849891764459578909959352753357079031194755483902199621742822653587156415042171600445237972311025130103884164765833860539304771495102777900733489271322904209012792503412764627094768473679603501934842233686715646346066282237240572666897287844006997756825109373871357569900946731793278319168865931968500469445)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5890273409660319543640940055240034139330671039995615477884829871275255652935605470144539252395597346742839310,26527433132856556122372095952435323013958302764347100878660387222300129677596002719512028381766914888315587406537066937427997,40888090232358596698845169780994998751548152303430907660978170247571811463304684933110554739029511810668896036898,2341268975356205881830385281380042883377191,38182477407935256348279504201767261087749663117339687102415403304063251075769859194132768884869039747311136253994,9247955383469784257010539413024533209279173543941777837439479607717457965593460788611669293044135244448507947,1075146929833946595020740559418473338910906232722304302509955698544124007006871687784759203405193592023163,8220618067224243973338724195703016514044787707771673881866238614498491278935497438631144196879256422178728092,271182714559508409081389116220311349505,87771913553183071965589264114153532859603501396710762857651513097808613940183979442408923297375955218,5890273409660319564012297622198530025247761421765448163016505576345581710814008655935039603845860850409777496,217312732224360907754472210038247735862423476792094553754691053784990404223865407541631408023852827874042442600275160397200337280,48253119771937337701506580932526359669398292776807399177495960054648967051138981508898999876948181309899587824013,48253119771937337868388742121050269026744441078395648135126465958610136076541352919435959387981565845280984770989,15083683767221056476379712409043221489971080570410765990985233763843544295100619469943374447020832030312721830685195320498285030806759935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 31439766268593346741339208788253694841503508542598676428689421198648297236190810569226766874528184193090972344884805107055818324506927766311698349495523122546666373948140300168239577663234175723220506253125684857897855341143716383369172699307980976824608493406555720664672059712864158533930076832547604288776941957609174465441466742759532708836997601477105964704689869095490233478331996983699995967594667801942934152585060183332397855871644709363813478763854974978626820024856265677491257714717686415424401896517556661878675418940278462418035934710748889847581512001043796379958447944759970105594502730954267436644467651207824253455783031135382015615107911342687873556282245392015876223943928160217220809852057759615818290592464394140092532013263650413461425105852534161350573866591180090805671774592829390602424621036244669829089838425293488753726838208019885069610545698219069144999695680693176035865676868106795157837517930681423767335186617241941759144205435992181138990429119221733735957696185512384220648256342700273657704066455525567328576038039530202808977610641870837503515316022711644808016963102824387661128913165039286745911692557561278557357686577258485814571146567658610066285810805466947087582517051949779695607224890949928726721019356678665657089892386350799262767466981421820783946247193953430430588724565801941420947520062676835125955880909586085934089692697689838180302947962720471307650377066931070489687346104528712319721176171365233542076256772916927900221027045108921808446611457984896847998682103981115608780795752267422326039325005344727263569847542125660551258062180481090661570457245521161954699593412522901592364043742320469636961771413009631340863302090874448528189476663108866672957214787676712699742504846074543697171509490776060931318987271850193801607981905200590877489604615863369498096584273371224145249232954473963681168861268878245236429635579478809125696488605081195844014276030596969524321001733240696653151357523155563564915441043648372472017108276505161155937592804900439616286897667209639556439500861247396083500444972526331102843693284244908602652055573198386529244891403521237682179206040757533163989731910095103980989584579678714352902627525549197918851535797859031268212258524572952681346968231734685430840674971542541421543262090964462734013107282821692529150496092665796901813842510391977005557469434958842671737066600568777042468286699714315372537607762047537713741727193014990186460439593105826607955084416058669279127703212998543306991218187420447012935678378347380700362445698122457116021521325532319384205605854281132939007836668497545585269832485347005776898682344807824819627783591419844501480855841190227128897098081171147818751251734300869870118192510797211602394301186348657059243501852453082300185982851855533654383697837030834228567872)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1520682234550702336923553414089169968723034327806814737,69453588600573953168116509130440249753911019726430704513387676074151859204475409997825259584253700819,111891202714177825100645824557356378747056210865493241280113423,101248867491562818833801255342198914298336918371124817520110388,87771913553183072269146108958103048329111408890449907876475601294460168131145784617489481359496948617,5890273409660319543640942119629586855362394739290798625928948103433726929857654096271122391653905894513683399,5890273409660319543640942119629586855362394739290195926070660091273347207906971971464549441935182067398716414,373705272998910068304056854437548879206521643139801335609960715898253186523289119594999524262560036063784741379103906459121986559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 83146684497246017457875368246162740573980065883587284157632991057154028883911421944643821623880377008013748072612476929698825192951698785196934090687599196467865242568165428372173436760401576001567044203891602789628129724796214509629613822397045780772576134255595919984769085935079619033367950103272612190993591973637903248232000587413453971681433781279149648203869830088227267142016889304063397299086749015785670660420488277834214382941334925050587028852573640747241605397500813687432913429268919300662734939595548563556160360945638625709058099747840387880998363337966390682125710733018942578630861002749595966080235328933144388126303502799543993435351423665873402082882496301223586967224839036495691416973738912433553460828032821259687382430772666510170638919681831426226511739850256563227484096817349273789861658160236748243172491056733858908277281500443711068552306755052639149248951324111312128347756155848207599632193468804978061627038166339853353598378108136953672442366297925095924811782534600212845734763150039881948869696555426180302652779502294905223453154757423962296073868730908877654952856456395175181467597216987777005976843992943081103944007186050329187138808939703117351820472118348863759987703210585844546276844658698833741182866002902152025492557993969487268490996163008383964391508591836540476846976087210308143046073367453881653338885256006136668229547184397329710506950072614864587311341514599822386765532906973069920469343369692573073428600509722809643861595460833968984003463525877131050070441077019971404372307872704621859954318280891549477504225576951149659695929443501986094215370381631624923737582065476834642949179914571181917127030013844591997167323828775018210094938677575978273610028721935820119395092142912043027939437743787268156700663924460102057879449357151263195746264663555244716996785076147955542674124533189350535801657379057575966079619440861601636059377713423986587800042157777563613748329707729322180360515593534119670563930672486497048908150173559230449639145108975524169973473191939088159686333130201960620736546647398015977810406187472208231764439794088377733189492025571804845237567243528681682041519355638636013530175779896296193574668122310128614791577229036211862160062758120293846021294650551766796760098288151485341201073709367457780122841241437608991668497429239340611533284746573031461473145187426061209972097882331302102042301360799642919692647212015149863489404051880475833465637011263239518927017225605110645538615839000219925497576400180922142518726162053124136202142294244089081049826468330716447485302278078229186467661495023546141417298471734732675786685879487641048726542041579780324501186221407775117804016714933093250008157681648330288656265307606657097353979251626452725651736168915932779144352478809652)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [42269591506854578408166444614396959,75759250501384472633430338871557758567472596795777905061732782770199768318553358005881777974529336596758326783008,13070103765463135331502226938910752933639117512372444572705,30830500677841897302371705392901154,180784175838539060289296848475253910564,36997412994932236667391087615388709,72302195815057252496162845811259444064952519019922608654277964676785429158973165686046764806898838717079044074536,492563259969059541006055929785323342747142531300455098251919145024264689675558891569024750612022305210635164212898858,5538381737215800859390842414410238974212147882207455966536616122776186742327257892298778238388228923506638941325545810988,1307903432148442744695979745914734357754720903698245293025228423736610397659780033485924838448,131516928048843310453039270657698890917752299102106889136785614985675809491669167465757424527536663601,3307948675236133855555488001074,568964344695422245558267909211641633315089279596915798194030236812062396867784327247493450586874735340595,4697654129345482357603314404058532231796023890747980698306652212273051445315765045236771190029400223464401972,573444107586118451855873340340985549180534825590208640486417385375195726127419888309074243566036651715637,4697654129345482357603314404073357237721189029893304770981045785975390418039987838701447993831913351343615030,573444107586118451855873340334652175448895158311796711638910597522804870881325677427502463537115675339831,573444107586118451855873340332843034482503641407324013954243645395004766588668598340570821387379613477945,568964344695422245558267909211641633315089279596915798194030236812062396867784327247493450586874735340602,4697654129345482357603314404058531327059898782666554931059375738102338934404792101365138446884424774062287932,4697654129892361878024519461487884791427523948036251652332397786762081886459040308030928481473868228315950141,4697654129345482357603314404073357237389729957366096512748987979810522295544698675794637543348032360681679934,568963797815901824353210442801994501198169248818981145372903776314281739059833311300906707605042870987839,69453588600573953168116507321299283362394115253733019846435548274047566547396323066183109848191839296,4697654129345482357603314404051113396122102082918673177199154956637053110756078083379276429807637236113583169,4697654129345482357603314404051121538084835654240872155266096186170442166297164049138245904652893783167446082,573444107586118451855873340339175414362669370844550552196906265355730468875070816686478658012812362755139,4697654129345482357603314404028882219614234543221535340038713321416103102878236071256284917154706041451162692,38483182627598191473486351598047429343914314350659189802900969606249249749893061262678507564910916461744430885957,4697654129345482357603314404028882219614234543221535340038713321416103102878236071256284917154706041451162694,4660951431707867745091552086219778990834874868265553112131232788495306420425018830821916901077903507101690952,6277859094679656634524377340962860769398362075331701648468,75909557222201141277074514098055715640845194545185219555692786079801784956560111205595911386404769754934616894553,568964344695422245558267909217069056039015949049137456058506317624561932109823321876392540956255001357408,69453588600573953168116500082526616314312971481950837164301273124631831529731276002127428535382551649,72151889094243864628509955380873435794058446248848799808502022312271225024884081979124517183064395066630501149794,397742645509565734193310822,10981343295650156724848846000538776727293963413677245060723589432073042679582198596717008614698092,49455610277015177928798506762039614064201887708451447133732822630329196052741162951479812063022599014305522363530,1034939616673148789562723712903381390532143938034708240744550722595169517172498889790598524043,23853213104340875800282304516041872,289791906777763158809924283651164089594,10981343295650156724848843791804697873052011708390607036706051448228089843351498193161354228116741,2221506864030021835537510339919148156202246,10981343295650156724848843791804697873052011708390607036706051448228149265682900168969123851775371,89959164277966083889961728342464084976042079915135852844696000701097888654145835023147929526807408050,3318907361040869705759225442707546244513440748956061551561521078567699997253484018074261430362692186337973453703881010628,23487800867419285548462946568830674447988380365633080337161032395176121612060950810266525011693713160347226818431384776894817839026908671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 52538530304848449820849969491235905736569712577680447440251177736225280756457367871507936079841866221264454041189114048942257545585139794126334828000622435812969040770359217014534229927168143631358817514355221142933862846694295362778520642401633339882186374677863348977226405936724085822543054012865030300989323402604473990166006163628020896189106422737959512776096128800512347551125413463890752202792846409517792672050590053819107052972695569338587207473995268749838814131340429495006174379288549972228332239233106981858590269500633399772056081792410106426541281709022793220770952687565269603697182783799982530211589259512878095737000676755130663425093750108929204079566302456284778950449559375525926423379609756854231689993002259215465427567787829175778853630606351499182989671061054059697262581461681682340108968869328108492484950836747495488357369483077246335139185099963133826177411543005355572167800268182971523665726814702302139366254475718165769685860590621552428395059196765001934912519572346609352403411385933603802499375166485300549836527510102238556568286267472031762046390115636343802328716213225613153772054068644300843375545477116885170728048676106000912170646954410909871066253963297866850565124898169699094236287756274529898161766292094165887133674091950594138792653960225412104722937625846348257296760798676502289892500189192360768639311047375524307820037919910898231725844793709350948310806523859336204043275232527281963802100390012209364794904592546415672816597813580201345285925755418420717992262193229101578169595673685850430296590419577379478060110738795459198422531391703014738363424914055165956630878593140262271216314070208259695596439008414123230501380438390218466924353931504991660296093169567677920697051339228399866361615727839383097775679814108307393876845815758518641661449708608084684581620516398567318497620675869497501509835781119723808467738427887495236412403950127370951150150686589057940889202699780201390175854208180702269556585100922489287895272203401058721708673191353532124374554494023709998410879261959034055626855629218859356856625085179804563682336219508341730480874669217849079406975985499867604722255561942727943169686849071038924750067018862035880663667437545770418569889949383444788694300057869910610017424875048115526794559517062844249496869814413561530046986945830695446395503282939258257536528025249363380271627697346937003867881795407261619087855159927935767863706579254017037638717898832679959485655819439685083848255116769053818759678694571550968500754816307299643590221479160692752801234824239382884270170455227418482218531751204689484650977592358300412268992645611157155757658193007603926273453446014984414857427788972050706030824212362134177758515072737401849433553852580357353038843127463648608253538297202279387240444530571296935286100993930595188354308102277489902149467785981298247314612684792233920162611253575655610506940578765395127126813398982904249943891693973045714332778090043179319515320687773)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951431707867745091552086219778990834874868265553112116258972934743985097414578770040928189201658713058957,27098388713229707026021020586585743,26936159182021465998389757887819409,9048176972784568508932513382222624172086882228157739544224,69453588600573953168086864546123071343838472480047763064361896008325026079512918015886353585873727137,8807603649199690506409907209191076743868982418558366054030645739328182281262587170628402243133205231886773922,1547566552886789984122624870470093267973629355485376165,5120268714971372010766963158694,38182514128550305521558561120894646514689627195901778673988827637042269085640535788134702223265157300222246891180,60127351070441838501715811739794045054606783801446726365176799522972418209864105775057268716668344395318736039606,7339764534966044738978980985983641341220151366001025042863234177505129422982996922278010337896048931058593531,38483182623112140003263547890457176737828341777304983435669918203724663468589796352781614241870571301224189112065,2562385147831052732756653634395607681888564024451416715219855093034119944704114647108534440834554011579573702939809787650,271179956003212031039557772901016678147,492563259969059541006055933862379234834573423690278768560962462956530830403314695976746950459350789338943720563781381,2418038762789226174412596135627138074309060708899966304071666911121659137996851366919973938594433329405723670742867418141652089417478,38944762041267400769707977877270279,60127351070441838501715811739854768290636946441231754616738770118770439056987586566843221894106531318570628001544,69453588600573953168116507320967824289866906995500962040270680151552277384489512615699228857529904905,220660610143140764863012393888818540298,38182514128550852567789994690312429492919405402709309127908506985686908766801663385208397206926147770725246807819,568963797815901824353210450208164862869442113484210020250444140740299989966087890715676864106060511817484,4660951431707867745091552086219778990834888354822913711902893919151233980322144136590288353103168896388673293,8578357880239132882154444372363951744123969120739738491967094908434921568429926183004086263197454,69453588600582906079375138747210298931214739331466181989797572398331501800929324772817987065985740559,38182514128550852567789994690312429492919294920831411094579059007373214998348893781597684259114519833246055902992,69453588600573953168324041120657587240311462229981730353868036876446955566708176361904812024586678033,69453588600573953168323999506439913899751293890412871636774900283990375230202400467503032486840086290,568963797815975163618301718201850385006854523539721780370584530865093390174016722177552137822748289380115,69453588600582905108025867628420598332338461847032335094891813899537518381558443099563331335502278420,625545331550389955686970664329497124266649020436522165312370754905392604919337172554622034225772638991892072976461589,69453588600573953168086869973877254343035132959937685346607576630355557281414357365460603956801679126,69453588600573953168086857307681890331523820513115078801491403355395143355049591335454826397337497367,568963797815975158644947907626496988323824498412272000958081485063741886478904179859342584151849738284824,38182514128550852567789994690312429492919405402709309127908506985686908766801664034265312773924444976010139643673,8478221264719471491888794510701561637081829947448000644881305805184396223883015038622980087328538,69453588600578927007816637397640788143364088058865651679989483853557097776161077062115815497679351579,38182514128550852567789994690312429492919294920831411094579059004449854873647633656441502835703063584136048520988,75759250501384472633430338871557691871229196101649341084845417765964844835042190596916891246960948038795654180637,620620080775840645785035250080101234764578615872516161508282600412335923524269490255156954575182019241888663629573918,38182514128550852567789994690312429492919405402709309127908506985686908755909969025477611357055266369657687355167,568963797815901824351996104274875365092149457375843958972521230365140866576273805074091537283639435964192,568963797815901824351996104274875365092147811469552126701731506510467786302747352057202801691855081811745,312791155741088584235335636503039422405994864212441610745751775009155546770857803947445560597753450051384496294571810,80569065710905282917265833944347637166086249032619270598844907871052605319736176101452382169779000127301439565604,79967838809715181610926126911569566887078074300098740711943841382340359809306836339925675226192499339325264211749,78915691732632504324831639604207943898813768518187813409866975027093930166055491757253938074916122960366957342502,9853439018091163115704438562322040373027135341278003279978063033275274293106528055281133230447700551770681127,9633263150956116250589799756373040026710665102317848292099254504694129697002033513706411449349128485861437224,9780047062379480827332892293672373590921645261624618284018460190414892761071696541422892636748176529800933161,9486479239532751673846707219073706462499684943011078300180048818973366632932370485989930261950080441921941290,4660951431707867745091552086219778990834888354822913711902893919151233978328302162721164688591097278819839787,568963797815901824351996104274875365092147811469552126701731640440185486606165439202610085331974205058860,620620080775840645785035250080101052765354476677707283027904307341852010665826383448559371843418132407346596153503533,4660951431707867745091552086219778990834874868265553112131232788941386667916461203773406693789240156179509038,689573290951031941168946830540012291720226822656550198281101664061181833748480313408824553569137011654008391677882159,9321347339181466561678373492335276340366824323183738502212921351442911981397765908276975296721090653504778032,9247955383469784257010539413009712726482494237460337498006687935886519511228013996731525280553497425675923249,257251089634792566357180686344936302926213712757911465339038208357311900622584193629571410569804061059169772131552934143849508658,1191613656427192413969727261536859972582430754603426762088447336041522001475560134979979832481867741900595,2562385147830997682055869534232898948349909927628321675229198540875002239147714563702195090769848895408105892271836213044,38182514128550852567789994690312429492919294920831411094530022147239632314172531843774908061630546636367997284149,38182514128550852567789994690312429492919405402709309127908506985686908750465451884939058281329974509375699660598,75759250501384473100697874334213202846427284510151380694350584362801182478882363331277129629838597909936127192887,8478221264718500142586918447297300646394959470708173013599282171524166078178360863215147678805816,568963797815901824353210450208164862869442113484210020250444140740299989966087890715676864106060511817529,38182514128550852567789994690312429492919294920831411094579059006276865746562518975127973955586747226676596420410,79967838809715181610926126911569566887078074300098741716280119044209192814593208767119041048333346956195274010427,9780047062379480827332892293672373590921645261624618284018460190414892761071696541422892636874286116802506556,1408686132440353328573666008879750839529652670828691169319851537169182268039389904546015491268803803067160737077151731807976933142333,620620080775840645785502497244208023211648602349050521028474575461557926586880320897866482254604183874316056347651902,38182514128550852567789994690312429492919405402712602145818331311215307764026275384182431857006461949123978440511,9761699073451560255240005726509956895395272741711674014753879832071183946119197508585201276848020927262338880,4660951431707867745091552086219778990834888354822913711902893919151233975669602782236089122738395791243718465,9761699073451560255240005726509956895395272741711674014753879832071183946119197508585201276848020927262338882,568963797815901824351996104274875365092149457375843958972521230365140866008277203279499940478749197315907,69453588600573953167968274447616621715350074642279312341519959290828587125822857268346781219845943108,38182514128550852567789994690312429492919405402712602145818331311215307764030263879495887358920556924720128307013,2562385147830997682055869534232898948349909925817965934065967877361174949824965477630430946365367768580423362073367523142,69453588600573953167968274447616621715350074593209521653000399067025136359245429051375430101937270599,38182514128550852567789994690312429492919405402709309127908521959502647746084956357664765538514034091586379427656,568963797815901824351996104274875365092147811067572401381379269157070581831195724076017428781965955411785,568963797815901824351996104274875365092147811067572401381379715248211760988238003685764464235856596676426,4660951431707867745091552086219778990834874868265553112116261896562532080564186624351366132878627412981690187,25077355767040583982591027919757776502488445755570469806292749211627795330574244500576252232342658489707437419553444181262269531824435021,75759287204082110081181060800793607756633214880095639212672065596358662166147918949889940356551624687197073026894,8478221264718985824665738078433831771605124067721340043171542770304083270780580312551678785204047,373681720600136875846848307844367273209327622132756652358182451196352987884114232060695440694471301486829402479670702974613696336,4660951431707867745091552086219778990834888354822913711902893919151233978992104834512868329659446393651179345,69453588600573953167968274447616621715350074593209521653000442631144930478243858804669621572632424274,1075146929833946595020740611293329317228561782482105586402138416809077137213844377461756838950275670716243,75759287204082110081181060800793585527265958406885716217282888889421477178621878412502595500370282293061646135124,4660951431707867745091552086219778990834874868265553112116258972934705868155245181337282979437399067968253781,568963797815901824351996104274875365092147811469552126701731506510467785815870485156903603540554655313750,568963797815901824351996104274875365092147811067572401381379269157069916487021177529275024465921195487063,620620080775840645785402372851899230558948838669156392845764610024269245339458539684611212437296618249790293939433304,69453588600573953167968274447616621715350074593209521653000399067024974030642748121753188555110330201,568963797815901824351996104274875365092149457375843958972521230365140866170536480108713303870327207604058,69453588600573953167968274447616621715350074593209521653000399067025542027244542713349993445348978523,4660951431707867745091552086219778990834874868265553112116259338845294972026366841243572848585564119571214172,38182514128550852567789994690312429492919294920831411094530019146044994220884256903893107409020734518328371031902,76360514105272211387537064121382331692250403613413922799232422164141927338745292032023186774680102649501824692063,568963797815901824351996104274875365092147811067572401383207127501863141070993120705368912623459440373600,2562385147830997682055869534232898948349909925817965934070906400196092460381809712039559551720467972465677389481457594209,1075146929833946595020740559417568713213739699945557654189575324264020335251671370878200941030131770699618,9780047062379480827332892293672373590921645261624618284018460190414892761071696541422893669909968643046879075,4660951431707867745091552086219778990834874868265553112116262627580970580094401175638426148125621587951071076,568963797815901824351996104274875365092147811469552126701731506510467785004564192652753063625112198164325,38182514128550852567789994690312429492919294920831411094456396503820656410839996757819156702579532792980576513894,175401428183083481921464366653289968014589962923879,4660951431707867745091552086219778990834874868265553112131232788495262851653575644824427056583461050599452520,4660951431707867745091552086219778990834874868265553112131232788495306420424288654167827652493725010162200425,4660951431707867745091552086219778990834874868265553112131232788941353999479684011946081908186566146859839338,38182514128550852567789994690312429492919294920831411094579059007007616565227970271970539542731525344926552403819,4660951431707867745091552086219778990834874868265553112125246477788695583604035266588514088015237376211267436,568963797815901824351996104274875365092147811067572401381379269157073240368406065214714743026242723884909,78915691732632504324831639604207943898813768518187813208877092902455514723528556092635955194974504390603695042414,173312846941681961609459628330883957570300593544427736225110460379397022518149534252553493922402582164473773136675915574978654063,82973973315665688142624685452869708293662045811769158799896883248527295234540949599565755603870388639114880724848,620620080775840645784935125687792442230450856197330983972086070272264040292876277011272822651185577903841007793975153,656327848222824095232090551662707379870352326518610927474108218431923711697902958434818114876181841638935356613177202,2562385147830997682055869534232898948349909925817965934065965265915120735822733916765003333548156857309605016095550451571,75759250501384473033948279461684651610272562671638737708123811378383869998748362316690968413354670750052286312308,2562385147830997682055869534232898948349909925817965934074197811045245940867844080755629864939994067449404422034802454389,224758866656814267221496145124509540776567965720127888768926959226296036053414297969151986902907794835069978405346388834097672054,4660951431707867745091552086219778990834888354823315691628214271388587373538850541514546370233835218089914231,1075146929833946595020740611292424691531395249705358938081758042528973465458644060555198576575213849390968,591068576128544786375659087866684358732058804758801539144774920651540723323370772733839677293234927790797298218413945,72151889094243864628509956873268103843592750976222415824285513840209304480316727536599994243648104840242409877370,656327848222824095232090551662707379870352326518610927474108341073471156003777146068118886800752838126979338693881723,568963797815901824351996104274875365092147811067572401383207127501863141801169774794912680751326451314556,38182514128550852567789994690312429492919405402712602145818331311215307764030263230438971791922169643044641550205,2582562669242649678240155842729204017935734654057267101686789657608242521705851396956538062659879868142497259901417533310,568963797815901824353210494669611817276718266084031246038498156736492692749531890657025170069199721181055,100895417901881143511824239478052191802807927069601915026824826495936467502877904540628240049482346368,91052789640357589852147979456022895658718664630582459062908858767089488496335160421957651502171533185,44045416305798143902853413267217603427515811912421054200773800182365459610235668230062792222106407110283571130532313788690306,568963797815901824353210442794755838959062716324229962146315438471539562542559200980027534524117642489731,8825951637579997324749265895441179640748178139523354470475281579713390489228863040585845206747481683789983629,270789515875616859317126702583660113988606306001757907246379072830683799647698711383976718107460128217058341795691557936578015119,7358112523893965311071865428233369781440472634709221688909157518206740966711860177232719759602203704801996704,4660951431707867745091552086219778990834874868265553112131232788495262857635182795119926304190496353669984161,4045167602329156942400267940834872594655154532730712248391303128757077472374322973303835400229803999949609405351777644455,109644420801013191209314272815060865482754352341126432765923558348918073978986330821647626039640305650,24215038856150845836352049668214431837049733821204372604250629985974627388538538680195163882881832281882852180923884520251013659921330175]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2297089460170819394705909689391914207000257229710302900291692951474201011693486423614241935672091730559161489101524379787203574420926593212567499201686586784797068196896617954626887717232085076151954100576870323022025898355663182814057510540121486085080009927847432751187225195880975482555548736157944009369390212437476528354256186998864646271142929056887504086492122487395401143899707122715547210455749490191369111484453675344620656836801273129460414297213252870703262306421495120218825847575883806098412136554095102367683381730191220514374267167283410262078047408158996790100696536950250611629385562704991917129044430310730443169301524539767911923607275083875376542601573319563077829945790518559756229674527001957812548110554382000409468643758744632166933746703114337138077622061342508196608826440378790799226500148550967013137455456452556687657874479962937904606093137012740161517783548218560041427376020205903177326356437328533609227074478928164976162650458276039587736796643197415154536490776748967398851648228689637022601521499829249946249096264100481190762521465893499690108223503171673355724335667368128756870736745666681971301958282630726510416479029751267274948945604856959975853682283129622764506624588437203608526205027705106259403831168495115443004631854353835244871978152371832583482017102388379948756006124520039732152480049070450424733833332342815645965886845261546086287214966181010756668340151019644400707184314938089915578116248579768686687244230030815342121769877301289297113705775700521704809294925314200591490694302902463055101809431796357315007089800140389774617048663940890310047335676714033116503422369223335242165035994472880202101050777625260157948036814998982417507663049542397056962804583881715706589587558914685597655421236163930142372982643694683781099701899129661734558848419818593252382937516548079237807745645690569421892318728909741013028212498852901411133902158077131960750896672862455077675596809628780158389791504238745020985412900589656688568459364613040089561263361799292666617558894701017166929935427310472851771985913827900104037816273717603838296007182618877780175476326608243467065228676325578240394809954388674505909547488823587877042952708543743603544858787962183772153295824278297461870059744232069375890778722983258449226068682498443718573984706584548599907078882716130576720685351388874733616991975786430938416769084462540370306136206875994345911655371658162877215235239810034987340361890460120361793584442232935128091950969056414192761066689278137060122434352420087280682967928894496979978512619590454837704276840559401412279793723570942594657130408321707520611953432412107812494042719652408411748771517507204099101532257513817611692922057319114505079403669356266140202471816997980010114327704468837155221951965210873787627516990850381075283173580040497838050315873053462851441180259789636799895486451000122046026930203415963407310952608219757306677357680553406489015870454718082617959463596334091486144585537519016013976875496742564652395514483788244494138434162293612534271552423409440927434822513586249911022702670696137295619883982630763935275410494301179766170111551507217311966174086042761929368870251456865312022344848994481892225193451170773647109260752520852443253266499438335680317568158198464933354013876852065558812925106511040854767646145050632839443216108604602274553292178821819095607134243293792466209963236149733230599061124423357)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [13384328711061180567543245419979522856222006001328479426914011240873039871085419215492840962502721,109644487562831275577833791156428975994111362413988732225845133071341259880692103998774070550636638617,201347048531411335244042235651933663406717698183339660343104869473085919830001491983991601511721649514392078241777815818372398053162095849930,7358117004203735527699369305676945265205617869220618705543082535272638862297236517577913687498911297283666414,109644420801013191209314248386522677264220604793180754737211566094454512709837017201731993359263838704,137810179998187960400023839663062313904820775365384814856738731444413853863360278225171611594732941823]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 755933235826090790259088023521401056112684174621737001493445014933668436105144590753064009216369201773993293735528645154513930872325936016295088821048636194515950615515019842065769392456283628527958294225317672804301381508977193031449930171341235934649929890008343203871024053031515652655653647483231092409117808663518197759210063850934986055925067190769864159272685645559546173527685977907196202343105668223050161681541594052945718443730819146708589405321666835921292842304419739042783331723513639329247129648893874817329785131625973487866744305687827005086815972171972872023641631985866804231526879634762169075117106965531965594146551322528806104890786099529443150518916715126283961775962103531299107975939556884390555387608701934509476204382114649152063433543555024264432251851196802253768232174304714735166706688125857693283773415017814575372688114952715775639990186719546166356541796709071187761470681638106380046087292232698781735344100957725216699038690619330466003181177917528719218740368687540484298441608733312775275470636916993686358403715695057415547714928004864298633657366502281521496460492646487766119218431269695332520857378003946955058653132832821800914276400610442965177191430192502588939680558260238236508947328278528826534402827388045172083388190649634318211900904262412575537478910164401350164190072738410102572412848599321790956154196046209910991581359037201325113000367827390650131158494907957290434310989600984964470474746455725050700813662179805962897933624414295177259455599323465223153855433298377105928309575554843098603222805049986633102301589824942613550405217700958085108372711088383198730015883883414516845752704532877529309782975254622526218012888936858023410751112998900262216908413721322551584350764757095599801263081912652815230223250713247957859437523671201521022790123487403192022422324538750078608676918792982122944815125954643254326500409069454824572457323261841279768149405718700195602536991213357197201225361705473636199789637887731403457501991737572572568262247561632617995478597848474262696280569354465484964750795348398126057114051725693424763773128274630188825953914933931496859362397581488569567252371657931544513031572167457433955602426671194270906359100385979055891080065592750722985572085242391339598756995216977439286899506295286713382634141301526113887868785185869686850032591276122137597024478527978605408768764125379277324495623968541409445381599022083961958799548063183734352538901728952401489219338126169235067509004842206738492011111726379942961550868345157825072325643730558950450879735322338246029260668021329354800976729785315948025849781378281339264010300775499695699991600439476325682975786071153348405434879580546734411740698234550353240992303042888092680316932101799050825029327451932294423206962992091245501388132624888803548)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11329470089733284695734191353233259101270291189,898207642114713809533614417196892732569045150051345056828989567294023298620268129587147666931019445023517,2009098880077761702631933017050561378366242,7358117004203735527699369305676956124468709128149267905413599050938071345691192283983189675497464903682339675,109644420801013191209314248386522677264223417032843908896317158841403281794893065332385012164558173033,33138012998280453672142994969984121425138428486238638905202105390554515264770388580440464288373779062988890330830211792352127,7358117004203735527699369305676919934250466563008336362648380799526726869932470416172364578264647629730329486,60277694498437001442913233352105328101379822084164291482815535509722946518486797243635818552110584917003891487689,109644420801013191209314248386522677264220604793174764772527908921574819235509797029600710310471250891,493794873331195915820345207620446847806503502513473875827626846620970730072135870766143315673794647944090114873996287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 179342627701049695519982616365052651678765686009936519111904630791569129341834821816371132218475218062135098610893113426658544994076539703495692330820293737629609972567930678271944061766744723185644803613521594326594468671283873011206895044798530822507509242363932488506126688869514859484843595452409571733533044912816852788492580452221043323766837931997114642606295027323400132990955346600766610544694401098584707180327244562587031399457410930928414047081691569925878254650600505403495875371341205166500751375951410754688829997860799783372544880713962211938645613957631772244620303344751899145835539275747317982355121256481353949833633254931012189016553124139296346068646767137108462257215105831050366215370808288103635408639123392968567577057609069607374503017873532636183260836282354871483598829202925298213355096179441435467571739001180830108578207203852436413684814370107221584542051875734672592124091096871445926759100810138521807458649411757271105074618497081738897310636317787499718160587664141791278484236205528674362803928656867592632988993465743245494759168272253610597074217845414554945616759711346887933927145953418411202440060668923155000546374890951078761023788118665258339279673351461641469945033396955958243419295140812311944279311961348089048567982147060352900923624753440542901801680286076611070197101544742326225971285476071247460296634761648364644393860906140652136429411891104719832029303256555378552844351900870485953736477423673935719898090037354140180743299688116798456604725927660010503860077754616208544737485918275431046770345898606647266350128797219974485009955358154333105869750200099835822520708948637346695602728029872969060333071818811274325847745366018895762716653923781685590607566336823944426340944731379273749236474869313283294429755887520262408618509715884702753029880565741854211091495185094233374818599371042093694356799475472282104209205163214867118782720709577757527065961552821578142526014511497534118338290230928265322748781631088849014602426675485855071534972603523995319757228322803904254415301371627692593364526857046585445281863657097980452735996682447803378751770437536992900194734145746738545342146840724910843923011805408638684120980758637016489037870194301229029739992619626074632280154205290171080866426112669919265767112223750510555541891748571902334821173607574027706173830373248957342252693868250922978335313331490589287889110545279223483683458522670964534648962812627921370412632322267506256211842366036364861287512680877242748664223233349854674352801866400687402466920645332204502122433388902365146687586446004038745681908161886297693156357088529271417030635431111467717916872024661780168485027409288720664810530737916934710821104803687629592101941477029333288692403130621641108)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4660951431707867745091552086219778990834874868265553112131232788495213852322048194733980399608071404002587721,2562385147830997682055869534232898948349909925818076429422195949714379981539791803172119162349527286847431305638801683690,1633829188361960518498931056060234863522955846684795093127010895633311405621913906475268420984,826535263452210327648864169804203555248602538554178887899748978654711542594882086500977118429599294928249,2965865385521175172017205009733711988847927491316302828941084463692156717463319689118704398552475143844596199596757202299,69453588600573953168116509130440249753911019726430704513387676074151859204475409997825259584253703555,620619780107341599813061336034309674231667486309372494627131366169832933320416389067075575201525634615731303718434180,4660951431707867745105479140431476337939519939804357125417938702547575743876130437276985640155013834361386390,568963797815901824351996104274875365092147811067572401383207127501863141638910497965699317359748172592541,26936109636613862862281541545407902,1112347978420332080414208959827434054293779937906315412964158940598589792882499709692318692773,312791155741088584235335636503039422405994863991450919686791651364453942054162375506885083251027843185095955347256742,171958756401410318429402588974578959850557129623975379843699746570733165025500355277213071438895546003763302266947520087053153704,568963797815901824351996104274875365092147811067572401381379269157068587259025392612664214851722082891178,2562385147830997682064892377365366899718342927560120850787755053848110573859697576085099247979934685741558280818966771161,30411136949499266549470160039041700731054965333697067371351643354227287661585259042572995237062479453100377123551583303480795,2562385147830997682064892711198905725609880040578793189055459293000800598830264283019298533713037770090852277277048288767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 64458932296672828368267642778833514643863536155726714588284877303456907656519987020050652088401307292178040351056293926973938536025893044240528853547510205425262580957620691482569307099532201564585463299279622596980786657788268483412446271954272395142554083595479389202691677453487826663556384578172734812131407767592028778409792604187100099946264556556639453510700530676916008416717147179353881498697068572948412527519329980768096462717561375437939964862206020992534044974267957495230655036424259656937857980690675812784291261431679246525346993823081410229479354970108683189138518178991061199496729974855263334494968584707463054848769553132449301280881241399519860019153563752091456670924356744263588227455797419915288498833983616205217944418260194115834420435610981806227113360226198518596818505936341259941558645405693214226067436638376355663343998607464330901270450422918465473392248157461344449783050804961417076069338354087131224804751880305057091337285940238041538949371827662289865834263082114688238064337100399762433485632367564986516054521065179816063268386334811738564452345513316883629734561708054184607433175420239402935673717609231170804470767967015887623887162471960619795174341423484029121241592761548306191335664470331595127681462574430017984300523135836213818900892443790289504791731466323101587129132453653295617371894056170042381901560279384704796468651224719523159185920504130776068509705980255205379766098660681872551000725068200536990695967516971774592362264264944712492712798595911875497542340757153887430545970496128999458335503182581454853703707023464654724051498692510009986872852321910665083379441262237810412149330739364702847464828023027685756292049001960211556753054860481894816750056312160677098183264740441468041475587661660956837065810027024903685351325664239768180676243766490646188280097181787251236278426570488902711636528370475394611359515026372494503534648940632226589154107282658468997274598312025317235638497190876357012924863634981382770550940860642327442452215999127330036047952518479468213495933110222186999419225890127943128819419081602685609668335994470141386072091715749197635813857734482796780327050838740133524640112636282844131731299801582547055314040372100567182582034892535739800443743058989037637309099620890051370893241149757904381094263763485186598708996398158443679720725519606301339141545962699266958057180853549224888487548541291483864469467429098202758807819262205082240486015083683580109321933396606846371147798769441483526512974942201550372953289011405824576591473538826276437594214438043480556626221452023767863152731266949123006459016050130199701042756284015254182583109425410130757257613927813022106705625177590397711026138324334421493920306072530080130826102890182430537413608958555352166901876552552867915584477740876884735592298662549604066509033307828221765534072370104765)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36030112684216379952481745640186155285621580777354768526786814050210543793373214881878804311404197393940238719804840146482819,568963797815901824354120994719288851348840424639727185275268591596970753607034310441867448390071972116102,4660951431707867745108959370961966458006738237283296276284229405266041431600217130459444800830783263848117895,38182514128550852567932595166920429223991199680267975913187012491631742815645880805899105166826484756962808542856,38182514128550852567789994690312429504679870749698881172676732020009825075021500749952176816156984995559831090825,38182514128550852567789994690312429504679870749698881172676732020009825075021500749952182862114320704005950518922,568963797815901824354060301149554905921697922232315627428032789153220101884501236287878226381381929383563,4660951431707867745108463565450461870824025834594737868973263865130586082048244569204719463474602373244106380,568963797815901824351996104274875365267394047225995081255983293354657665850695968715497377308266004067981,4660951431707867745091552086219778992270492034875351705649015139116754109581149294482575885490142816050984590,69453588600573953167968274447616621736742437405516977692380773112585877578538451281285542581949806223,4337685633254845384909652782182393663315265000733117654109343914961585134821376502055458258457571224430549952568068519568,5538028350021806774994781882381256278089266531089723672907162907509753630582760709718923373993840487521287018995173668497,69453588600573953167968274447616621736742437405516977692380773112587419051576686153964851991874221714,55317535860921028050998138567668685447744345883923624946603765978493472800988720658091569688967684454591483721363,4660951431707867745091552086219778992270492034875351705649015139027529350715543861854770618392772404190492308,568963797815901824351996104274875365267394047225995081255983293338321453782499352636771556636090314110613,4660951431707867745091552086219778992270492034875351705649015139116754109581149294482575147458228288971978392,38182514128550852567928533528170183645790419637014902565477471193167531843758926346422425960859700552314334066329,38182514128550852567932610584062271076682809460685211608795403459308259599563334068622273289343828860870684948122,4660951431707867745108461987017153789310549393737675070150651747867166930129622386574358018265597701200656028,568963797815901824354121016963130671143400662525446902949891466976219499845536453950967943646734083798685,568963797815901824354060301149554905921697922232315627428032789153220101884501236287878226381381929383582,20991059131033186422192413437096074891747859588319827386926286287187557305584133979217511352747543484981350241990375154759327,11539956796951374467730888231523512228652547135021720052441760527765155703821736925031368395332491473100578731512245808656697139371554470,568963797815901824354120994719288851348830550607948888686255932516662934195115918587562468550419197048487,69453588600573953168116513653679163528123552480271262509055508999749852949614668974019735280941119146,5376637732641374988141285799220898855898022601477650800182775306211228165130934833084338595997282319730551819352424953566,5376637732641374988141285799220898855898022601477650800182775306211228165130934822194637915941480730339404403853376992993,43162067047017856339699247370843874,8478221264718500142604106335543464769153145788795034303469786665947579831575184973281296354752228,8000292136371185334322895764681520722890863919537074954180697331048829140520000099361081503516514493743085286,38182514128550852567789994690312429492919405402709309127908521959502603144594558728501105206747084058568998106858,4660951431707867745091552086219778990834874868265553112116261896607133570963194991864746213417488843182028524,568963797815901824351996104274875365092147811067572401381379715280880197765429831010550066909865916348142,568963797815901824353696228588911650238576693528951935445290016050849010686964209506491667409946722547439,568963797815901824351996104274875365092147811469552126701731506510467786302648315644543693715288686180082,4660951431707867745091552086219778992270492034875351705649015139161355598648901375717354515035444484495226613,312791155741095304291583695604932578355537600641042079494611217411391594767858056108797050049516287833358763743622902,16855307643436555576711957643940105852758614439740799036015418620332390006482251607837861935691513,5303137763966861236668569906042699882486750402768133530482686775931619306946974196070216421077211189646309114,38182514128552219666454446602936645971491167415682316562233020869460244521899755541129747024352201366900880553724,568963797815901824352117617424181068244459667468058183747536565550962737657212253062714547295810624796413,4660951431707867745091552086219778992270492034875351705649015139027393236439466321415048275209618064123475710,8807608129509460723037408111463374718566766217122851014276344913192856372670931835821893246116670363777742592,568963797815901824351996104274875365092147811067572401381379269157063934879870875985988489049448130918145,529502640778179365267567460607054259657074095340359524487546037270938423881293479851449337163389668958583416615450370,4660951431707867745092547521938891311058613584379800740011377249908702470980352672536734187191582511434151690,171958756401410318429402588974578959850557129623975379843699746570733165025476403822782075817161069433362121959553191182751348494,72151889094243864628509956873268207593304707638493462011038721419241756097242618624182518020183948411510177511222,1227449572302037281338646338025955412356681145839261116807406429728268034324515617671485842786888546629431,224758866656814267221496145124509540776567965720113059239873308254486828247477348579094446206927569930096885119823299281764333369,10036473376512141937144082348579855832362432316,4660951431707867745108461987017153789310549393738478539172781243004937911175468142311621433893751407855646525,8807608129509460723037408111500467087463316203859515032429488361276766396042967361581992367447280540687906664,8478221264718500142598678581360465572492665898872752057789164635335198774119657302124140456687470,1677031148742571843706129690780564124743535,1131140548321544322213271296503640542170119292146507952459495592874594257887199300736905760018066279872442,4660951431707867745105479140424065644228331703296244148008029916715701265012401650278865900558964959347849158,568963797815901824353696184131987824317133206821536506582875715882627282024647338429796073010834798917586,38182514128550852567904085118293289241253103827460969361722760198708594947772495760416625323540022051534962538478,54458067521958810269680,31402720902684639447898033001090857290797572350730986237736495122803915227738892501313464867367189472095226357104546274195441,169715026434898247119036137681615062936484396953935902579650957176660571209211083396837421919413183263154057668817905017101555944916454062070,1408686132440403765612039758375767565003853183300737078315577259563386422540220690023322756450338885988844949550082043984747213993983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 427584654206960315277372469235512100094787792385991171039031288180219405126837494147471258677151673755233348667159832535248590449478785494313041898097447136407279067954407685317650441793681599626149816146186302392035977486718432900233683591343011021657254340564929528558526285249786098961440261036861585002694689022460724051156302511284636444002848356172958001533724729628681585081274618732541629173692665364727647857957642527583393936004996991039293195114501140956827412797053079954268120837527230441115265424904618090355216298430321348945422541314447710511444612812520750684238438880236952787139769534346717928063741364040406848312986408312647964860865785357178160980001400375685791859376141618306965061022468531892064810784601099229486247977655608697221356637615114331933103388934766605775427294069592817757333347451637135248772224064547320328087906348061056078262673276127206655433950478613087748475193912522963799692631651353765769780315639206104597420333646287079077173638234290136281478615078409486933690941315918412245048313090549875795302500536528925422988207567664736708383871932882275460012976075031234619388484443191048559683065678799631055888432820914309736208408260041025626448066732627950153103807011403949396569832110401701544457750898161368719178397543966586143987973082222622497035300784657306847678094355152717491087589370569250882231790071200366899097562889906466406529931629692323881481281792298131951947417841226388516095946143604749207285073107654618928629472133665184119421670659788404698015306922609498463416181768157936257823042204719592228519615512205559553339133024123337323074364268668607303292420599356340434991571439886523747663366763096894303385890462619367985779561846095304678357711285695071870926399249004663649578852392100470837254563560359931282644550881196217532905388879425956004144320017440140233801822743206703291281449749645604694745722393343207903444628154413228559074834836190177676358971310594031491875910977751110677555596655328114424411702812966588650102104367544672594445396331434754032366632434129726702650661408328641478159943337877779960465559467018981516564414751430869772556316588927900523195437339817816817862779170011369076602095370190254389508427384704325699030823314635203778419470008403981402668635008356722485211617144579440164251495333847310545953891459369341536807371277156849742138467341093019202170357999724863721058288928230220810551506454457083374141175169910401402936570485021194304556625145291911505314414090520295524201466884078366318369136796866092515196420079884742122141861444544951565724355394617727616730086489101385014957589769555456075620604692179580103158771135088749405397868702761099973472895835684890648410319254647259311876056063284856817815853338557934469121078243689326257953213056502669768131417210547309222821314405578035564646160169767684628277284395970656718401820463286631957100718482087973004388695411344609850378315913131304680450183968723337191065773646936778244806543796511296013996827679746213228081018177393875126012441177835831075293957480596623474860886770387419696094738953959119941812779088481168)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [568963797815901824353696184134701701408632805151776451544016838722938297290139349216497379025470380685346,568963797815901824352117617424181068244444855516537134813780950463891082442851578708846566950246887307299,568963797815901824353210368676058040846828824512771626391065163793725958148533169903604572088916244543524,69453588600573953168116507321188855420845466233134063752639115866808348803841596881300509460611053605,4660951431707867745108463565576451806981130997304102822869978057780268636157699154240069480251653923614603382,36997413005813306931700097079228535,76360514105272211387569656697003735337248788061219371203472551338829934883621312702634573490528791778287620831353,24169095719319263934128835344944636921943042796969657323968021690711775692365395873607719141971594116896882243506825449258374706199902331,4660951431707867745091552086219778992270492034875351705649015139027393236439466321421093199455596389349832828,69453588600573953168116501893213641290670246172320064886526652502368898862005579807818128976133601406,4660951431707867745091552086219778990834874868265553112131232788495213852322048194733980399608091195211888767,568963797815901824353210442796566525984039073598920331374037663850917299609891475283833225224558393538807,69453588600573953167968274447616621738389147264463068868049450252880079874834678483166552373728491768,69453588600573953168020161064281169239717748182754464335356678349505195771943283018855680522101831929,568963797815901824352421159438591338411790832185795825382456734963093065120158670437620248002510482159868,568963797815901824354181703122170905382311593333553014506467902453026996838983966754672581715585335933182,4660951431707867745092547521938891311058492256391472208394493546200195747373949513290008933939483974320634115,49906493750210116293940792679768573571948752499962629257890293563418739750058720757002780832185041539729765546249,39666707295516715637780712738613000470435918679608128310043360300744828752465866275348957148599036288590160463943432142960912,69453588600573953168020161064281169239717748182754464335356651112292305842849434777945020221318347227,4660951431707867745107965756583882496305543905018464862756008242951110073742812640117519176567955935908182522,2562385147830997682063526013239816633846678628737884976997865150450717145910226947226538557548582911219264787962742815231]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 22370980471802890236117920868717520510431631348044411666485358401697735290293368765417446247161450380268790538028298835085805774942247733606614832023819075499349371867650867086078060081146785504643073120181311030196998182127501879916147790644699724135504408139837974642975083318992645743604241272592038767854684859849430415626689908742456568371809509279924872843720963575183192791806581173177647172987300214163232799004012134338422477969496616140655495555352296584214314877049472055932937341132165849064231073777520082319578508876315147276393531980669587065341205178136788247667891082794861126212750379959009099155290420693548307027640029787858305749279949572799268706232736969071206685252904041756948308326239194152552241314672241711062192066685959360012633009409778490805158619657854456994881353437964120179753462675208721273640955319359654129229120116884610371582053446714677087127462055715485869452663022334289290829646827995289061422700973437179333815149270084917265007417440651361827278856659980797499392963206139204906480914061411090130240124546297120852183876544216162289832312142971210292604656857694692688091770987135875852184686332335277751365189966250495047230418850300160308282001243359763719770727081781146317805274660850225652910763210897867683694901854802698034812437825441051633193177779947826285146387974971314736516885589458095381035005484403888726818268367855796207432210639176106173352083859732529034086089835165218642187389189468765795467282498880811814113058636785225605917033066273962331928921937850224088750211906187448006470152622929752922878666806845887525753500947553631472808959947644083558039982289966260685837972434223336932122128119580140478418200502315870135470272231043221993956267683453331408005807914276140718377531517723997623180175352500912249406980687518628304144450382653023261573441484852799891938141716360453869038804681752257380187081802070783446472558870326769553555757449720802860238026041642473353441174024252310930159142920376914131628847456265990055500301441760787033332234280115348250073928358245621079730723212705327642176377994403326054369124087961016175887121320480421471689318552339812603167353359499644636145302664681359934483868808071396179539542176881858665616994209258593553039664609647986310465831777023984584671816579566283715149356672108997024919556709393110668276655269403772088355341989379551551065822204347434874861601406704195299064839281709126872067958706953684019450586172976871651947073108642222712972989106957522699735947135573370355283128475235076008171307770179937471830225615359384720572226716572672273057221267347435712114899052190868770130523624119944746157636195481586677008695340949720366036079619607440947628808698027140678722888696582091268342071391913763421618228789854740162303043143337277256570929257112527894708691745035396629828548459424863558069658897446373052362541505556)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8478221264718500142580586067417134916957732932465144572187091200230994365582206393778920170306118,1547507725215742118025555009304405632958984061685414473,312791155741088584236036560215618043537222622223231234991279248120753071012019738181363789796059480145075175839349322,127612784377265606131981813046359276112,15577732467927930598208705726167636,2562385147831052732756653634395607681888564021737208110704798353159303751568323198968781880620587648655989332712666282582,138078680215032265712901287242517492152644223161013399243001495014840053366679016516491030334560909918,69453588600573953167968274447616621736742437405516977692380773112588068088684003007418402909678844512,2618983257210600551123058102523333690702442,4660951431707867745091552086219778992270492034875351705649015139116754120879749527839547364335045815744707181,69453588600573953167968274447616621736742437405516977692380773113917620603022577307048993124100717168,826535263452210327648864169804203555248602538554178887899748978654711543325137965124782168717854521801331,824295518710032523438306727523635110970502285419756545820888369927787995364313697269463518886021845596790,2057532671317938913172625468796273661169985273760085029539824518022735216948090576577044265591,69453588600573953168116500082526616314310159242281692674690571739535741493838488594846524092360800888,568963797815901824351996104274875365092147811067572401383207127501857159545012088583940719388696367970938,26936159182021465998391956910684796,976598161178123209756212802602289321882756078681582183924433254535801414799117959739625772409486466726525,568963797815901824351996104274875365092147811067572401381379626034339272424894921636497533487712982645374,1225155440819264731777177854727458594929280,536890516940003334767844462983588268390362362519268132914673323898229086000510330657328887310650080386135567643032193,379282492154425413270753579483541769616373543779057532993111397873758892902484045518647906431815148167381411321461378,379282492154425413270753579483541769616373543779057532992508673480574988486123355820280742809632868380028566469982851,75909557226681998360512834863223014602111855546540409731397133280221273211886291348467182246775120902593945123462,379282492154425413270753579483541769616373543779057532992910530618226519118041300257835437760588088323640137355475592,44194838188904153883713558461274385286091677715127212240340503179322578314455572036912765408334425556575987022474,1104513790623116273063050930170096794651370762398710411,4398207114772507318418181840843036533403589555637662393490198215449921990629477261085242612355696961855843540286228773516,3349168101799700665794255511827909063943743194939390694121948144665031804521911355092089019228213295969293344093182737040,341204371401633878715980278515132461653965858374673554886431197305445514704871694078526427155673778729942285794920610415186655889,3712296990905672186214619145390832608771358072961067794354448651639073200877106816719007023484184991170774767048444721812,38483182627598191473486361544208600695707833586077988845633757407773421589459414779218680536313981774622904924822,44194838188904153883713558461274385286091677715127212240414089913549374304165239469985729434378074743096060525207,2562385147830997682055869534232898948349909927628321729157320603215463911437082171376887497587819262673010279222259858072,568963797815901824352117617424181068244451437534766419637949570340621311844871509652309101269700281744025,20991059131031533011401683224435908184882462112300776931868418723967594448436506112799773301437965704444624975019869168843420,529502640778179365267567460607551704406642235157251891015897311972018332719480127813183053013634272225074715889351325,4660951431707867745091552086219778990834888354822913711902893919151233976333648842943037174183686822246333087,38182514128550852567789994690312429492919294920831411094579059004084479464313576914032843232220332726255223945890,826535263452210327648864229101513930984363416148551142542581226765950340078405285811646168064070401505960,69453588600573953167968274447616621725224307336871291035671925811375105253671530456601022070521969321,8478221264718500142614057218212296629697358920319218420550927055173604161531147762500191419218602,568963797815901824351996104274875365280883895194048573987447041294060825991765841857766444865278135351979,69453588600573953168235071181905628098426708170599733216121570123660440895883836607179564769234500268,561516770812749880994642775885586648229140927946016442383411005927403802179768570645046307598324527521355102001674925,561516770812749880994642775885586648214319540523639969369193919846291749974550012607844315401273956768342221407763118,69453588600573953168338820893862317332712178127133777990173754396389325467276045795953466445115013807,69453588600573953168235071181905628098423895930930589092332320204498377226052228844976642600172894897,568963797815901824351996104274875365280893768221392501223699971109156170175974894289138343251243197119154,568963797815901824351996104278494089033286075911075538267151706922791065368984417051837708819199617514163,4734189810298395324030925650613,69453588600573953168338862508079963713325679316062842040251803969215232166637399149782764879251356342,8478221264718500142614057218212296629697358920319218420550927055173604161531147762500191419218615,69453588600576937472037386722856032749438762422565386159263988115900889192353109245792762902626810552,568963797815901824353574619093350365047632806442097452787720600623997629733542948017972838327825222187706,36672854840489112159487731209386685,568963797815950718191939231507629097278168606977801659811085199699156151943089670286173039444337627347646,8478221264718500142614057218212296629697358920319218420550927055173604161531147762500191419218623,676028851321021334838230157274755819905351790021289530018220699520003103854098825461755562107960173997161534078433984,690804603644669264542834797312309675082256692247714072518701309546595249518410279441035911953542017362464019574799041,620620080775840645785502497244206930445568099512863680260187491225763203276456894870328468527075569039535368489253573,84326733843343416081889013343787802134064537627883265510089895429836760168082100883982576435421514029410998663878,75759250501384473100697874334213032400471927180711717197860651573835001013999666501795439704313966294998397860551,68544527687103256857229462169246241051628922044007142378323554921344184603985455946805338046796821755319822695112,61329804872822041114395214366794235038224660796518528253912953616671845659939510733588887416152136541447068433097,81320599337392909550190472709463348554765531393604993304731649425950174359115731788258440653326256161365310945995,4660951431708034627252741521014585513008082070204814797090017807791613627962634691193809765586192419285744333,4660951431707867745112939899685183999205423268602522234990049320566443834532749198293965924589899905979497166,620620080775840645784935125687792442104459110788831488196163188712552770674320321517934970639538485767998957947042516,75759250501384473033948279461684518208738068681072987453445859431468523113617522133043175147535420776623963749077,561516770812749880994642775885584523153417410994012719167878978949976313241921441900632138782010620284835016223079127,4660951431707867745092547521938891311058451816471471482434801545677565217927939057573375123080762318905260763,1075146929833946595020740559386810003879434291002734872562000841623423707842324901326298268077930051648220,591068576128544786375659087866684358732028046049467233735832097869913148840730176106430330823683025117845096499362525,1075146929833946595020740611261665982197089840762536156454183559888376838049297591003295903623012130339550,568963797815901824352117617424181068244444855516537134813780950463891082442851578708846566950246887308000,8825951638127611078502792926117149837036530923679694728921782489288118533140948582723779603021594301592353505,620619780107341599813061336034309188497738234158111161042600123054843211921024902687665379024978390765869474945022690,75909557226681997793133125826613244087017957932018570604751822966302015997410460027256206755675102289572002904805,1390305496554697542585913365921649208585024318055582200327019269274205254607935875226322006153857755307990672288834199452335678897779798595189479,5659071313057130615134903126915166942970310208310059760044188583650391445688088573089306280841134827542602098872338725610,72151889094243864628509956873267955617958282693422556811254682985226709355733151589916582571790861561839384378091,38182514128550852567802224367111785704683377000824235751352602255048892586022469704281975338849286668168621832940,502413761518158160809125726468552810867418702465720066479246463084960052217811755248722209060811569229339872645462765,69453588600573953168116500082526616314310159242281692674690571739535741384898555621365413542478592752,4337685633254845360271913238039342347866711662628080152194958859154286195521219580271859067872591293179040501685901441779,21807690629741954180528346854096181145829022051248404759458887983274576937725104732944347585159885945704567275722540906835570905862748918,1408686132440403765612039758373524812124359516946481316717776455724257382672696619402831894116492744251166145237343680017744902863613,20991059131032284581840624183140324602595400987250141168636855867171136191672803511533082536713485456267116845531672434817894,123564946764793264556132661218054801346744531258394063425121437294212961630317586067913417767335669711224203110367190110465952671729973312403,2562385147831089426494216452104144319225539355497500548869972348472141184036152269078929752124566301004052435586489891744,573444107586118451855873340332842703023431114199065781896437480526882271299505691530120337506388951546785,824295518710032523438306794231639197894478277759859533563707340274265566808300451554064931414832635296710,46299132343069509056657060934256469482217549240983320560579721025622388774396938185254155784084654812060390112202,55467842586218553377583065325863203017496499994995306268462101342915925176862677288361319090109565752719410576375,1625031840826483817493421197159549430917494236635586898047773788269210157872745932188618090732936778072990011457634676307716113683319881728113663]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 205333758463380922413921843017273988153139043303762608044391653367347651344409518951555035369937533126502958971012493862310398501040096795734274695215655803867517829694333021323144024807852892624449175986653195372809617637092067515500709704079851289222990918137658719672267723546609525825897909278852372893193187944375425030775637652318505579944821170643238150952116423110252965256114282044157219902513930030221037981271892652824803219180684629106885546716840688129209584789598762663443167081624799526935580181689180427073048008270503761385306145108435988977864236691845881090047348005604531577371483432773360075852081518996462201784273730198022829519593407395731696884947026335126516927213402105662489409858027160325739051719907170457323643674071005405175293494618247502968608197112152408906547418276234049173209043397103208886373244233885284978850179921865904667933340243577206336379057507003749191680325883961688513888606558538901350767153281228712095851766685529456304829390417542691757360770077509846460679355760678566928455067856626014506300008950968255957929758381227408384593202588837317051905721907210977715646197599686277275861625415205596720729464326566703131326673737067136772441715109099754655507189118773553984051125715461763300349602884027653225395056832718900181321959324360930267312226666308597705994945300998014538053453275323897777986127219155555960903488460508656909551714337619356253021224709524906069706371589280781239497258498562506753338689017569070101969662720885989558400946848730689628593841322244921788528551670129953357516954711273554351976477836249934995961726153483676092210172137315874557815110834859210094584311350008572846621440160817186522482933975200922894010885872520595634717049817023534225542436250601819091566674689808761343554262676310853363845621033260037517159010794421822235240561005802638906979220989241524577733269435596109929878368312330443610572379888243015549652776110216727352716588999022968574136645696580726878487756905253466712848822238281882127084550215769305259308141876026525797275593874768632371296292468009199289380765901363041523979036305235186728629083292809289994359540139645752570080313990766012226014091627230187766301663103937361868794739017492189289159983575113480446581983529709437170966470504402317257980583453132793674987500470173520872729117392195344229747827226281714381499721694543358975309449093393968015456121970508696800940654941379077599811671639879586877942927660675992969104558604134853317837461510163273995114623474727224431679378365684452663105470735222997302476615548953801269368195640683782289081508891325103391144926547135374540777197968778352899405153819116568161715477580032663206282042391015815226907661842406120298404888995062787985544404146942831728889956069226451578793832652858949310383157570459546455943659061094908982300907199303687018299641829938733459060991513672301282003369171613385999377076484067109679812406171185593229439629336971139236614189055605848216474503681229735165214751452683537430609327137522754243070096777832529041307272437794592970419726517183785671804156830610611532042386907150751956456551496292427931047071352825031388179289799306478460694710724175724540277294402428876910320244023062062784197681695228188679354410112808545589648981288857436137183800118092826287606628156641279407425239990798216805769226151788)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4660951431707867745108959188740414270249741198568645827734692302885014942994835526856412833676040776787803179,69453588600573953167983107595725228057182205467551684204843604717865943101209631454448680091493973037,312791155741088584235335636503039422405994863991450919685786824679237337199986454454175849827267012547985959660141626,140908472136508109476480348811873795133,15578148459308954308956952320293956,2009173982757597765012458989282091300142154,8478221264718500142582395318811467982511569520081142640545790965595485076139027858189349040536653,38182514128550852567789994690312429492919294920831411094530019146045841752653623111143818162148464836009061891154,336554774872716042488279799884066789644529134988280414482279482489229206436947,312791155741099783507594830645329017272174239655279736679306163906288033633137536197017052124969321452745951086231008,1034939119228332536935333526844033922483773150938891197040683017080698402737690633931952602617,291106575314671762357056818597677194443436427138641452517007054390329296216331058832594580165421115726052711978302617633199078907,69453588600573953168109097531882333219892574855817751157222552483783577617473393955041943564142624252,12316335193100725526345733352187389763781427151633121281184010805566750906207065231877096530361853,16855307644432659451435154477797688007312174261641008417321474222188967823490926400675890965102078,8478221264718500142582395429414657412421786554226761212549098982449160873497108576869564540894719]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 41934434988393399660080691558381982080623431772206034271671435416580752246681444405896389018069559554546637309647065730381131435291963986406846331793525302827598531514878179201312422361510073574943810353584326837923916691978902092508983470009055109680029483933782836640496401127337408866789165532047314925558743759090204218091366338151964413374759517608872897088950786843277896783954940169133513341524499570966617110975572848995355707396808424509949056026674639666557004938066800224166391041074051536476994902134767663130188902990590207085151073093125079384132900831120708355496298288223550689867721043388364133438326592272030680487478212262582193414784614800419416028600622331336247641825595566244519682187598158412862472173264336195216744292275675827414402391943567767876594553513081451411504493046086437022699149301693185382757216294941497988982137882441063682394036756710498274508768773345687265757300433667308331405474574440706154906944437205899515786389513276419340682335955058080916544322427803111860833250640242743522369851286597142848930199175583533957213530976795211761073063726311259188153165152614626925160369259058202647723994233785241388169474755599818331180850297943060584165163344925219237911026499495555102691959884223978593370341783287663434903411351982099483802926496970693643040189760077432663865214143425880325927067105842231055985241779935242488748027200524086517040299699616504052239870021258348584186424318293145031255629263052569415929934740551028952919012908870472210779882607198260495572951830088793716923479612453126669200814243500683212059317867798707797783308111115712566625440826573737599361364186988398712292011673768290466839069231566153894531125746871297516582768011332494987206769854861149113133339564005259551056167427357270481419869134994602611986786783883581475785244207758637392316270909225933221194661480170937325521201870336647952873416889288048131404793812954905609897229356017044143339460081464989142002036838822315343117919616407738225774655399074537485404205962597868197569934444708137668176349533867523345968088575863736259095415315219812480470819081668380727327428522836610390594007939559112165109798551315171217865351634372601255756160557564530482798591937377794598638889884818323120085836626238080633180781979527221584078621636892937140132440157866028408454255386455756830827640273374782526224442593975365297206794462212679566133704106116362490364450966759396640031750397566935564844066637113647219225270819848320515357345581224881517706066682804273108447993121165745296436928855944676632794172912677462197094428545662803913698393939421861352546582326058655855993643841288835376296824205767524434771835818968162489980555190027090212609179142732883027868246803106261995437793175144135736871552300982321383060782491078675587803361989614786673897498813040910128097830107794103550283568304650831707629)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [45998518892474457802732679559608596123117747957796960348682369255439585938350047418519187760199901443041523777025,4660951431707867745091552086219778990834874868265553112125246477788652026796130850197525346175631188864122370,4660951431707867745091552086219778990834874868265553112125246477833422297912123418226140489300062945562181123,453161253772665061793776751146341871187909921015755345990533282670785302841443697895776259648203987951242744491523589,5394877708606464097133002741854783360118613002334864775441173085150070105488920823826509419928594251165842950,5394877708606464097133002741854783360118613002334864775432190329507150669163468689372267892926879508314832391,162265202058753870170338499296326105474204352939771266500181085066075010117109524937386964239739437575784870551936611053748130716099375382037,38182514128552219666454458538147944180432092843683212095551261208347501561962168641355002510057239841711730048668,38182514128553860104498025406717017606544399725457636580473844759457450071792922910826388704752260419058963431074,8478221264718500142574252251906325895799456453181526961431817657822275343913811132255836039134883,8478221264718500142574252251906325894192420329207921269002920631271375121603856539169223453294244,69453588600573953167968274447616621738389147362554757566827031407966409422791546523447109145719848613,8478221264718500142606820212634964367483729024731412746108590102985893632616100942316018216320678,68544527687103256957353854478221026393349553286577144698387929668736785885565187085918464100163118779492026400423,1034939119228332536940192531520055740929853383828029592352408087789715169530451664521075474088,8478221264718864437504563808942386810234223928535813740144529799304307731306197699959230879088297,1034939119228332536940192531520055740929853383828029592352408087789715169530451664521075474090,75759287204082110081238097808130728814156262147566367219261168362519922274958117049600611698527573402440408612525,117846611018949485925711131738213757384297802545825001539399823237994040107210291674799028248156159662,9247955383469784314050033488063114306698233298426723290754474069071655397216756164738518916824492132746247855,7486548446389409315722072066259061894314533788637515655995233595785137409660584548853562045690278510445313713,568963797815922195709563173951975770630869393335548681285402564427687210444657523645150400129327255633586,568963797815901824354606921348289062403005770093081327513433754951958475895110954687649931257709517192883,49907778116154852507455603320336560441904412587803715865033647774767471296617971344879362235852267745415956381364,75759287204082110081168838584935600842829481297464781273945701747137789388955117372794764788427831792145436622517,9247955383469784305901889582725160914152596274545042413750715262630434950392763932224814747295861088022806198,568963797815901824352117617424181068244439919002865171195654485556343410391336630501249666210656841481911,1077386674576124399231297964613909892216373403769493985464084776524428531877299707301836150578434183118520,9266303372397704808732071023756499522341059317873360669525369014441164062183893788803185988503140540245720762,169715026434899602366444502675982569407351601325144311563356844393823883619132797268838135516828339270994955113125588250146218447606923771579,61329804872822041114395230281805763045339197078334969052642390513300787624244599029127542548055873029096190623421,568963797815901824352117617424181068244444855516537134813780950463891082442851578708846566950246887308990,171958756401416475294438447067080665542524355096006020107150446255402512533288161548197252699766531479350537811626957433391398591,8478221264718500142606820212634964367483385733756175426310097681213180782294859760406481818730177,8478221264718500142592346201480299843055439360630089437828438933048539063036061738755169930297027,38182514128552219666454447100259889803732206989169889731360615711216800980607609399049901688504838101318653558468,568963797815901824351996104274875365092147811469552126701731506510467785572481569913083558453187639885509,171958756401410318430320118342302844733669785357366566288642538099479648677392775551095968758576177287562417149724438899030343373,9247955383469784305899402844815048033271244188917079422154989774916512947749702868861671209967092135289274062,64636552829367598299263606031134553186223484003532533634508888288184100880037581066054356322152105491270404783823,4660951431707867745091552086219778990834874868265553112116261896473214746950119584095714161156044225142439638,1131140548388391700284676638640340685605160506506640157899897806881791453192126533936415487432481484947362,8478221264718500142574252251906325892987069652491396686157276606938117313359869319733120900120516,312791155741088584235903069179487447573290135388855394228999384149533073768161025698574342561419654825663433833299926,2040856853629321146968143031110926134020521916256103624908740854118748409388773877676351259116909684930600604292767318881599521669119]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 877425745442653110620016629358839295088336204249442771598841361465150246673055898090593428163044216947910126596330094130281154355460371438877390155259126228913888758582590410828851736335701089461046230199900983619453579203365108900374392597370505014364125257608107076288848589631802109272136462024888284378134222824792750570504285960222911722697604137022250389272751196856682166242475238228451301598243646119669736796438554596692492370985924246260366348972567847732277578943738837419343241944758511310887329990281930188026594937805349320347376839421668665144418976521998280408171327359346576261033330713128311880475700164924338384338036179840288202834453320337539864806789209585679364649830566843817578098671365879314376059370878900568783834815863969867758115854964440746034397852149367002935512268076102181921249778614113598438843682199402056128117971990414078451679191974871462606908817616122863774233291148780279745504368968266801752918796103525459137249809318766427221031390423983166049544069240465059025885167142441650860392742040942434595770433973484446363303293830714454076931337527225893568504901748681476945186115437357251731244201762898609482336617128884529383893925531841775576762000671792487295897697596123734051265398686070801349991222235936207770505400654120450795994656520095376953529578082341897407000507646985100989725750530319142693485289785102697842528544397018020845529492103038975175514058284446413973222241852782291639389723950711565979581936428364705435829237276164736480988734255460812351869317496128575482157991939797137256592279217180690167656493912854524972326346548885765287023488194737250112291102402246553229133693848572524774293116752669076765375378818966310473081677701281420215191240284809451463533718060341534834280317507844565885456495909162390758083575086355384330523156419592365396064465513930657388650063306546864785483201951143633818314823571051496623227572911146596450473239564471036667711570696969479354773335177549985682690548029042340829199385747875773827961163752886182152086953024287380764194549216466788186523449881193601451016877423958697538458288558821145979084199327103327099417406637784986349088990779428229403108405438927215372192587079105049123035298401159709879975140241309502466955495240635632977776983981303841504371227617763345590168889770111865386620085078081076948595845567480259092007468547801404941834347190733338505836916693099559459199122620896752691728222543805269883303786413407684607758748095681440741276269060166689507749247938061965978133572815382392271496828084292655021009732000885421534344227743732889314668504767742238801257182803008628167163751492319312701647476264636936475118164892017795228970644766969659100768842429450395935308676377447543579965952283905165038097354224965972339110460935635830845301775809441407908571867252819794167538548521503275516721552183985139821045144253324171758860692969266826510012356705096362679892881640311079746668016984180849831467808759456657061460999236975007856667764703632549334825681550673339621631793262367560947459629453380377346325632120938478)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [38182514128550852567798149299723397620192162415832878373465551523294579703421738124928259446487880287932068774140,1034939119228332536935333526844033922483773150938891197040683017179733605880521055923882541433,12316335193100725526345733462615331312430447750589215077616418044784494460933250114477484111151484,8478221264718500142583299944508634515287972877426285695027402215496605219822195463946304827277823]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 23476505095315217108176637777331801008955540526451780943265917447676088373518832269419942074646570863342010746649354322289423322998735560485820898320697356238427272930735041783303769150923550588463264273057657719040150173479006636679540766046952355023256175137946777371791865049768751021177138188743754013370771467560560166406988518078294780105766255666463837685478757152207875930583164187865548622111183282155844065456556995468909212431703925304245149909646847973133544081782177454099276752280993929723140221550325266912253331270541574851518381748587214478820937578042277726081712971663892073126701564190129746644027323311603956433749865820639893188772314801765368150141279529690274157436805998715376279865064782891849629995255680768096565059714057377825964187823156991515099109605081531491098372498285551563700089547231615857051498794192763363660364155747741917459526353911565756300088865093920666203080128795483628391758081700839212128451049622836973177918062379265900862262532168588340591850876027378684519693607628209673931004851559250962380904960206938342785795488971940165918268777575407928538021152609976160430730379183768083199830004595049471302131584980628499459161615793118668405965449655990805715455224595276563703051061339491655970869310803740410161926802529480090228351257499573081433115463469360748668217357431455740059324615523829926723768915484980054732776469968309598693880004470622045366500719503001498913536492673587505965609232948811920438932418739020465321880874459793586053303116071516054545510784870041378335712119777895089698711136639325220305792683947360736379635607643593138439699364298936121954234785307709118172094433085068095809193914941085003289773999646316855595536211167633500424673626231579515007446124659557243037489066235541548904180148724713135567048903832993644945322598066310064808989515687042033569235625574580212049107010263223141595292653480716020190071159640395658639686092928339769142730068938470695390044764024138713402003947362407408641235289351098328981264328590986788088950593216095982225385298579387635539180494277289189902053527042727734626485426170494034147764707864828247911646966381828207034412059064864459912989902292815417366974666337386960054478759960109894823931869377366127672030480130884361260771180375756288026741284898091664592065308096553388143855006413650664727731853375101246255360128420961854827487342885506668692967526309626012418869357536936226801534411402536911611422517348226620571997626440256876882823568199504300224896054511057468108952239275105112161062391115949307493928523126579219219805695415749333530480829526106882725864172752222027158538846472306299692186427690617831419112107563857847362073562033537623707060556090814638473322488651694129779922183758009894394090850971785091201743479052)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [126335341702677311637613955913578359678194964714220116826255251097603211717868116183728664]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 25 s25 16896 (Replay.Compact.unpack 25 16896 1559365859497181861847502703459303439255342014188828341622146938295761953707350902201142258798713331600288653762439665218219861602119694812062)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411132397774884003796731053569355688097079933258964350009352 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 16920
  rw [show get s26 16920 = 33471151064761179411132397774884003796731053569355688097079933258964350009352 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411132397774884003796731053569355688097079933258964350009352)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b54 : f 54 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411132397774884003796731053569355688097079933258964350009352 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411132397774884003796731053569355688097079933258964350009352 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=46 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = false := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b54 : total t p u 54 = false := by
    have eq : total t p u 54 = true ↔ (∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 53 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 53 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
