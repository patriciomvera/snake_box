import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673446877058981934644903940))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 24740152582149)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 44531361898505)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4325653) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4227353) (leaf 4260121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4325661) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431771)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 34638307647527) (leaf 4210983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 22542605918217)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4243755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 32439284441139)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))) (.fork (.fork (leaf 4358451) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4325685) (leaf 30239992635415)) (.fork (leaf 65425170161703) (.fork (leaf 100613300412471) (leaf 65424633159703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 66528439902263)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576115739) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 34638576148527) (leaf 34638307647519)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 4358463) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271)) (.fork (leaf 4211015) (.fork (leaf 4391239) (leaf 57729259986953)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 44535523156043)) (.fork (leaf 51132727140421) (.fork (leaf 51132727140365) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 4211023) (leaf 44535523156041)) (.fork (leaf 44535523155985) (leaf 44535523123217))) (.fork (.fork (leaf 44535388905489) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 65426780905495)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 66528440164439) (leaf 48934106603545))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 67626206978075) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 52232909938767)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124802288099427) (leaf 124801348558915)) (.fork (leaf 124801348558883) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358501) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 4276585) (leaf 67627146567723)) (.fork (leaf 59930564993069) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 4334095) (leaf 67627952005219))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4211063) (leaf 4325751)) (.fork (leaf 66528440393833) (.fork (leaf 66528306077785) (leaf 66528305946681))))) (.fork (.fork (.fork (leaf 70926621024345) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607261) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70926889590849) (.fork (leaf 74225961426947) (leaf 80823031193603)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 970595771292620742025836265480)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221748859011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 88520417992845) (leaf 88520417992841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79724190703633) (leaf 88520417992721)) (.fork (leaf 114909770817673) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875364007)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (leaf 4571559))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 105015105904807) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 100617462112307)) (.fork (leaf 1074605100974796305447552958514) (leaf 4555187))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 106115691389111)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184553) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 106115691405495) (leaf 140200686117051))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200551866551))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 106115691389089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557171361) (leaf 141300197695649)) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 119311307448517) (leaf 4440517)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076506712518494186946630)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538831) (leaf 4587983)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 119311441764563))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 135804116066391) (leaf 1163737994057486516208356474966)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 140204310257879))) (.fork (.fork (leaf 4407767) (leaf 4522455)) (.fork (leaf 4587991) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136904298930377))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 123710025212065)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 4473317) (leaf 128108608643239))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4424169) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (.fork (leaf 141303419347177) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 138005287166179)) (.fork (leaf 134705544077493) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578889967) (leaf 1262776220732490710621275799678)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4489727) (leaf 4522495))) (.fork (.fork (leaf 4588031) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 99517815234611) (leaf 138000722780211)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 9866182672) (leaf 83572547584016)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12215017526)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 95668786282536))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (leaf 3285131))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3940491) (leaf 4071563))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29461970960)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 31475236880)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 34293809168) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2465939))))) (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (leaf 2695315))) (.fork (.fork (leaf 2728083) (leaf 2793619)) (.fork (leaf 2810003) (.fork (leaf 3088531) (leaf 3121299)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩,⟨(endpointC h 8 1 42 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))))) (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 20737884184)))) (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 28522512408)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 21 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 31072649240) (leaf 32280608792))) (.fork (.fork (leaf 33354350616) (leaf 34293874712)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 18322096168) (leaf 18858967080))))) (.fork (.fork (.fork (leaf 19127402536) (leaf 19932708904)) (.fork (leaf 20738015272) (leaf 21543321640))) (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 25301418024) (.fork (leaf 26912030760) (leaf 28925296680)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 13 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 31072780328) (leaf 32280739880))) (.fork (.fork (leaf 33354481704) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20738064430) (leaf 20872282158)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 26 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 31609700398)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20201259062) (.fork (leaf 21543436342) (leaf 22080307254))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 28925411382) (.fork (leaf 30133370934) (leaf 34294120502)))) (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20201340992)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 21 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 31609847872))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 1 1 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 3088451))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3940419)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 22080454728) (.fork (leaf 25301680200) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 34294267976) (leaf 18859278414))) (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 35 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 28522954830)) (.fork (leaf 28925608014) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 26912407638)) (.fork (leaf 28925673558) (.fork (leaf 30133633110) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 22 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673446877058981934644903940))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 44531361898505)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4325653) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4325661) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 34638307647527) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 22542605918217)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 32439284441139)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))) (.fork (.fork (leaf 4358451) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4325685) (leaf 30239992635415)) (.fork (leaf 65425170161703) (.fork (leaf 100613300412471) (leaf 65424633159703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 66528439902263)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576115739) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 34638576148527) (leaf 34638307647519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4211007)) (.fork (leaf 4358463) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271)) (.fork (leaf 4211015) (.fork (leaf 4391239) (leaf 57729259986953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 44535523156043)) (.fork (leaf 51132727140421) (.fork (leaf 51132727140365) (leaf 822053845287203943693542785036)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 4211023) (leaf 44535523156041)) (.fork (leaf 44535523155985) (leaf 44535523123217))) (.fork (.fork (leaf 44535388905489) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 65426780905495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 66528440164439) (leaf 48934106603545))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 67626206978075) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 52232909938767)))))) (.fork (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124802288099427) (leaf 124801348558915)) (.fork (leaf 124801348558883) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358501) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 4276585) (leaf 67627146567723)) (.fork (leaf 59930564993069) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 4334095) (leaf 67627952005219))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 66528440377431) (leaf 66528440377399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4211063) (leaf 4325751)) (.fork (leaf 66528440393833) (.fork (leaf 66528306077785) (leaf 66528305946681))))) (.fork (.fork (.fork (leaf 70926621024345) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607261) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70926889590849) (.fork (leaf 74225961426947) (leaf 80823031193603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 970595771292620742025836265480)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 88520417992845) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 79724190703633) (leaf 88520417992721)) (.fork (leaf 114909770817673) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875364007)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (leaf 4571559))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 105015105904807) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 100617462112307)) (.fork (leaf 1074605100974796305447552958514) (leaf 4555187))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 106115691389111)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184553) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 106115691405495) (leaf 140200686117051))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200551866551))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 106115691389089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557171361) (leaf 141300197695649)) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 119311307448517) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076506712518494186946630)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 4538831) (leaf 4587983)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 119311441764563))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 135804116066391) (leaf 1163737994057486516208356474966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 140204310257879))) (.fork (.fork (leaf 4407767) (leaf 4522455)) (.fork (leaf 4587991) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136904298930377))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 123710025212065)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 4473317) (leaf 128108608643239))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4424169) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (.fork (leaf 141303419347177) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 138005287166179)) (.fork (leaf 134705544077493) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578889967) (leaf 1262776220732490710621275799678)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4489727) (leaf 4522495))) (.fork (.fork (leaf 4588031) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 99517815234611) (leaf 138000722780211)))))) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 9866182672) (leaf 83572547584016)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 95668786282536))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (leaf 3285131))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3940491) (leaf 4071563))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29461970960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 31475236880)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 34293809168) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2465939))))) (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (leaf 2695315))) (.fork (.fork (leaf 2728083) (leaf 2793619)) (.fork (leaf 2810003) (.fork (leaf 3088531) (leaf 3121299)))))) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))))) (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 20737884184)))) (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 28522512408))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 31072649240) (leaf 32280608792))) (.fork (.fork (leaf 33354350616) (leaf 34293874712)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3285155)))))) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 18322096168) (leaf 18858967080))))) (.fork (.fork (.fork (leaf 19127402536) (leaf 19932708904)) (.fork (leaf 20738015272) (leaf 21543321640))) (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 25301418024) (.fork (leaf 26912030760) (leaf 28925296680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 31072780328) (leaf 32280739880))) (.fork (.fork (leaf 33354481704) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20738064430) (leaf 20872282158)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390)))))) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 31609700398)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20201259062) (.fork (leaf 21543436342) (leaf 22080307254))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 28925411382) (.fork (leaf 30133370934) (leaf 34294120502)))) (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20201340992)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 31609847872))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 3088451))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3940419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 22080454728) (.fork (leaf 25301680200) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 34294267976) (leaf 18859278414))) (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886)))))) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 28522954830)) (.fork (leaf 28925608014) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 26912407638)) (.fork (leaf 28925673558) (.fork (leaf 30133633110) (leaf 33354858582))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,249914984625692740376979467474434691074,2436488464164506157716462047238,170161711646017024453073155569078505513,20690494333762205640413192758431803,20771574467875787060727238515757122,186104251986542214890497141950568992844,186104251986539797038821883895200616525,43974660955555465882030788471492686,204715715923834479875035254791665913938,180786690887054981592196098807461843027,22717804197570936019325552790081621,2795589178279578608743152335584827031729545696354209435737,252573765135816230549585931142220648538,42512821916204311943080085215842395,180786690887057399296261342489443831903,225985959915699185630443369616426799285,32886730854116157514563312765433374896712696565946,4496476306026850073976747790523,22717804196366732980586534314741961,22068687851214777970012097658523865,281815159094122286975633414628268478743,15482428917483057044458621198964290446769806971959577471628545532947609695654365991293,36348613619248819020206102291976577,204715716399240931661029344854877540739,180781498580256658232740009300354929029,43567269502090665129625028923593095,1481004571746774251303190768474697601945993,1393964741804102131214894571872480419910029,170161387127468201730075197489563570574,186104251986542214742670987781759832464,196739373710084838569004015051107209617,3169205089899514502266808701330,281811994949073091083036218040371122579,34400878286054996355003299541553558,139864740247,140940972440,145237709209,110339658139,281815159004971260743622292214492959134,319035490701483669729178003869753414047,24989711405599679413259709092336033,2951377208353343733151826252196,129667010982,139865002407,149533528488,212692057483959033993285391561339703721,129667797419,281811264772426257750606996552715342253,2341300877964058310528334680027441021751726,285803329829589708031888176537700602288,42918648374063510722972253082227122,101030090274871637800221066389944144307,3288099320137791868688260272564,3288099321908733349556975440309,1484759985806680735895459857299617038740705919328588215,3723878398533872701730916635066,303083537579696611855188474320744878523,1393966071032206892330924618769496099525053,2341300881777161219535163002824500014649790,25963385999498202670148237195743682,212692057929625910616795628322530791885,212692057483891333409445156183183167950,35569628338633139753425,736386376695977485993282677343498257784356015518519779,126832482754592902428527028078074102937771387735267541805489847408988123452709164111991281,15416443847324123444850778550505970,8511583835960320464425911410871674959066878401718860801447239267461714694883488075596124739703295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2647662446382373426360828638829661971094121959976258751104521368090157958010962821292627041323742761219802281666722419918946155836438295001209449756885641754192757495420901839990353696507557199414911268109265013858959676634305959805277759728056837081381604579602440588503302427341416501302205857942746571141239631449079071459203648635159521848972656302158658041388986426125891167690867542740245961905720891681438188549666458231227369540754290371187425225555394234298135806093967786080155458204738567606683585619545693734721682295123604275448739137526048275094844221605009477338561222454096675724508845853673188583244820162421456433713655095597467095765420761861703611914197038263255207007413091772296097381955629005072786400305050531365625047840022012458605775377204556427324336450721595884895362454511834891612151389971949453348698497792483843115738475806187534417277715973635931372792896053150180278606644439695015821754705750732401391432860413106454643496255000880996257968757589346256223340508901743013593841787845203649943307745162826714277972623526275098718541684856960660411725247745712211738101576217535931965155895112859620113295119448816034934410068000239179123951513488155085351737286399507986604770628173213573796349839817155613229208575804446136910238371301857495360308249116072105490865702764305301506217709979886266040258747425840891629177225944340188872266340273121767012184850004801656834103873132796725567211544153300564283140131949813774795344210731732940088243505775412178312965816264701484711555465900573949385406691614800889155361697031508254722586803808823832281924883529876111159629281572477052317827601233486617392527756032960774764136496331040465961402886142085109051157483384228442886506832711118203659619334818131444872032862634819588801403561459361050674770015940126481801454900193414454353399512792441387115273207920100391419700518712672887533957417293883012536286936074569912579631149258600159254504170640284008669750272287894354850539911618021703122492117963705194387749925988028342253951032082916803342959594525147679237303665554718406088371754583707339409408205306819691407907496009203285800935189578463777666188414810830761519739131401380632108896711434530897036646732288484506097419335807776936776134372123855107428909688597494650431261935229705389803009775930972906172268161025465378614962370453392576246516539373578075780834649100484806833231954070534603167427226407442658446799758606590478711484008481578692471931278835137287011269646009712565792144057299186376555122045742553373703067591595463994747100161348759272584570747741116751516614622505985240409659118897602650491080058681092779910535715322890502744915036362751985494102650672640054851210815904634227543356049791598984650692401003238643928154437810736285587262554683149217320845331383983746779134323138468291856808590367129636144563831388570187028225857472747403119977790477345640381616048438820050187685308001645437214218363349268143811061951662520539070890261940031407010773803889325778957463204034019298420817394788163774235146622693592487213564331354521489411216952695126449923494354732319766)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [212692057483959033993285395959386706432,220668398984603230484223859161219600962,25962752021863400093065536457970248,25962752094399687139706235322405449,1644360053834124851057981014944967000494738,196739374185455023761037313553412002472,24016036828635119678110564402598570,25962722379003041012121121044599496,3169205088866370713557492830923,34401264525765547754731697400451794,26936109646286007343011323707790075,43162096766047774152942870219264764,186104251986539797038821883895201075965,43242750948432238402841872903017355,180786690857339584946068513693184037772,3149471794041146863022618121116,4199373111202938668743448073117,118666863378869925501658841411970704394375640688424009868697551127427354259037685201816071259054773150,13684705957084943253063225698758685391474959764855410095083701804152960042884731015856662689977247,12883710818614601972143380106501586722147729806780693586526352836042590522435686010463355540706208,22068687928586473165191941049422753,297767842154862020708585894520412967844,314021115527430002141478349897740911193713406754548016222849279356830586052501989361306018039728212211791928678781862,2911758290802637286683556647848,2341300877963929563555027474510490168103849,4679279260746091636143302170898608178442686158133002966341609707038819499836885027547850310882523164845380523,285803329829589708179498160130666992556,4679277017173360267886119456328609909794502065907561864944982346640649133505257006411327234718509303404270510,149533594543,34887794776707811614253449079100337,25962752089563983807211123655054259,93546855044296985752375589306506166842485406995383,4536095224758220198756466627512,22068687848796335998934887491474362,281815158995077412869076037362729096123,827662427258572401453511522205702636180413,42594189297145527381072347183256511,34401314102605517420796239815283650,24015016763624158979734246875468741,127618220568187833417452039377167061960,329669314529129430118844100839923422154,329669314529127012267078770800868201419,44542568424457712653901311507502029,19310735824332138836455026089268175,158193791331176021513731889299867833297,329669314667782341886975683652945974227,329669314529127007691781828566540882900,212692057454248473050364196373801210838,3451269787805103840993756657491359459421105951160358864206541374624733,421300393734365835242222233294356402042930055828636418823552766961,105507820531,41945152189828673927506035142104052,308311653630080067805385717,38133366589275718217158620500136951,220668399459952862018772237907192353785,180787340557987602249113200405001278458,220668399459952862018772224714126824444,2733473160643470340087429075965,204715715923870748239973569215937516543]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 28648637311185113522128064038144878123800755521024014871428266985021898294856892423339679522253532225702411496106750693028137645182398405166984502991608514057492105235295715630446036294555884466833873306651337818983396144648865928759745084620269418161539591990607109455850877303375876321580836080440383405732350883992714831270599755929280299602720633823825480031892977437373218823630246651591292732965684834341745954149410125717518742561439414449870406411564109235342200844803430253857982251025048158571308145125729375750263647158663467582297486011315689339772629576360049102128865388684389262854937620512242983894238407142067629528657609849398358302077317942925653687510009972183313462423738219140078698197876770861663006835928009592188842373739252879008951599557864184048442964431356796527863372735812680728273291844422762537855034555593572269091686577193343946862170384116874822434786422247751156119315659665594005684939926478751648838000581009566923060995034535925634138370933275868018980059593890369084698309357135960572505789811143223964069912956122664058034066164990142822605690736424135637857375843974161452030596353424416655747623340328899199543584506506724369579497128402528096208335895679791832966252249054407483570783503934603142055212419319366627840208485935298170350459675914524350638577694334541007562033936284373761915046773838314931322536317437579287822936659699816166386740376995833941869413065845839744106817056862442375452971182089237763101893467614981637417819269898551799832285441481719664158686844610979339720867255201565565602940819543569459001384994396623978118461782511495869563655436863022499261698873357041722050564093264961904422849435444229605843807400589326795089232134055632795918814585754862478306807968202736336272651450625159588826938358312647198360874131371647902069249750167534859021358265811713698220803755142913660906859763634900825962192080460014148159283864724889573922340179769410774980074206212943539956862342085262187288875089461977254652503776236995543564976942142021565170144585478899239160711286226594011085395348131879478491653286583267821699772324723154292230906950209984778647846816082332409365907309726358959012942359746923107188779116511176746997006290035409256085446815558475763371806646820131038074745126976616098898055754598989880102797390158394849537587367293972530334030759395194972695071671992786865493919208884583321089161926881064959594801251760395220667810102353654227183390794513749068101149076430482793426416137793040585731146446354561455868289651799430691874874295156677678267106503097988869902057923859432672268715891451288124996167801879693131107834027008128271247465716288458281374459197888906171946770572502713224973047577722466815007800428239705143396386269573115373584189242442944752587904766679926240863596520263251391706504955828420159234658434606929214237168091813074095095127291449174897552220281493839290035873670935269887397889490528574325596402977029499320571019725812205160102866212744387966511099999119639201024057562965248802996752823782802833989848214069118851103765824747817547222815529619752637450042)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111667484549423647675255799283955831812,40242826342711010456606833787802630,200727545010068633427437175704557556745,18323802800725669838243201014402164764026492887157793609985224430964806386533254911303087105872907,30830530399284353119650679734309901,571200807760419945624123964721234716957593494280543496755442028765304885499298510157436980644202877654032,2911758290802529200292499756049,3704068939758483449699226031126,24502874109260193320881697697502239,24502874146735860711267074377716778,308309292158608258978550827,38332637331403948587361279035514776897048676720619860832078980337868238014374497649276434637941164981842411099186,1644360053834124834132871930343378427253859,200734117808355358642840545602935657613,30506011845625926320801133582652652,24015571422417713554258430401975535,26936099741556029352577140663915763,3437789811859395908870976563064206466520338979687898126129107911316733,25962752089563983933327306921514240,30506011845625926320801136804271365,18190303610980612958115224610210084383215039616701474531690742695652954776953269676061348342109447,127618220568187832089070286688479876361,28162374138752171285471047312219379904063437737942699507464278521655596305,4199373112531194322840518399252,42837340469862738669863241236419866,43486615319706200879726026239841565,18290428003289405618227491252686782138587041391186942630282010271019621326599237201843674689934626,18423927193034462498377180109322379145749710423834233428403700371508510059460527236220109820368163,45110475893359959425771834543510822,45434994447018386152554990564087079,138791064872,138791195945,138790278443,138790802732,138791589165,138791851310,138792113455,138792637744,138793424177,41944676733798531495709248820712754,139867362611,139865789749,42269195287456958222492404841289014,42269433000960491897992718200411447,5159862238438462143571863868728,145238496569,145237447994,145239020859,145240331580,145236661565,145238627646,145238758719,18056804421235556077943823301130970749701154821863212013741844229987028920810674842550216845006144,18056804421235556077965535753574487376052370584054183733569052595164066044091979641684913211675969,18190303610980612958093512157766567756863823854510502811863534330475917653671964876926651975439683,44218049870799285927118155486926148,140937827654,140938351943,140939400520,140940449097,42593713841115384949275560861865290,142011307340,142012093773,142013142350,42918232394773811676058716882441551,143085311312,143086884177,143085049170,143086753108,143087015253,43242988661935772078342186262140246,144159053143,144159905112,144158791001,147384997210,147386045787,147385914716,148457952607,148461098336,148458739041,148459787618,148458935651,148459984228,148457887078,18457301990470726718392889871037761771189161919805084408106914531453695119394544945679522236306791,149531694440,149534315881,149531628907,149533726060,18590801180215783598564291180116875404703046714643346926055812997119620975537139779190653733410157,150606157166,150607009135,150605436272,150606222705,150606419314,150605370740,18724300369960840478692267584308955785514499985099666004350294732431472585117125014432392497173877,18724300369960840478713980036752472411865715747290637724177503097608509708398429813567088863843702,42269848960903835281478738002482551,42594367514562262008261894023058808,42918886068220688735045050043635065,43243404621879115461828206064211322,127616597381139409817474135336864093563,41945350216704183943947613135672700,42837994143311386508185462827783549,111667808780722022333015724340992677246,43162037289307330768059620097660287,42513000181990477314493308056507776,42269611266746657269405941041075585,120968510211652629891471774231115994498,127614650230198544068040666104337929603,136919246339342239578329906315002254724,43163225779453746131677400647472517,44542112777886345611356556604085638,44866631331544772338139712624661895,45191149885203199064922868645238152,45515668438861625791706024665814409,130279922101853633253984182421229278602,44218069680258061298283212308616587,44542588233916488025066368329192844,34401264526974030852492955592594829,25963197756440607443559670334100878,14485701096053457702839214039547205126266533163334950980539158959784731057678255578632238219236751,2931508511770125558515583161744,2931520601028285667213412930961,37159692081219339868212979138925970,26936753373896771997313700248065427,26936753373896771997326893313594772,32291636424574613711617968346076565,3169281252668872081673844430230,3723878398533908730527935632791,3723878398533872701730916668824,3723878398533908756916214699417,3723869935610413541557664486810,3763492480381300689683561190811,2614616411532981747643557483932,3466384448821147227396076672413,216680227991626147812073671582868936094,4516285764802221305012859180447,4516285765982939033117443495328,4516285765982939033116906624417,3941811461496542637806823085474,3941850147122770305940413683107,3307908780684068547398021354916,2753282622960706511864854680997,216680227991626147811965585191812044198,3723878398533908756920509666727,2931567749578026538715247285672,2931509719957967308410813945257,3248480404358026903089242707370,3248480404358026903088705836459,3882383085170482968103345067436,5051104882929962842485103203757,4516285765982939033117445461422,4575694797429831507103957063087,4575714142308998702820923479472,4516266421989107470946063881649,215350837716757361801984392577199216050,3565402728330794740662689600947,3288099321908733349558586054068,3288099321908679299764377228725,4753999269073820613670764811702,4575714142308998702820921644471,4575714142308998702819847902648,4199373110022220940639400629689,4199373111202938668743985862074,280485769175771770241790212776003835323,4833217761362263787724288038332,4437086614293820249297305212349,3169281252668908119269104424382,3307908780684086572791647114687,2931567749577900431328611145152,2931567749578026538715785074113,2931567749578026538715784156610,2931567748397308810611199841731,3248461060364195340917863093700,3248480404357900795702069695941,4476666848432160529054062220742,34400878289681773813847194585011656,36348613544294680262278551577204169,34400789156790314666822143133881802,25962722379003041012127721604519371,4199373111055364716153771660748,24015403004544226530929624579446221,34401264525766285732600836907079118,26936277996459205673996728802874831,26936278003712760627722096963098064,329669314667782341886975677055876208081,36997502145959059064354061806736850,38944762048520955777487549300512211,116321486682986974174254270942079620564,4679277017173360218997255295800109254703403947638163561111016507350853869420759552537936579962555018841789909,4549711394572603867728902718383357571207632343,26611551472501989515868194491078105,2931643918988356115240302417370,354244615838900883189965544579389298140,2896563935180329289225474785376220488996317,265862476172014914599450145013847561694,30506011845625926320801142173079007,4679299418448637729042810780778073206359351916729824720752097503153322096042581373887225289121426672732706275,4679299418448637729042810780778073206359351916729824720752097503153322096042581373887225289121426672732706277,34238985495089327314007140776121832,10544766670267242386942714080437423178983288814222006818281,10544766670267242479508822560052658957732427532658234889706,1229689590116718078483990090254870222819534473653530142461899136200673564945089895223403011732969802012139,281815159054502161532197105648929248748,10544383546381223011677062181023959285897740296473769547245,1644360053833649465157786344317817163552238,147921341818761675390567694337197685742632079734190648450517642092850441889955740550656594922646377968,2341300881777022569041541946560336660698609,37484418632984506334753979539854834,37484418632984506334753980345161203,18290428008263487914793424797240765878938195072274544056533845767853191729064076527996779242821109,4516285767311230720409044391415,37484250257423127868046414793086456,372203474579307724337596985681841821178,3288214172222996153545508918779,85141034900695246925748952104635375611753452541439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 123624505327918011780309542352420633283972667931372533619336541682707820904929290386876129204596102543611850001136017003782808467528705784907821915551857826706439430246881591191305198502914278666869990746012478539705092102408540240937537099378458028993404196372720562597578974991233764033795824076449090919904746542871334336561846083771056807260802412721824199005699246029384997584649052310183908367536728527254567877258157783465333626935777921964490890277233796486228025184270297047472789215365531415753473802945105025568930583613541346789946305932571484051364801660688661696722146124972946718815342492663621149283712543840877005129875549498095923725267141197659536681478260343451254251367393509279070518867864897604647025584342153628118015030147399043218389044279315110058496283855874846272433401374275649244849422067018237151115917778498068742643113212502441767403838504973467002058105682837638903554524301119498614041233597829498668933335392461616300477048717830134706753401491340406410217502221503153338994912547542343922656407530726539280223635338727467989085673289356142479653482159405941134041641428227170432895497825247637704937091197457760776467215821642808019370619775071847168556120356793961771059924361673508374040135539722288947606703969895369046167875602351314945777494626892512304370703467098889074642901481239795929028125691932555647803112900187880485717343793393892304616382137965636132276632537416016791069825199155039119624751072379715977622655675384980789044150919113581879010354753919161118504153089272874282571552899704446488207783115534970426291246504214975891891778821448431822140005275341716358638310069931325312116008286006383674818928520164534160372031131445531092695196303719297495249263252495096326632063697130736460489225413352101097006737364820439077473588726093432577545737467582285863852227511816797959573270980936817216581030538731159702298888958566808409729760992811255951679534036816705072590937150703394837497021172707527961699447272138662089153683842532127994238955356018341730603525568653672004010916396614521321405538454554106645174758152854079643744581086505877881118669723363416163890417282775080403305252449997334836352798584097975476745776492587402336702191669868883007685222877242507825495859837462931945924588559074370138336591210950461152319700837246842701244218975790203832878344012258946122682314840886711794224040371593486867035825832267641092178163311071956934101791008863920788338256603029067682305375907558401440883784119025255915527966764595936332349670357499027743380211683168823013154652454203525532123676006398338003710473472992342965486389117553626905781749356083184687285616421519392897433236676633047610775482973044892904154145689180204424142049239402958211696991361436890834169010983101797991793657288891547153434585455405634814371402999571347087183580660451019254538772434326556933641619714117303859425366364410211171794507921076072274377701718443507034560793573120565941691870584475048283064572721702269461786080855878768377894338869844080755547839398086316416770642008580978941796110743467854195076655054957809104306064638881295006016256720922653452192284806494215341194317370678550334754642375953725894730730174699569341378966701344515145094387130323437711537501667065527726615059650085231497475667629006790599469004360041513440746853828727197380530236806289737099292071257654486631279171494340296403910666734760082722727350587180820902634806677951906566708764614321227757247837142579720265261006633517380675756650332002116657538432629691111924738796096215561550300256350181655384660417107490876609273445072590876388169781796914354593569107686790637135908843318699289831951923914306348214485495297081126180690204807029963107656216741360301845326063027533339291896459628628590677281934913315188786533317997154581171393078824489486310331409561356360870660135260369638440799995103899371072296322578)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [329669314667782341886561352488838501904,38944762012252295673273344550508126,690838573056339892202454562332119862452666922921301737502697955066995091357545948668204803012102444547788658045982303,30506011840787713996916018015606409,36348613544294680244246560344676041,2874788520043643710325391624171279861749516,12506357975999080842146747774453707841218905046990378309469,2232718262727476552098807007563642757352812743720395550838244537010630763420754944545490311039,101028142846608019420924992286923790251,126832664879801548590627426777627867642663039186739547913787934873747337944973155091191734,25962752094399687247816819930994615,126832664879801548590263460915603104720610865863188052670291813493099577682158802958391253,297767842768886324380384625457659942870,25962752094407951443202838046873559,2700651025758472939899007879572004011415512,2700651025758472939898860197533023278110681,126832664879801548590263447750361369037030236881337095206206572702659553298917487794034656,150108592543544687314940196564315212746525204303409441218493541450990405453238348616928241965309466593,36348613619248818930129712503494630,110356576607101797108096338201424233487612941473767,153389468630719205201498949904991644794554958449749259873132197360605334952037412501763511730844047337,101033011130056508903720690379796518891,712440403252966455397998297409037011897371061100746737,1043089251941030415004459120795498935328552385723984995627729191932811710418885303027958028287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2273178417623123420672067601877996429027215817739142564053493892841407246871061485846841811389157006689472186594757162817725158451493998370263908236521999870222564588422061816055936521536660564205454538681911273800072901807479310565038587411816912120976498818406687887371923665186159949705855413308396519709124834164655471455562837516374623025138759657360865601282385371179681648364953468656979251160169141145812987926073133678772054615869909522318015543705127121791815292842918500010993131849281102753888485365673892677170044801571421487110109426474318088110993412734867477034061441385781314437433462080218121779448464646734661552380804958416369355928640852821144333542663923823794799190886035558451273735349477900634492340194131222205619485400312681165537082428279616816141708864582443064165627445670508662165946155070104499794151925486280815573209501950992869243698588011913210119514472486221147654812315755022880844054276888209043345184676620470951128066301981859829380962172135045048207741191526167519927321275605690867069803492051945185457302772993410802660955886530515746164926548002416489806303393614593480488281220268091187154736275669359885924752671108680155509298703585992329967370379246562341383796121039307967491941618295931580070029685094465536524322783929326426793213124744979987477865500224800576084590822694825129408165297997256963921331128594623287686110947498884355335349815375743143491263692772078778535785163558146107969730464392468477744558793086870075965574012887559559262032044367880925552285521318873641250923534996064260092193782388098925797250235248419762644107726631536436682776911898329618090661424572190630215034116926811399354479130891112921573365444965825475147563354267743357721420004527079683902961896571798972003467490569847261457359774402649094175521994395702357865797599640836507071317296677510323655171701638168343985189973776948811561059497074808025393295570457905563893900544037109238228950652364508592193754257122583902120539881679307470500664776066383955862541875886096611073370464210387941518966144647849672723632869262287129475204002781951018567911724331894408254234417443143080188956416098844953301201095635527856160854424064044087667709180107980405021362481881576976234929801644630868588535780481236909914454948894529565980267865507313330934851143837313100306343910411079572924282910709644702586501343480191189547864666592229580158174346478963890605397833673891588390557071356054209932953684384627207367468257287044806840497848973200447876469584641665654971292108958417484518105897615432122699715980254071284268462678897522484413316130616105626038093109229309806709440341157122361020532213297080770484836155560217793891365096132815742915910885231075431914997906687430126681890374938057804614881029039827507597843045828240053107911098616199867638435226909972005063636517348910546743006644774974118821561673464033803701083552124251539888)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1677031144686099795064038543006562897467407,25962752094399687139712835882326287,2341280274929994897358997897899396608465168,41378651200962255605644567039121681,571200807760419945126800795018548309159412925683454267541596147954354091441755733813219688259852515252500,153389468630719205201447056051431974875622290886454815327368320601411397798473793041087688800194369815,676059213352905474075043757319646127532918958855456246774656500242480901267411021317076796219497070338803878240295192,204715715834672574343773432228915321114,8141586134879372922817173994998779313848241154857617168673,204715715923870747649659740058528389410,43486476661956663344217073532377381,34238985495089327422093531833014566,151202217905936193277074553824314353510269121455561602890942549995001444799274417117864175623171316008,24014927625896553688260121381280045,265862476172013705378482625205320030510,751327671079381300143742187551609514912241527158020399,36348613619248819002193903611189553,34401264547527393225536329593559346,4753999269073712500858944395572,36348613619248819020208301852236085,36348613544294680244259755021211962,37484250253796350409202527539337531,36997412993724048735567014504175933,38332655704031982683281856316673807468042544309242540548655153836450162055414408366097611836748335984873490716991,2901980534962489597410538748409165874567488,36997412993724048717539406822775105,10544766676478624438165159962418319496776630366195948198210,36348613544294532688325962169227588,2439425823195878592472441344927449115695432,2931567749430542671314674817353,2931530272730134617810258925900,107672989922924603427946649144337168615704443799778809363175761,2931567750906282192812317612397,180786690857339584945564070951157766510,34319877384939780754012693474679152,348928272010818129802198241841128774002,329669314667782341886561350289278376368,126832664879801548590263447750361368995123869594115574568648586723284196127604815087901129,26611393006504373730557868005104075,26449272401930183902095358774319564,3248480404358008888690196355534,26530045435023261973509337843341775,18057399242704020990107806252904500557060141080606048439183755199818485765737576352308463988218320,41378651200962255605637963526412753,26449272401930184010181749831211474,180786690877151461277913056608269048276,269408099157023010857464874322448136472502234062625240,285803329829580036330057194135986018778,36997502145959058812132676432304603,121319087369427989526499044688662689905019254315485,186104251956814728543199351196382140896,37484418636611283793597867063974369,676054403537695953264593039655923204380899857145612781148640974332513754910498786877204804072600475187394975887366627,204715715923878005484186006542571313636,200727545634048443732645679314963470822,36348613619255902660002401454823911,41378651200962255659665772335012328,993845963730354090201080174089524756296421469681981929,38332820838173992554996756709097128168079394556926047254555935335966042321760290706566148129906949696687477725675,627198254804693758210121001619914734751118767437333958755909472482645174320661118931065150256042687437294,24015403000916416018380011912567279,34401264537855839094671104567024113,3169205089899388377286107470323,180786690857339584946068513695331817972,24015571384941013092152927922166262,329669314667782341886561420658827860471,30506011845625926320801133582129657,2700651025758472939898859693068292361460219,24014917728420868575359661779753468,8511596058176178471333381439250107062747584427745237294009296670205084762158271149661830651156989,9345982295344676944764271402655761461721640340050070863305173404093923245902701153990640444479999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4191809974887541489109484573903199639717644964915257597675549982584893920261920881933853876101802916227297541919303761047459852845537783284034875745568221752024923628709093132868273582553273079271658362726107056838431123421129909799216335076264047713977408437824622381449206944767008072527219756692479462144581360128693753468388975017093181392524894548280270165427256168907093047277502607626333509464714632014173097412947249062356024092269218713845035063385035280612521527740303741279116121983978744932121422874948281148681857957361008807165237537068092644857464964048267941667468573739744490706818424840407362726847578896043143747130878191605439443256072513361552312296966756493551693191678222043274324004347622841826997453950554903974807584826918100222967809212378054335409190274744780755756645888952843981679893913679490538284833161902811179721788476221231824767254151458223384685624415145689217569050608648179689580342859505394045310788164080624365784788251620477235590210164576643704563196519370259246915081741649037247017893138434613109314778667005894337977264939757125950512826891799311741460303134812624499559561289313902090443661933765940784961401124793500325748517705669512596471711403917225264066868837271823597552162014499959658790989919696980105805800654861164060525497276328684656689618767219498327724493443673220271128254496301348947910791894225860119375247848538756417714086263551980632989649071363076293714575224135396756526443679546864829743384312884911449851948420182187627763296961299217782868686434119952756868904345479979511998204109417369335225863967247140008098183128691340619526211357312030886432721609074081546292213869853381139779380701176492242516606118847932173762961243736522108593864812615081035759602459509976679878067015752314133655072851674545918941700302093713856176869289196408670971798918312820177757838762929104531496708958604034996912322263902154879706078181289872743980027481511038089311793683004990608927444258652672094774771431514890008301421535357882708301513923096546431974815318966136114861150109755858788006018455173368284498682456796228076904328956386512823006631108681533683707928488873364407543892153997418813090444906410531349904796828442491161505862642857800500569917876551321215354154293868598289950509959301202477650555781659973667429989665106783177060008507752835601429985862097927145785385674336028686679094475741797122540209619445211423223690973244492097641266158002031083115482458729529591736695926291714553429782791526645449321621563040985946223364523962144018074575945166977878094780497658220603398238550451547094148475706309901884355153690895876779324397425795783466238150102131332635490380616399942825244196477888536318022304533786316140724758294447285757052945322950989934784753545700844959138260383452538999777890082009151398400573735085880814063548808478289065987963040523330945468473389993758830467665396737888102732556744416113994399845716140735539994728347267938620061598969069322831373631693284140622636860010618506979242139332708066637851878792844380439047701935591080734061638117048534021194359791803129354411940134174770013068091097)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2901971893925831704530549098773975979366912,122151213577,627198254804693758210121001619914734751118767437333958755909472488089692191396134346479180003747997784586,24016086405474498940258565040118284,1039013190695334286051438163970960334808054739714994786866369222476767889259795390261008374285,37484250253795317373506791047141903,2700651024622568841397317967286723029670416,1287202962679106736687261877917840783126101621098420754,353584464743682867896637870471059151383,30506011845625926320798934558874136,24014927625896258540359344638302748,4437085412451604391172205091357,329669314667782341886993695853505944095,212686865117708156381637121325188815393,627198254804693758210121001619914734751118767437333958755909472488089692110266495931872462279161973676582,35536663516926800193909147859360295,3288119872614595078127415237164,24989711416483701102559725712349742,26936099727048771907200412662766128,354245183993957794326849152608494524980,180789044280397931634582743388680100406,24014897915335315691232747059419705,348267877318712142683245419468543040063,30506011840789337598627078824827462,4679299418448637729042810780778073206359351916729824720752097503153322096042581373887225289121426672732707399,354245183993957793293813470082250152521,18724300369960840478713980588919159848435259002935400934384985397204860395228108524677037874584139,180786690570106061398862620982075693644,41468604950067456088661,2693930422095688636439908981341,76562286963463593531508911330555997894423677665690180512195980526337419428515007464584855150479383138,76562286963463593531508911330555997894423677665690180512195980527667296501023740480377304889371499107,2931567749135250637747737107044,76562286963463593531508911330555997894423677665690180512195980528331910498913779384364149272895134310,4152116482333012315984299498422194794631201527742987324631148590078575,3723874771756449886640411515505,204715715834672573900997489475398572659,22068687851210498055109441380162166,30506011845625926320768148233296503,36997412994932974555168432090946168,2986071227425027344413183941181846997685154587893900749632984003425696849092024080141240311799126723925349371159081228922,571200807760419942638909632748523173381326572980550319090090531446695521290712654278161960099635221600892,36348603698803543262561294213356161,2931588303825807262225699216002,571200807760419948608063390600599274255786614701924262830934632244977278982026312565666086421210329094787,2700651024622628290324645054591385770302092,24015403025095670316473141196266127,24014927624687332720740317417151121,24015571418791378817263514471897746,38944762012252295673268945161788055,3169277634155644630609611987613,40242836246230291289558373325347486,329669314529127012267511116365095770784,2896650335486922270927977336381814061734561,2700651025758472944737219338763801766402723,2700651024622628283070057119235482987174564,5051103672675887553964964518567,329669233399483760924209034749625670313,34401353716686922271041619294886570,354244615838900884223001227105633671851,25151990551133297450350774944733869,41378651200962255371417799433362094,25962128094038233131441306458692273,40323955981122517652950483049323190,42269383506330724808859309045881527,30505942510100884917547477791120056,43833175063368401722052,42269383506330724898931301593291461,200727545010051708318298544116743772871,343610791803286033674377261040223230668,359054658098656165780101840,359086538053597608091556564,133426354901,303082807254484881893733984622384093910,23853123972658047144816119916894937,203386325559850936588295129537867520730,36835133924360283479665662222244571,4199373111055454801342875605725,4437086614293694133112160033503,3169277634155644652601455581920,24016086405474351366305971874011873,627198254804693758210121001619914734751118767437333958755909472488089692191396134346479180008148728650466,627198254804693758210121001619914734751118767437333958755909472488089692191396134346479143974950978820835,76562286963463593531508911330555997894423677665690180512195980528331261224112301662919116697158916838,3723874771756197649870732565223,5199430377267353556949168986857,5437327665273008792122359421675,5229169955971864506967905409772,5556111869978225804651614345965,5516497788721093635854842370798,5120204632899912386988392815343,5437269626206829298261298420464,5476883707463961467058070395633,5397713584015876623325587446514,5159816296010221388152397011699,36348613619248818894087720539560694,34401264537855839076652308011031287,2931508511032147689380639906552,40242826342711010330503845198174970,4575714142308980675212971580155,15577564092362419610404890259659516,13630690450064289276280745505463037,15903310803448929840574241018223358,627198254804693758210121001619914734751118767437333958755909472471756139958424661382818835246718075902719,204715715923878000761675388690687990528,22124647882680307497095562130999490022926097153,4679279260746091636142804726156470638188504049583577336433056737784283286044770211900561624045179149742086914,44495928696170856720405577736822470988112011371462058270469048576932157925491224307081670320934543672396090546947,82523071465359944753873782608644733719585747081228310618723943695348440450684192676508229218219374430519908473605,1287202963437332084736957993318950218541094544068844294,25802961169809180416603063338386140717901216989133260728890562987070689406400736631561,43829788191502278695690,55635704398676391729931,42269591506855611425834572349283086,8511555310494004862398985548280308885965032660776458906769939581117234439907884233981000497077007,993845969037969559076463646693601009167681156938832657,1604372926958157698836743419768482128931013011853155090,656327998529531474799479714156278438078676623718180360251182230704656231318955445677228292176451495631653823618063123,656327998529531474799479714156278438078676623718180360251182230704656231318955445677228292176451495631669217317722900,1676260545301552901382665167231589933876855180138912533,707647313808942886758588106803519180170626963419207819733783550742,38944762012252738467190892680223511,26611363294734209913816903898602266,137186810651,665273915421716429789597520389578287479186740890323000849209287188140600389273640885666042922098711698216,43242939167307185580800907216591659,5457589154972947587599331741248735428029412244576085714208449034188800927507444668794233659562122603874859715715794049838,108524213413721982187621044777635611778373124201270,2901985851874472745537396598698544805813047,5449923915134700992836382887031425331029497781373526022956722480779106734034411575785379116995275621327280960,329669314529129429675545782333893778242,22123733193708003007256512915451443979694283588,388070205934956382462778183,26611551472500956498200064340237128,200727544980378624075911516424575163211,76562286963463593531508911330555997894423677665690180512195980528331261224112301662847037112083127118,26611551490636024402067829469485903,43242770778445114142980012639427408,329669314529127011234061102679575763794,354244615769562942805932459465755433811,627198254804693758210121001619914734751118767437333958755909472428197337887486140676639576743737278176086,30506011845625926572969730588187482,2703710616775713404783830342492,36835133924360283479665671080614749,37159692092101738279995128829877087,32291636424575941931260861657226081,5376638963953921841557337818368232964740518901499333511177684833932543849522956896666752636705618615348865734662426827618,42918341380648032265797240302508899,12533438077971378875272421178090791512704129894,2285681197504985409999265141205135792390504867070584943048300770008058935539394864885123881832,346270140607149570930146650425288465257,166631347792662100779071171368931768274433159371628,36997413005813306931700094663301997,12176773166748799625150492976980727700895406961,24989711416489013764852949767592819,4516285767311230720409042426742,180791964947377231140621025841147812727,3288119873500074831258585701241,4516285765540217175348414258043,9809162813379557668365207738423880430771185112591521815420,24015403004543193477223899436587902,627198254804693758210121001619914734751118767437333958755909472488089691947927986104441646163465462717312,2700650360008570969491268022784478535916418,343615416905822228274264701989685369732,30830530399284353119635293014465413,12176773166748799644962375064497673980281461640,1287202231928277182200142455520274339261030427176409995,4516285765835365080527230213005,719027789233983730842976135123220950154106232823954589686809025627605158666314576402576759962417601026959,43162116575506549524127728184466320,353584464634741726735062828236680895378,2700650360008570948939381839642366060174227,1595404420867097256681728889255074673556724579534216087,2069001871613459173593639282693170227157912,343611846874858987872655140025574595483,329669314667782341887047864394165263260,265863855068840694855697824928510778269,42090562382725539981371893721254637626008903211799673160731937985514952822076255863760388995532418234688760552350,26611551472501989533882590584609695,329669314667782341738987399898625219488,38944762048520955777487551448226722,344805887039287623527398553364517991432264935111062922532716035977338493117035274462860796696937394766761179446614947,1617090934604280949211939098245918508555176,2836665593832969147565469073300193905351594,26611551472500808888218682208197548,5138008103360051267257311245270341507081164942846639790128410398622430769730598584713980161813613314790497198,844453494795940766634193102934640202785426234616522716295076312841745744383699814914532819775783297981364,18056804426209638374531469298128471116403524265141785159820888091997636446556818967838017764563894,81320617685379650320174418994014961184709414804333701333035494778923465162126079570494067006087989419790630493112,2024940592534171190956904093088735387849488674918699297117597527337237663676225969019852790714,24989711411647997950219589423766461,30506011840787713978833449515785150,671146738650028853734581083462951344502133459523877293173778519368284041867330428556637917275747062398706374234184640,16226957736084503018025170120514497,627198254804693758210121001619914734751118767437333958755909472471756139958394941148550841718634155449282,403912654075426137465841532920193296139693336425482628019630739346473959497137667647156142313133956052920349954776004,40288013329350044785605,13069553010992042246355860416995210182237063697913593568202,24097285393923027603906046655765452,1256566527022872100366546268865153361221802241485509130657974886502025411741456520084136686988942299470804,2297891170954439507351533886426,10293795232944099565554155869653262759980516036283105140703110350468781364635652139357086011248608047238585308,76562286963463593531508911330555997894423677665690180512195980527666647246036557680231742249690569693,627198254804693758210121001619914734751118767437333958755909472471756138335722939858199665006743809792990,353589089083546430226425327349546458079,904041075565377921906117698301859367216473538402982880,627198254804693758210121001619914734751118767437333958755909472471756138579191088100237198847023123635171,571203542291093472783546237868950697654473233966894748727976016417911982828145737501905057356688832699366,665273915421716429789597809417489194794532680140267240175390416075983305443530991904099103730793055362024,42090562382725539981371893721254637626008903211799673160731937985149577456299673100089601992030817553611483093993,2297891166231496493352251137002,45600675622578395651054,34401264547526212615892416237640688,42269215117471162128203851665415153,32291636405231357677767749722545138,3723878398533656491556548156403,3248480404210434936088977513461,329669233399488597660252964229349907446,19180949500520770806059597997942242693285846010,48253596828608989885028746691685410231913103449715370063600714129556280084792650821708539572645967402382848531455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11321435398155919808000035525031553886141955104325325559967825636405546199153634701423205418183238003677595805476929490355542916317945682872744259866092408765065446821739805298379168099779947107369823469998197952051949049153941869725158324446894027082668200737013517520642399560288566260255227187296422982770556112837908458376239845441272117520653326423694340130113457249379714214564638162429386859933168788752060857754033273275299539825568905202885224604905179467860075206485276108739328800494741513709921126104716340246114667617638885317076333284845708651053232841298903270700840017420608702541231668032955605971712759356177003606888739862846847470660460481718500852492091256092212788082885660358156033264512183091683249602122251657926645995500401956717161387398262361193387312653057183817627984007042431238530179816739342923940155828240299673771386920652431271676022683566763605542254129982000071757181901110870877493606204386034840247435909800016281450014548328593568522893890915165939348648792016470348804012710746973719731989255038553242892663500264468185386631106977661890385649079260470000876152951738620604903304066686174834051265669862216043161139380140583775298450671778242251818274037999333412891613023780794258722062372399454272540573532183082382125076562969555977323824299727800784934779802958093858245432641356480779066418720406518779501111920087228722455123359943568364512085814808763921031386630671162123852978954464192339368386248502039824252460537503329148450073154416923017594314508836429567566296491250414147470793642096110513992620123178391122968265011483811157904082898348917261082865880817390828837714863962418913441804189063228219193860366574630839044685718650552424969862226151935870833949511431102526619608518552419347811513052540877408359408351400048118079250172131962860856371696149916588046940102822736321340299951054844377120234698762212277608459973671790404724186006299380480230660811294420800107912694479457187657175182632938923583953417099541935908329146046553801230355566673987777178178428271540067087064620461597604813015036810291894601252802609591420156994218999642076309229612803377310063055160781204875309491446762053612694753304640566171469755935453275072042057273780805031779164131946008109413728988571678739942817501382711464901105683755541405870716215801944557427339758199517601953315680200826182883190413535398884663909997179898221139414804535589090068496067087933074454451260331367631658823720017067426112975855373573022628936227196496185375770434853604807273671648033667600451728637199248049205173193431172431994825431657230390253488727936426929604539690482913667138789321212991659563152799979176838885685649873659438517992355983638290872119638934027490813029981325894735784751788407506110041211855918837532150660901056937956759221446335618077035316958268205108579775725900667970396248448610168223368856824646897483773663508391490458793285033667309872236651425017096378071298573774193977560562894109159806738683360330662092821944559722464237064079394703379528377011936038200006972415669178950620273269362039438392287618014156194143544904755073684230792655293554947297752671569504246391870785686066666725939746433925406638892074320302730827348821653397090246079911384381282023792368220296054141658204196586070483664758247683862179776662924684925815457533935121966032971023944110185729694943376405603376777793688891282860122395684684341356276496507445992252625832499428087593316026302707857815115499867376671977696439431661925816475995159331831061552631546481853383252428375233342318659235771509300545683011457667380285360014940844659792303955567062326855845829290233408787664447957157929816790255247960972730518672677933490886985642490892537831670915598124732136826477210644629956301000649679332644816375225787008963984592990517354207565120984566061646587292494828541672735809864773611794093613194587216727783762311482531684239432177603615262723033067637217283466420426823066501271086)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [719027789233983730842976135123220950154106232823954589686809025622165959654782984296181141920067692370946,350923493178663382704348382329758358532,47371563053654512606215,41378651200962255371417797554314248,18290428003289405618227491804961309361825187206010373900837571093310520591119078202878038141672458,41378651200961074779814674208365580,2776874275948733436688723441704537790094349,904041075565377921905630841241999991822377204750490643,348932491296809660466281005539713424405,25962722379003040868005932969008150,388068877769407265973050395,2700651025758472939902402098495965078395933,5449923915134700992836385376453905158772193994114688352226056134773814099069578915715006793194766061138975775,285804709538530755002259443099572313120,388071239078751689385286690,319035490701483669729178021451203648551,38944762048520955777485350545693739,719027789233983730842976424151131857469452172073898829012990154499114310351835037880614744757520599981105,27259962838978477219792659768503779897883022118422365369829422294374867620304643005496,76562286963463593531508911330555997894423677665690180512195980526337419230434929181909123401336855609,330042799611146500409760826,37484418636611283793597867869281339,25962722379003040958084526076075073,25111423198109535113332885581654124277511383157483258131881036,17363644247759757676430328708734030,133427600466,338973910638288843288642360448372382803,4496472679249391230081975819349,552514816676287322310941782,40242836246231619833434049112185943,3248457433439234608620227501144,3723874771756449818464516480090,24502874143112625009266541457874011,329669233399488596626911032522881637468,30830530399284352705286530546441309,2069001871613459173593639282677774916885598,34401264547526065005911029542263903,3179288749901899978995749657696,1486422505706640579242003248976725815696482,1481069051069654847481852208435033685630051,5138008103360051267257311245270341507081164942846639790128410398622430764413605452119188109680080617721666660,87771946927976529643917985244533807391858670999017894248878054886182270345009103269367542144594713701,141578684861917544822378289598755249255,10073617122236321381088108228594327846629119516751502736536811475399158074061071084285268959450758372021869672,110356576607101797107680383093341082296983585299564,4152116482333012315984299498422194794631201527742987324600361727138926,1039013190695334286051438163970960334808054739714994786866369222556000888658001864682700381296,29202631731204206290712121675327298804525428957474504891081234704113771905509851503729,1617136797513395282441248437478981676145779,5397709956205057776161970887796,181448059778641439907432735099429428341,1113222863523517075322586132379042389744360389924659554080535451015962595153935756574373840833392656096374,4549891071638355204385111628441567045143862391,14604483842678171126063670352780411,28337225423931683937405,132938378182530959275584872833445010559,41378651200962255659681159054859392,37484418636612759533123763828104324,350926333013140101358080030046031256709,12533438077971378964404104006638171305441074311,2036333434998754382303892516151305290620041,2444758020084025244966810281832833686609036,26611719850481367213785215750380685,285804709508811731431063030512051756174,367552231279353863301967535967615491215,5476883707463817343073092541584,30506011840787713996916020431527057,2700650360008570969486398046258649544170642,194748884720298308927348689736665649560902680288404,2874788522477691342063081152862347763981461,140913745681813451726148126357649235095,696978715322154366013312344543984573586584,388070943804739122054143129,3763488853012987520906568309923,36997403091412955420031421109247141,12163153798247295871689690939512721381382106009034355547305,1077386947648647763521950990186579320542303076790514203482026107967350510772229730364783326705990129261744,82523071465359944753873790069343323506622059064529697539041321752796833279483914456286720566122519535612858571953,1211771632179295644800259104741477845901709201403947404141743500454483055087296817971799393786831571098802,43833517636040532827315,30505942510100884899464909291297972,36541956938209240966662420811063165305217582472374,36541956938209240966662420811506031286971317460151,1069699889406013868998261841083,1676260545301552901382421718863791123481600361447824573,180781417430811202997492229112963800254,22068044119972070678404813124017343,2618982591947545738260058080837899010874561,40323728160258669763058077469711558,116206206309410489224943142391936821407160201530653795075075712225741266530098678184012944948791975111,27098339224645602340967028900699337,850787727663722854937536428098011226918276921986850677017778658509,285804709538522292373912157109630737617,3228691499240032483407235751124,169496529740660502482443517802074086613,30506011845625926320794541882088662,250567915559458273633900463311363874012,656327998529531474799479714156278438078676623718180360251182230704656231631220324300140702722853834881437941440290013,3169277634155644667994081369312,76562286963463593531508911330555997894423677665690180512195980528331261224112302991264833988536147173,8511596058176178471337001267254956558376301583240826315925508419368823035482392394625403897093382,3288099321908715335158465961224,1641610017960585054228525227341877816823491412442708638405574438093378551406142811990995904301742120974592615575166010363502225628427,312389269503788992339116048424494636313,8511596058176542736619103157885931647267141261544996006218420140644352217416812921990471596743993,10680974192795245746261159969011731533348330666522978844522074408333654624954976647682291807657274,1252389994361083297980709390106840874982716,8511596058176178471334287390163456960046404935240502111782260280909336015053931202879540928027981,627198254804693758210121001619914734751118767437333958755909472482645175699884788693332701802711060946255,571203542291081249072500591003394370901584584218928587585568253005108196912255509794653470218765773938100,22478475410928667276975912830788407370957252367989774310615337253564554399330810740988789761409835131251384702967226363387391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31244027906622358641833188503111568210270145525271762236716262597037084623593836470834451585590154764429287844404095113994204559348176388047073578773188755694662879418022302415483638601358036439268008404509666254676716760027275123802464333562768525637066740117176217972177978027881155085706594372139841433164383601348532917759190318750770357803910233791143602154710361684639380625011688660760554882028124194490933128283906486818968093026376606248257291054714112496575513618905342991590175277821158970305264383640444135336051893648948291943254071825331074027562914261629649530870185071227661807784544735806026800346409625192337799774979900042837990308309354547060310176921387452573697948703302524946111175327964242825026097387870410561505463964949530717640459343511671270580230847205281993999588826212747719677433827353440437441743724866575311367444373115917603185377632350787629080843557630268744721239207378782428030100713829079025302977529954515909946751073692698651262459400450463367735261847018385975399557913881131624974774437932497631759122099676509535853513752126481995329321155561047434726488423599372184200803772347516754711615848519538956200918930107438094446544515199640119464073879445438178308253728619312805418272793762497141915868323167575452920127182618331776261117187055181032326995589506129789557293717428952204582385722355177636233650171775513587922011730508128260851320139216325813936510772885571596842712174240732323441303883244037682084367113001342051926859682961857862858375836639275939568090977352685826998969789534049911636542210062379497006390737921985303051160625682799885350672699405957381253754170693532334100642066473137227059930954586957571616649565976229348139766480669431859852255269800372988998354183709934329153552075906521310611831605475703566749389774674598284486158768599228076600966146419740289663529791258631269754102744738533697981614707007823136088355779918725964864442827648304165405169810228081095562773418083168999005027726608090601958539411327923501719317939410885975800548245714095243163878895719676271369698478433484531583571697855835131385440033322140506334018874688756469149135162510429957521382716624583933056134465128872731889548941290533679637179327602066944942077809321790382359341756875470780222678770215409877787126194088673053716577276526125276373313773825009527382626728066605028863115390004433567796010816252956371924183520835555467103902609877351100588181698805545451948323496179779520834822288251045006237678166344185931026649205507245223072062997595993399273806449949534581393032128384645026215621437883129677634192508109929209611856891291168967719106437899192586931730565420468879174741060628259222423778549957228413578888212073429258337496857406838304191360572677349275080384279218376815353837573367642779407763379030249020493280981020753399559518889865125636625317173761818191514906520295996007831498204260830842522761440358378918127150927309427103527545370619556261652149935321159760086773062426477366265116917370133468241262279040830941036776303524222236981681485897029562444028318149037816625234484566499791957272639502603382871134450352064688577858743499903674476334710661155747789388625740092255113837549916373481714349283731735317006486536691251339658230893923343188270052278742590389539609146139338606240565743435354983172793854037740983808042551391994216818660298783362936717)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8511596058176178471334287390163456960046061638279685193085197404103103234056465473691423894248971,298432375498538237910356945134169792014,27098339224645602340964829340573202,121319087369427323371008308165183199401885728611860,2177964680067388825655868675977414116384279,3307908780684068553995091123736,3211666673355196745085684786210872366706302490,200391847895579230252505520915756569436461354057947831836617879018862515262907470221315281241370256979945092774703283207460199963,24015571418791378817272311907098142,36348306535165232581810368575217186,609280296867271324525661463375367180526166996223954517196407654450329383421002455989959035855072995155491,4575714142751846661379248823844,285804709439495551859429021114890133030,30506011840787713978870835596467751,26936753373896624423361110571654697,750416772737373894730892385347882549846221517681887587445579849259,2880221736798849268470486175516296789204524,180786690857339587454825707719830838829,37484250257424161011815332364721710,3288235932887478994295941635631,25963197756447100751516811624717873,285804709508811731578673014105018146356,3779685405046849411171988277166076050281889736365080974650105861806062533151825467,6471137617292096751133777456745589411463418167251852678410321908866625,2528847395972127951891030624100477099613122731706026699537573490585408815651654752333471765476301340265946166645861231493932352904772,40242836246230291163457577316523590,2700651025758472938690081951870983779819079,1252389994361261591570544992900283451416139,13070103765463135331502226614322835946057890073998031691341,2700650360008570947729570576312198826991183,24015403000916268444427422236155472,5268819102129108300886286179926,2700650360008323352466977630651960259944027,12775265998220678804257770508992953493184820728499219537502,1633829685077949862388393034365151644181675294851743450344939646475513737523585870195161407075,80356661767205336419247791762621884832238187176470805066391376,135891462832455109806518932088050768233189647864277980050175903757595700394359172972927272449019584339,204715715834672573900997509266607873876,9913353851761168685400451252077649268776760176985702955885149039323359009342151047089923609960413,36997502145960387247928571922227166,10348721929557946407712505632402277769360351203,81210194753627493870800503896123972801059398098902670210009512144980581796961684347579005539333545983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8995012122261108654627294670589431597405696621851233863305397382685992759467755001293782326570555289637916617188501597029440430915097412955658559151512225868215662703821902347778520490286794070939401316043635672846943289831328678943021819030462009538072474594767319582532711691465113349988054595038586300114093705454089867877145549908330536625840538267124804130340996748663557797857585014193895663847280853419519021129867836403109189118731556428926600693748278228083103841407481735669018447561076946474277310523548050622845856923813190006781984326398397240752235112694003452064690200807010682285212458631333971431417334129618999320783920843206792838901842049656442406612232312376611596145976660423319761687639735140835965131875290207779513769558713217210822075612235870511937679552481788399639054943172054153420764795242506557845676556582190612062904244081305975959494815785307091595581736908372062705337734890495603735532438353621108247458474834064415705420972330924205238230271268733298461897941937906004757164003082802154577497268752951345938761343771828383033738896266190629617359440789997003648542695196768979299878275454263559116865484845474505724429677556267474050587878495098982458993657251618280603060511853667982172720602591711602605819794961614731618655555842728712959744082620322730262281270996762805136672158781839145860226314666607870020200813588443671806150519951352886640595078340523802855479804764778437861822683132537291452301564231602281040553913588785063602711954133716171870223393473058359398571432069102129119466008398542833878899169686999933108173788739270303273097453641804305567141218309517823469394209800122698213532592635670445513402598310347755560094539218197051850786536809539353303902590680407124078926495280854556303528474342763900965644729110131860995672846371541950091097962268550179590702213094839566620901463996649739629532963445107374027150328530436327657957701876299830345199187731936854823877607646212724216397830689254074717589788751572259893543783154606103795368460830485259233628464026791645546798552186513035479980346912879660109471727558476727401947290490890721907650498405659253941303767756430570283330256866666024607828207096444081129472788729721334482593936149710814763932188648370900095266358321827718260946682326625401214211930520196319488977645340185495724241886409423195161351180753067665349663852778981614999470681100535074280492099000343248372549300019546915877771178885111810444511385576830410576991500156512836265467685472888446939118561785109969068975345269179964063292870774908853649229960061801335362502531268386055532332987364674644649217973150278433387646160936161418108524618068935311576804654125301557827412237896659173557364133025986334785607916339239725125431000872548323102459724226053721651043629487346452359202210059084215787376264127437857735730457404153535428869542411650412362952709386762677801753485592060630433783047811291948348433516327775170423164090531351043865087401181067742726826785419160729602478730592020889572361635420)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [529502791084886747842493261871620293270398780197177710185424523694390481027886674079165224446133780376266449849786423,571203542291081249072439793666759696859367109690072956211397905085341560225741817088784483221682509684794,348267877170094058631378020885573541949,38332820835930419956952488261370637817216494490264188168591322756405773323038862742473961545311473599711503556670,38332820835930419956952488261370637817216494490264188168468657256045713205525297370552900689455218893992000331839,4679299418448537592401426789718095436671935362581077657298745453662814126347273996085451063927152295693885505,571203542291081249072439793666759696859367109690072956211397904987340238552511539611332596265937417642051,571203542291081249072439793666759696859367109690072956211397905041785417097562799228224579050758025093188,571203542291081249072439793666759696859367109690072956211397905085342889940535244369957577396089587343429,571203542291081249072439793666759696859367109690072956213225763386579971558607252345817321401491719823430,571203542291081249072439793666759696859367109690072956213225763386573325418648139644112902574198931693639,69726994908579254037163060750336877058028211632088983912524158335612983406181996496245554103944585288,4679299418448537592401426789718095436671935362581077657283771637656291234222174532496036628736682108813156425,4679299418448537592401426789718095436671935362581077657298745453662808681829403261062781357109953866684801098,4679299418448537592401426789718095436671935362581077657283771637567061029509145820803681443197777305036496971,38332820835930419956952488261370637817216494490264188168468657256045713205525297370552895853014034643729095172172,38332820835930419956952488261370637817216494490264188168468657255680337796192571640982167604206397804417262919757,2824649826625844211936448949162131385813114348429827461399530910294312018341468985039847988980583035587365760907274723406,571203542291081249072439793666759696859367109690072956213225763386571995541555810571399030500615667163215,42090562382725539981371893721254637626008903211799673160731952955311339274911368031080411410312248961241708601424,160038985923259674363252822975713643098237623073631513740987695442004531763662541701559506230062276622790758055607109177830582950971742199889,38332820835930419956952488261370637817216494490264188168468657256045713200080779499798073396971474840422954672210,24957435293892099431301157162433163285145767451489654898350996801999700889898998759050002192536590367369531148923386380525651,38332820835930419956952488261370637817216494490264188168591322756405773323038862742473956708870289349448598397012,4679299418448537592401426789718095436671935362581077657298745453662906683151238790242050349774793394800926806,189559041062657358104030329172264389120663820225225904649753198665910812807627213349935515654514946054603122251435231677522223192,4679299418448537592401426789718095436671935362581077657289765987603053058818073985006194075690486297461366873,19983776327669333572646346776028107940463812703,22123733203013410254319563146368901555558981728,4679299418448537592401426789718095436671935362581077657298745453662906683151319919880464956456489183806070881,627198254804693758210121001619914734751118767437333958755909472488089691947927986104441592120270739578979,38332820835930419956952488261370637817216494490264188168591334737066381990752079562619343131745806750092317794404,44045426392710527726037711408072564447154330841082540123567594157365589634332367585082860490663910305558887175210541428875367,360820133009084643131700931854930447951088278250148168692265798773208888207135899891536806011517991043497814535961270183895605353,4683543096328022428997257015643566264308310225,38944762031595994338920335577227475,329669233399480131637884917059992166613,38944762048523317050807575350911191,4679299418448537592401426789718095436671935362581077657295752298309560437170955148442585954643203353298968808,2700651025758472938690081447459029421302008,186363582487442636084636876281498763007282829074752,8511596058176178471333381439250107065359005875225061475905638205321391275227422637055938129928625,329669233399488596627487493281627513266,112497825749082582939114511650876170894565322913915353217638836,1595382863628683746732840535666752228087485845148377525,21696115886713367581569410883856090192613504910596813965337018,1005715116232742672281066731257608289359941095234274167142473997757286258977446895507796713908709892399556,6423044785267698907412837012894673961251611077,112329429475002644891558320087766912977226315655531874959914261890084786575789517269016879760016523719745499271999927105122541094631086801829620462232063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1376674857840368827551645995258686147074790061089182532124695473950654104642718148789781508012456218111189957470870783357235639501197234744194754070489795379699384355403788505524296687829977259519913172353693452968288815822201454890943985955171461686340582493525084987281823930533758181754661052451290993272751176895823807158813080379942969659447802451878994342974247188729941197086141050557030971923154393712958446573959795233450183116372768069791577482935618947032135678807694830657940110910470070970777483038478426923346321045181024558341153135889887933992310921044877715350147033895011806571622140457309579767844328967196319189978125662899617822599395171568205861803260253628284132803924573501740681975297765164422356797641425038888610790392972444774994211035604748776480945121437082398012162125702353838197965580544832132882817110253724492834153511558454751054557159995370158530205421597619370477336623497203782102083807891702542668376963159634810257096842304696254548660389499935130491148480800651957755373113615462003752759963603802196497317918232697889274092363976498729948222091848059925164726022037666127466418697264736982626220338338584606451112574946478041921473513419792239583969877521260746073331418206608637443826676071722868126540333263409618525245374587154922359743020794159508381773865649840652740763581105661230765152258563998763569340298068743900682088131755466024232058383257431576631707424170329914714484714254410243098563018011175923531477477954968582763397054619546809914103504879751814948731179755659693488819999532897368711476647240712632555622318159749204364158749705972371150080547217739932173963163969753283783334950571486801867820223647323392218647558578971191362746114305496689758559874524886010104126647198141083165310002652391528187543516640575078616024358773556142396790162842083563155423514990353053549258912934727516899116820839782383439719776812109655948767139157048491423868910809809268323893948392506191420073023081439752913887176696234181227624827265187535279131524827010938534197252586994792334835218267454875255178869459491743057619291267413860280199906927355007747093408521220828030585706331135476581223125688344226730405037490187277028669240302037733248061206861813983521144457479564047222335530166411542422675356188955777222273007698368233841340353925631821939584141897530831082394415807197727350361266956433468761801456982245189654157386837739017746914718606299788348347012820368005378529222456920955831944231255922228027844874915510436906762772158400398685000037273232085842080320012974221568226699650907883416130387128918170617765853950603272861426155440909121018789480255280653315458379039287501888046598492686051477714686719448388114359067443301577810628874805428743530851013781427178310851533763471184812298778508285981246057542159303381144093324322898633563138542076250198588440023449278201812144070793443787549377702892374107422872668313146488689273005659809050329583331887966533275320251280429589283535449808312488430197224997814132)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [212681753366174292251022960771222512449,4679299418448537592401426789718095436671935362581077657298745453662814126347273996078196770977560990561968995,1829385139413248307017654491639371949993213741381604868645822772106957691383603973564848513916,2052652364263082177601238731893233334461310,2572472060214820866354010389193918586868860821194494664144888005520221065351914284063876760163460904028154331046560768897,199442100229241926561083134077777300315145909971447802661140763980936745438834848451109762,4991224191936686690514218707971007942870360033066635404872971505257114645196920286359544693139642500725711747,609280296867271324525661463375367180526166996223954517196407654450329383421002452362591281220618243122052,609280296867271324525661463375367180526166996223954517196407654450330712973516793355332846850451599106949,609280296867271324525661463375367180526166996223954517196407654450330712973516793355332846850451599106950,7339766774710519959145416634848769888328840878601749253756224548938623629185891471217242439143788690823816071,4991224191936686690514218707971007942870360033066635404872971505257098308985825724648321273482465623075300232,5159836853800137316764074812297,492563410275766920573445096340035827979456630170676360040406792835668821389461105771084819962349037468558448182535050,40888108580345337368692479655698497067993989390881877236719382571066149238310227834488708652272206713123661521803,4991224191936686690514218707971007942870360033066635404872971505257109200679049581070406995681941701955527564,40888108580345337368692479655698497067993989390881877236719382571066238571962774168128774108626466418022903030669,60127369418428579171563106197295000527077183492035798295945727135754682882134544742621384989707698280760292254606,4575734696852143495494330950543,131516961382891572695550657981760170964632387546906282130457519884184488741041952575485207695061001104,3723869935315049426203943150481,4991224191936686690514218707971007942870360033066635404872971505257098308984852119469744421886905159048602514,4575714142751846661379519194003,2700650360008501615829978394264931558400916,285804709439495551711819039728194757525,4460688102808745235149596245723932246663078806,4460688102808745235149595802857950492928091032,4683695546151472998891178289727213347167904666,35535793401932841276278785468990787268965437226189173902421786358357062030295489867708300010703354993453423640978601711608731,291109219548633835735477642924317081120956371714124462051157112998694860559379324226115275243613604142584997598037736935565403036,270801414923405201213323234320378761339241371870286197571745839149716706074095863905224518286267078241612313274604383613946536861,13731926387110321368124134350590634615138937980970755171231,19536009023835409468170510617152544323515334847855409392210412039714246753993963799892099561402841479679145234988600085214320306763703200,69726994908579254037429881910955364540728406583921826733349900599934944973957758553971303635285549986,87771946927976529643918020526261213070001485848864603150999774719130164808150255082671965218843763619,609280296867271324525661463375367180526166996223954517196407654450329383421002455989959035874864472892324,121319087723320984968784310167092935301088325772197,154207973622649109478481197839203607462,5376638963953921841557337818368232964740518901499333511177684833662791702313318992143680796969902159941608750173124666279,103855923787075543815617239758058001155006723928314101265146792,81927092120364850309380807632393180835091964287358393183657527103974094638601016984987618893064007497357472146346,609280296867271324525661611600097575264997907647083231238394738975587156624285136252210937467299956892587,1486422505625510940827396693403717146354607,41038415305642862695277406413893014637744597429888745858655086600064909648007535577241463412294358273453941957555,627198254804693758210121001619914734751118767437333958755909472488089691947927975222043054129572630078388,38332820835930419956952488261370637817216494490264188168591322756406531564713819342927794654269571933692980470709,314022468287942000287354783837148264998637522864244229476095240268464880758946438647899681284643681924003396424147894,351589486519064218131366043956168500155,44542112788769039315264634093740988,395289707478418050018131073492826996620023351051346776076024909534096302293654432808491832326023180311190935894598589,5890275649404794723065660498929426023662613508820601605378106330519899310448699995990366450817936206870979527,1229707635402501742930243912646419389895531695654581444921862023004463704262893037565626436540211444949962,1676284294747831798349486414774604047138536843971568593,2528945550636690755042208548059662096794615035051159290908231331749828769498438118351148686925535311447214090720141867809323599635411,48253138119924078371353890807229857985842694220135104501467869494815469303976988419409146048659661725801373606883,5890275649404794723065660498929426023662438259293835998714339537941341459794692507754758493524859820884206569,10714348990231509966298582183170630785138997924684801544052496933455757956254530907042616023557102,13070103765463135331502226938910752933639117512372444570607,395289707478418050018131073492826996620023351161801680864158196874483762375113661993200479437337770788119983478121471]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 64499821878078649584216367344612765944879998314655548079410310503147609712797126645278204579355075666240111616546640801686947038842637961093343462422459905339471310467957612341105378157583085337850714577015348006551460110160974751361633857173760967191795925838399755031552410542341295280514546960154144817454239479982141803905655395334033082503251980873014303534304119859255008503817416087700262832383049297989699985097110704922471680095751545440033398250929044403029080920577996994652071799294601919627881850081698749355352715985346398014571437091286367829997297344359016843254065497775912970552417490842287644433174380923554073975306974523531190823660250476341941522929695576156848371132873079884010996036427770982013029746793569543429324180918891593044652482423628969916357590155113202917877137633170438278521003985368868808046566952156553475547749716437620289716879406240630862867736319150320347172822686151215715456972133868674848685870818933002184932937933739472479389615446243662020497447690986273349460895340393611031997830003521021496752000744653857408740499855330215072821282612490832132820009753268592076940283746888394782600861804360896206666081711831358903163759136358229846902326080127477163516823650879598838130422100359033088624128957239941889341854913303851433042368941970882357771918425804444465814850873070092097310611027342829878357849214155522120450724175149941893783338190581676590406801873524512822639851235938659444349349128821609250385354656653617406475200068700042930547902192584673896597830591853815035776189069850900648665487080386815734327263115402183719178546927789625355935271908839079797372104114743170370079164864591319950080125447641691736717637445543129940051887954486720021814780175561189411880925899479743649686527393184800346995312000827890784061488633924098924227740633118667382523772451283561548824502549685565789339913644865347320776223505564260289735671056848582989693956291177093091139121654274006133935266773153280222883557216290552680118834387864583393209120819753188934611274944016457179139123582700058677969580081032006898334090160473187815943747513330451287965907565110413740958567531263948509797889653026832725987989320402871016514118794556542113388435607050195447276053517879438511827235854858591473154068752527530525476157216360264620606028485574130698450729068296317366642683214348245033770500580772382264188835828291214054192076210307432242710146315377108575691980316655064193458864552134749959064165884440715888727276386309451894627995072314146450316271900111595688153878287859876202505018413666201398386785362549323719221832662196610060075985691911659109974557874052062236663982876468444911045696817870670032064109702834855197089113026180219205305259777610101060849767916927718802842969575301700245860318611749299295095942075546754680248092401953840013722418734958963031618444379391340641711774001167046701842142428293812805142782164597792289309873358050333953259781933396135710044369492606566124429805530460376820264883762764813969463373201989)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [719027789233983730842976135123220950154106232823954589686809248694946841524266063766620295618677277041678,719027789233983730842976135123220950154127625588452344406507120424792396294977603496352915646287553078291,26527443219768939945556394093223485543393959287006116280706273003398939350307331330315967259240015438818512053535925241750566,93546855011641180130361959787209206225990757819435,26044396715878900626898206834467885,1055007545512633014506763414761176662725472624862873653073963301118192141417794287497234028034529746330676,10714348990231509966298582183170630785138997924684801544052496933455956036332813420633785611953224,126832664879801548590263447750361368995123869594115574568648586728121080231888822007342153,191832215134979855995984583745021847604849799898242,612010661875871679344080195466058089694037922169487896430082958692455045395695503620841874856231049207437003241661584,26527443219768939853811955745304280729935360150389908199841330312276297241997035304912954402966352965607473534673974317917429,666208715418539858940514033369848233268896244077481411363645910114925327063220819287617889235596178465006341257798975,395289707478418050018131073492826996620023351382657563961456238072395950101815622746385725102847034763769702024062311,3238213283663200679187546755339618305930147010167913185272700444402060796424461207899066036226755993477957309527337575798,3238213283663200676947802013296264438539602087038716622035465958887253340133593161643207644531670394374440267209351734692,1780226579303195902230511455438457996244171750283570428249037268113579193485646560145105987651254079225960280070637874070202158786018,217312814856347155282427541464712248456819562616938319204029791628123652359354277237163824010584542549169982794002048282941040119,37570406570550768761807538194811012678762835803300480667991257931499536911671263429674848195278191383667931125150406451166098136653345337590989295649348497847723519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 416516444289295806500971647340033838751895971972095848442575302620476312555345377191650473525780381586933550934263103357713865701782880605003046870503150135768277692147336928422358258557536670944353731383078840706263382412817849151452164411217569416721893343831432617466673656393684534979242391049021664401925566514586450490669941894442148140553026219782229160819078218873120623191567655404698432722252840999613829277703898516471697647508821534705980589250053093436643087715303016047618952551854806725207070785515759673254569714116160310854498102505903687862016169850588847902361682319234573278083421467251689524448533834087173973114478147246915026592972263461020768613219307583695455264311151507085778859593445866376355279894768952699161059031612128299189232518927185946176896769219684788314186595726153221541690197199338594585830322465831664233437550400156710209355872618756830979228172733258349984051396604329667648833194504063043412491309720980540551289699171961153744987761249199919350815858026875506952186616573616336641471588062393603293531317009116083113439963153462345104661203990080003898716514844754039837423932628629104695381750375035972594863029357191129532153748683539339243565442451053291799437725248627321951081059472289598742326520754743131176970653564559126072996163672530799261357804519787016618055427875590336296146984516017821278616327694127913178116817917614903196261830105528430957632994792609253580987392454463230972563815769061627010130573441516648535873421083307005464089299291105260842989436909425277630998744933057058874610363844127768008386240499820975620732096230703597222968414453455166483295388037299405592310041448385678160185783157247177496683808850745912048659715447831158322797487344390141380101314053912510774217231935455080377139778497927108698686868315688354468408442406317922723163948338193459807040422018093479929877074545313139173132077450344731276190115688659730648034110658699279813390134288114002174982093058021390350979758813898222557131813207599717966730902395183678349398866405395071135553661698904012930178099533362460104208955577248821734970276593057746748370901314835707390282945395043954694779592437464759351326034979148112650830767565636976544225379379769141980950265818972060915451935114797707362091449775563425167486380244066811361939592003347043540513937532732775906962617714794503514439632927851645469422353282545565133827291822661203323364461855934238409363483982225343473491945258234993620893570066859098294523465777962104086399175761104152949139839551663350897272562434515223443303023591057840636405411581618733576685555076302247245672299998556139546936311195310594162177898148823316996265232885699857080012796956508443010378538363690554560238578613031453955624096963856706044315236432666436020657934101933401)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1307903929471619868932932395406571140764037832603125188482970817072236078644189776781898786770,42269215117471162128214846781695955,4697656369089957537028034847740512517569995908952599017967391192422130006429663583099053904707784478000523220,38483200975584932143333661472811732413117726320446947787802334639728716509146644075276905277827748765668112181205,38483200975584932143333661472690278545743099700088611603827750586894265043116767552910369193132030576714947078102,4697656369089957537028034847740513422416602878476008107093213094419448963841201544814257913880322522203924439,4697656369089957537028034847703457239983570196342135151945471822783562257732930963370911812210665135255168984,4697656369089957537028034847688630424586100921140625243496935966709624223925415007874124440973238901351229401,4697656369089957537028034847733102728815842583517548584651613162113272092061818292270458813386416469487757274,69726994908579254037311294529197389060967513984863874989614484175383923441470578409235196042906019803,571203542291081249073654161839367665237780659368365678631151355030913611984657886859917110785116140054492,571203542291081249073654176658040989612951084622869337280540814370306894138287734893362166509828887914461,63734730825569187176483508089242775523125402182763869940861097839256439461993062604983250695702268184714289457118,76562286963463593531508911330555997894423677665690180512195980528331261422192381273778405364499326944,397740284326324299370702820,40888108580345337368692479655698497067993989390881877236719382571066149238309563220490816194335718772000140928999,405140209027516669821200915005270196560322547572655877736023503506457943866067970556292617174470220752282549779277808,49455591922304280984033314819979272041054998482990219450198181580378166975836380820858175842541176034052915963895,1649468138885680282735696474331126227392907807202985395381471471605787317476678804816176353422846117871947577322499781637661478065740684906833919]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 563752011268489322003481084434172110602581580118688873972137369395344862124148983110847559198598725188631272093114121890025340011188804449692571707248934450882489931507772252356457886937792127144625132681277940320075278173982213270304029044945875117918071688842799530243399669663669938133502282762599424511266994026602290414861827735907231078783499811879570078635438419439876302337186607141473188170868378996159995037161131515083056866839678426266075084665117345653115595388735919146822841003963733803893085796247177476205068563311139371844983224162117157958296472813400091913787619943099813040562557443737996590998921429162957890083322935708210296071002234831244073988020219008603852670440721569280822029051648979934816196267637497423274265163824507216476309107092667861564728601270842482885144323716161194624093047664353209969399054469515765378415784671901081455612747502300119108468091846815142929148069556136839298799469349989950901036366646034348120741440004984797895372220225910809732555722165668539005773910211806386495293418390468834302995596970299080982825626079071162605320867080611408266985043571159081990775809313731883570240463112784292551161903554527295207269278636655587020486699908255465930218832543939579415140111981455150188842867900746039607094332531082255053149351962853707384259750114272668624795544794516796616698908452460875072318374955657022689375341052437241362091922425487969251686428886832715812357555806981193669311441243308983822540468877894003096119150342451056825168294298038266093321670096472948980549395258704523859141126473137108165231274007507217048962257439050783832135131422448652726911890971310357673633461461584629817572235430135665036991644123348674770683668509094361671944124908517480386353752102035962080037577364779117080456434514710096885340254792030137374943205258334096609287229854281371694869474347343355089323210213157405728967057111597396867040387657551099100904027259128275981223061254247351430120285703243414158347148057534233911813517683817008126390525555480675295015624248681349372225008288888192862592577576375926052089727404386563394959733263346583741675341224190692075691277239091441309935934186905135045722927075436756615266785377974193654331846543342920283088800410542013501251986764412255839262510464390888962661345942339361500065847288779661344437674645740111067405429935534171629810606582743204811241789689418051436164696260996687669916641959850308082522319838076008851073297369097099447268362658460656899163166512693233934918021130119441157717219126868945572015571083911740202885410124525007335246065793946642908027737338785630617217646623739914494039219886407748204830038093735784978320053431060591220567794005400741431452321217725679127497288985988311562912124694352338696714826726520048146652271511534578810440210753674762841850020020344313817312720238251766086925037709077515104)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93181479602308453832665861010724178354563240601807,1340496505092971646313227526421121191340861326901780168493149064261906179440403164080833145132,4922359118844283293895594289453,38332820835930419956952488261370637817216494490264188168591322760425973392153420134109286529774887352016010586416,319035490701483669729160002654647658801,5308116416365143767824230666990231595281131827,106067228877151385419309299435674035805658289848732960367651126,44045426392710527726037711408072564447154330841082540123567602389307799209927298871185370952802565743418005080995120514443575,69726994908579254037163060750336877058028814282901427941251060568963626460818808501725317275276388667,1039013190695334286051438163970960334808054739714994786866369222575803092402463671671236700607,743664981397939577159108000209473837213465726058033489290407000508162212928511882485644786399687775201729,315254382391991766578913300136806967712657984394710781732857691607923929931265952472944298238526699001544650212354529,38332820835930419957066578191481804001338512179401492207169140287260533607337658882516529518664719275787942996472,51968715578919640439606123867670811146614073637266116194348427686596512508592604236838587372953027823493893466756640081156229805361668827651530328182278104912341503]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1533940506585144782732652096692130747017153160640295764267222696355971213099483823592715520234097025260461369467768333106585053662709383522061807650368936550291941520977353409130603276557905581657852190040780523249199749568679920456191565593326331941080328844106800935929974987510198059928075893774950621069483770275175760778117416436235435493120954234040791661132170170757971619012465887785197355893788979795042654611867008537932140902472876456330164964838846042252446961251442236476133860388245670541678237970285218237197690129005778701032076985991397117826513911253661022766526306266076391647787217149128019195390992694878538175542123106934329687540402251554401554838227591341013959566902185309137627222662808214225640468119785889554291518563018965044360204773654188144445167621835765913989813319106864600769797116008616918443300764553713588354767317791847150855704366823952388915927142938409810842170789156559307827058112784394631317170032543324260459654185866359483710809011120978028468175297570320003622626751279747111774540604478966020286117863041048928553460489533756610721776665379313737082194601187587588563227672502296378965514674118946844216161057109223603374684889244947810722520108384784737843635292793675306719790853051844175277991586382415100525886210414046264188366743664335052058163765765582296320730925313474220094480352836960489115989099685098785563761767754977442351775597004105452071531656624594726417064653204872346971691159310433360914399163102468641129816870480333196464980745087652384814050010905174602151159653199996543442551223514154826877686600822870407650428178824324433508405826553699138723574640933738909252948575114540937047494710662468919652345958551804015741070599032005959961578491685941217474108155190217788163154691187512488430394399510780816795184921062474565260770027307334815422429937822313421217195954794292429270210253591557745274666124614536549974332723383189917213827993064343992802931858814660812277300496918008652665814340333868584073155647558629566465486549201427757363297948284832453753263471079400890690288600868038924876469716584827895515430359432678108101283474722229839348909358754713921852047511157473946670501498151102730596273427914861787570804805605729121842964163781076291901799600779442230330546829207502956300163687481956928884001730645568974840461031293703177374996125947985212370557289332243071007736513362845923069693049323059456428049863238665962591072796657284870881907470586243082863506484106953215461583248639959544945635733140910127005986098372687515058937993375098972529712804341072077456626754553636837370453835535206919359065839692319683996578222894534329273419259662804147577520647136867366383289472642203180757699681081886718524537487391731753370294023074473622470578983169473155276832906914125297239048569197647302592702498988336199557768139225906152789)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69726994908579254037311285481504692385953675886125179196246147196632094709734340612869409423338089131,571203542291081249072439793666759696859372046605528497694728688180950028697283566333747590153444847102636,38332820835930419956952488261370637817216494490264188168591322760425973392153421513392383457376301299948119501485,38332820835930419956952488261370637817216494490264188168591322760425839565902164842460518378387971431977487280814,69726994908579254037163060750336877058028211632088983912524158330296233761554580205727218259244198575,69726994908579254037163060750336877058028211632088983912524158330296314891194203738228528677424048816,80569084058892023587113143819051135482532086093113585922449272038003838826817122063140461569532651403644797823665,79967857157701922280773436786273065203523911360593056035548205549291593316387782301613754625946150615668622469810,9853441257835638295129159006011432257358902560576625780532893051911197121560974979775835716796893754646702771,9706657346412273718386066468712098693147922401269855788613687366190434057491311952059354529397845710707206836,571203542291081249072439793666759696859372046605528497694728688180950028210476019240535552778967363726005,44293322381006870950644679648584853587089982597194145580826318800047655389174256697455766275673362150012870490042311479765686,69726994908579254037163060750336877058028211632088983912524158330296801669021064010564049165225142967,2572472060214820866354010389193918586868838587303888727868174819847840335486380918890694660213369396619465808836229704376,69726994908579254037163060750336877058028211632088983912524158330296233761554580205727218259244198585,8511596058176178471333381439250107062747584427745237294009296671178719656133097290604287824603834,571203542291081249072439793666759696859372046605528497694728688180950028210476015611839542459630021094075,208512837799811365933179644884180000374623839295177775769524562929310307502254839365926334703213280482469247745713103420661017277,4679299418448537592401426789718095436671935362581077657283771638102344255135443220118477896473526763396377278,38332820835930419956952488261370637817216494490264188168591322760425928790663023072863003458338342055292998625983,38332820835930419956952488261370637817216494490264188168591322760060553381330297343312082250159271300382236715712,69726994908579254037163060750336877058028211632088983912524158330296071452757729650757926370532240065,38332820835930419956952488261370637817216494490264188168542282899097975676589272287096988715619803105247128300226,42723849066476857307106456846960100883621623829711582186913864736648971416107856920543914642090882054415846345365966523837123,8511596058176178471333381439250107062747584427745237294009296671178719656131769034939196711742148,8511596058176178471333381439250107062747584427745237294009296671178719659760465045258534054374085,2572472060214820866354010389193918586868838587303888727873113342731854577687194952127473433532596183331822089276867324614,38332820835930419956952488261370637817216494490264188168566802831772119181311382401808494416832241613297340754631,69726994908579254037163060750336877058028211632088983912524158330296801669021064010564049165225142984,656327998529531474799479714156278438078676623718180360251182230695676764679315103983273003336228187025733848649542345,38332820835930419956952488261370637817216494490264188168468657259334493368274264050151829551367184415528583277258,656327998529531474799479714156278438078676623718180360251182230671722752575852662771547131229579689115853564986632907,314022468287942000287354783837148264998637522864244240997238955316178209462364329732831267426973766753804146438154956,5376638963953921841557337818368232964740518901499333511177685838538549708243078475477854846518381539026843885569614916301,38332820835930419957062494172335809651685956422641912474366679583924121833453508906382162544956675756214508956438,1633829685685137642735883705552071646532272775589674988584753288968937086606323649771242367779,1529960702877365596240735352364027015703333,314022468287942000287354783837148264998637522864244229477100116053409574117745589897157831588004998796477445349419815,330047522103732358644607785,74648442579278458097682971881828079199739654413658619630323431247722552369629561683863071749935573827,4679299418448537592422316308523718936314404515323995159152348508745985890703305604212142126618216537299987292,74648442579278458097682989975667238713759711077187241305333829110907098205012853218859351152493964182,611520041609449128736218905655935624804267248956691412011609548781349796936955190932014467148791859489693,74648442579278458097682971881828079199739654413658619630323431240411473854442152002490892674664606623,330042799737249488999394210,74648442579278458097682971881828079199739654413658619630323431245728710356135473920832919465237785519,41038415305642862862159567602356363818750656966259882823843241238718623215393744017461082324834494456780386577395,884993074095969727868617137764445303033538847541621066875577282477719013793472481825459579473198838433750683879076106569603672212101082512620832754749254655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2565399063496817030123949307013912105761878714014667831059342784235619670244492955780949348013608867403734373220390764138816693122065893237570718019523131268152502436666932686996815321082002607726458983091212908221850964759162420810029341819817770588865559333792550675258762122205034804585412118569136269106100982450622143846833738833216739986843814825136547694601341248292597548234253568321043239148480406106830991200508522453146343962833311840419880152176552405243572168154796732954300388061345412328145110701010045364332456302380092558555355506478816484578677863160816130039529925346337252584968170171550725548055322853624283807933150604882483356174111021153771772838699936747474678524989039728169166995996267719163334966322413354569083384319751224379125203337368956977024568653256731037914046327365439408710797781094746373042250308135034231002227521302568817651499924054512939253229680267114719229910280088941057929375063056613824699322718380300966528562945674621151204554138975044088855895832369428888524476543237462416601445961710113889833996298837030311030203648616389888706266438023174066583219075292479077949701915930182364593970824841877094546171845667735077473011721035465806891135789606635354746127955019723962508695095183483936030421696010278165061528520120548536924601147585924412856240067429777648389713527909120327650945332636134804552627204958352433476358598391351793595325015938247337269423969625788017827856003199778629865546683173097960562660536590718433586807450296940130753486600115889498444676903242307953089014119714427672850667562119656740260757355718653915352608710918626578092133781359587276375657242871332066931877146006817671893239977908829561722157073668653454039217767609527149894228222351053164513318892952094829679382722011264476798224272681714094106928117342981175676887654284826465017127280919644794858123631900559474086350611945365611169682317511746150676862132509095694485405579567045626127681189104992698713692345033812826562943075316325203674799573104313607960898871056219578071239727830450757498627435389155917499205882897333029849882898006420168515993738452623307121055979408981874418924989213480558752325100724355000447346865803008473197646833921755313170611279250368252721519920616046897806377813412282133068283108643212798131221965581827674261320598976524919858487791597838313822512691092911106990642358172179141455498099666763591019810731493460638798526360113531711510183803586214515178392440955767343088821164960183342299504526992320313762339086382991590860972458693308592973831213914144880268160773502077508565598746920168058100619956572927703976179633795620654176514693624558850700386859149309849127042384763349621305471048025889230043321314069227315894411369952347696153549853781793999762375776185335124761841865297912741243036396559268079423457292100433258963527147929084837806566200411426385245988773218029783224721913512902463802185322654877576384910167277971973244446856386113771144786787943062350265156004247454782659891092)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5144641183383655208921821498497829341960886350980817642687224344557450708503045478850068427735900519794623044709576191198,571203542291081249072439793666759697034616636455679619978190751170466828377343999184321572009006782852320,69726994908579254037163060750336877079420976129843703610618988177994459998675218992603050741107633378,571203542291081249072439793666759697034616636455679619978190751165022310506638710046624114308208012668131,4679299418448537592401426789718095438107579485844927446861338633543862767670384312701944744412835642978970852,2384668572621533549007985013471047783429465608259071139873165509402763224862948038097471934811903608338310292854237464887626444156133,69726994908579254037163060750336877079420976129843703610618988179324012513016211734168680574463618278,571203542291081249074625385104266262072902745679516811389708385485321474675883956447018634069298122960103,4679299418448537592402919487972626259710239982809605839078264530131839200568589950690631057619483142756871400,69726994908579254037163060750336877079420976129843703610618988179324012513016211734168680574463618282,571203542291081249072439793666759697034616636455679619978190751154130616309177109384050319271665105743083,571203542291121990789769882091677779832913263249657795940262900470425702740085393183069191386493849021676,571203542291081249072439793666759697034616636455679619978190751154130617282782287960901914832129132440814,308697191981911122353110752593590483092342346554478094992613129810352305400205176507028208643471255687606593804173240757766958320,8511596058176178471363235412472786008901954384531857170048514900350880706430960081704376036601190,34401353679209041055179220847963500,4679299418448537592401426789718095436671935362581077657283775292748559947137766160157572098518923701295099250,38332820835930419956952488261370637817216494490264188168566802827752677342980085790493389707331672107738311273845,69726994908579254037163060750336877058028211632088983912524158330296071442854209336474884171339246967,315254382391991764118189354782289043942268152017206886444607485550266123423045529779020252720518065108787256568688006,4679299418448537592401426789718095436671935362581077657298745454108943378486100928803191670048542790831418761,69726994908579254037170482300219039416699948362234660925935833475947900486966268375508702991340383626,38332820835930419957095088240655415959889289831301932635222769686268849351448611576686441164052784423214405234059,35038538817943390785520625541256174897139309089103849993967339526109610570071594714983725689438142000838860874417922575019405,21073691117279812537187734602548173884899699172601275059899916707634745107008129017310010921038436741046660822098630016085398,15577653234929713199536579652267418,14185327923602988850190492455804002631667455962987798536957048209265653077534653350165888947563951,573444380992426462627723346449461815767128008550580810850628221752609955342296889927440377105861371342256,4697656369089957581848298947059630341664379769238525712114679268861782014675957271213075752837011118183525809,571203542291117919204555197372795270610388791786043133821926530429571032416730960579919026076753883934130,4697656369089957573695679010999303840962055777689355172848617374199762681235691267852291998573733190175927731,573444380992426459643480371138657142602308993199446708974593270287659204842865542569542666642505469111732,573444380992426461633076873629884887334292406839259365098620637888475626275831630177020257268004454247861,4697656369089957557399391200375320764729241006924026216529493856447873182599397747383623516976755083827064246,63734749182519828429545973509808820247925269178351267882252920600422283324672925545213822900011967843057459637687,573444380992426458151510661910201841941178441834450729506224515219265510569229213476369950833793573170616,8511596058176482028216224747974536519500232792130258713274138655469850404242961898893583684054457,573444380992426461633076873629884666316639755908196995084479691806076100200514947199821834251195662839226,573444380992426462627419789591949241459452945718611752167667252434669265247002787168897587321161203690939,573444380992426462627541221240811788634855212946793862900513590803156183293880828252475318853350834941372,69726994908581740775147314040254117986929615185446374717380803431683651261340435794713756844660207037,573444380992426461632773316772375957148688449424970071966754950839973830366074833382578593296094452624830,69726994908583730068092923333953715367689638767042189848686667001859416190107114811620413129267195327,573444380992426461135450080368922026211216469996738846566576839474612794212518027858962725672363789233600,573444380992426458151510661903869461953163052098504298750942572214994021990271710450714601354534414560705,69726994908581740775147284187385093838697051483681788024083477610989654334199542173632362995765063106,573444380992426459146157134729775126251942938128092409707136816813960945450157167262688944858860324236739,573444380992426459146157134729778218288226193634970460067097147095402904894250988440946802631919806819780,69726994908579254037370572840997840168479641889930522071039484280983600584996873665942481762844257733,69726994908583730068092952281976132546398793379680954639986673865141875155532804423529268933958938054,573444380992426459643480371138660234746441909005044651847172923612646950579514648427548037269391361027527,4679299418448537592401426789718095438107579485844927446861338633588475163054328626626910517325847834401025481,13993059674161600182063987379534984468339074944542324839363583708098554000939425850480221671282982296893537872975272550435947056543673810,64636571177354338969110915905777343100692003182626997759259278869694819765342802788003423282901504671580866850294,69726994908579254037363160336709933565882159059841637780421778388897789243258659403707726252084407799,4679299418448537592401426789718095436671935362581077657283772369388342688408981052566024590874719843042569720,18905186541716694686037329817677305,38332820835930419957062494670387591362935710443442779625305545580391922950794888110968932830778149376470322097663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 179472269927476195564382213493529121020793240636851646554019254088384360634434628173326163327073672977533217740452032414557156120126597157839372921760595227297171332552229340319058810401390184017207581729432474359839609682605860052062377009870590376925261077086914277051519989677024431509934853392020183923637603908187204213341841629229242632873243849834080922273491337598262476736322004922491743297856660950966168432939013911391373404416404066242188258148863083139895388941411766919666169219382561377107279128942971372883097641638289898916099443077356876612926707063204037683862050337992732721929510249435872302339876279197638243462046978127396231983262097009366629271814469873348909722023477866935958704966244640539209295205005920496570525895807410298496433920567331232167862852568228980662648401836711590328681898746151186675781735137608268470494454178207395730474557851429718198193832940274983732726257337078714029968111860421854380116888328621660366297712935861799697760709808218707643745768508182414069648032693887144093754391402602473051602554860400670395427554041357113381402297305783556978928977581348966520251096418123171347810486458240392375165422197911844111425115301172061982431364375752504308382829799341145286901025620270953684829334267140425540535203481792102168830433849246962968519538007148564349661871120033615920020353290902119331275460438845808307552137104742332267865829290954239998687247818111064685940794003956137864743997500313464584486384140673972116567496448971842519909104148017690447142798488766762279524458632680019644804702415919053483737999974630686011758594823788327638359303704284534723263726603932310419819881279747076872523032223637042688118240052883610401804766766793427178729899570643760447755028627745656394712065079933584036299514019200174050391387693802209399886592414704350819618359512414114308269818725283700685867353373537095688126905160619887516917011739717940632972258418632261051813707386491491192468208701146171408632223015237365058553757240952189207536358484939931346643790778733367832013763876730874779960761515481354408486214904646613200711078943911885932630363260994906816424405799033717779100778178844063874812823744101862218196416703035580140888660635474467428501430835145111510903426832212079897408554090771853493744088035379703894386933527591152142681740139041212877953006853948279275918466582496430363247185025946707869239612198393014989146997253339754455705337238450215687421322873405217404230604016473250227977851646261523941490235997038639693804365763246552441513700032711946364220273156769193677793077782072757258645460434147515197589867070616577941628515128617191120381755047753631802584872659047953332961936249025765951925531347141853910957981769066112325141723531854062469775566456026815133133627395958536286137513305057353526249371482067752390944779491051937606598617515801899580090976381216159350318057142806416152300925423603817253962708132112966187274598954755585419208761492660351444518313691962982936538878449159154817484573404523126617505936434199831878897175932206567732600029299969483440340178600194113643674603164785616195988368173745)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8511596058176178471357807658289786812241474494609574924367892869738499648975432410547220138536512,2572472060214912610792358108145864902042140003911458697171373960020974269732844312105262753095133455474285750760627088968,4679299418448871348549796088426135369951330083960882684340844871913008595673494263230752145727629783614991950,4697656369089957537028035333370673058747531175099870739872796924259219162910823382886879842884317582872129146,4516285767311194678402851450494,37682762693104385052869964916209775768108196600888439330152969947351806302091831299408121072599203208499480614645260695481985,21073600335058588319932636961030527232924678135007685925019372989515688272132164448438474291520015994993880944683762411744904,69726994908579254037163067083379365347526344664505023173779927337036137191054711137953424370823179915,4679299418448537592401426789718095436671975805792489453115219241436698320672921610695405914166784142012952206,38332820835930419957086938604051823484721177770902825012299297204648559105148501355672471323005334188424329014931,314022468287953199559613961678674140024189373922138111074397808894667263331689311834322849173639923268499237138182136,1039013190695334286052432177214451809357914407329434593179446628191492403332286035351786598393,1039013190695334286051438163970960334808054739714994786866369222456960848631067165280920776698,2582563900555196556293947239031519790400274943906948562708199147826405582631442165897628465000102052147108010947323736063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2224925731070255967894826715450053151531541827890795632259780760792727191463359049218843015634499861550612922150101233177725320692148672254952346289673566899939355094141722435250557758916330608371669615003959336678096319390025751278795773879271040361994011651350989238565803869459819303555840938919620167171857314567750698226459781650827063619004119171373882623375723814718924323599515781021506370208014862673474666543224440681717329200357346952717994200289157468355809217097404358278290018675490036104405361203361638818957020868402949548806667657914800555343323526582110986257336079987539547686524334919303800067035505189277278874890306234861286413832543585024784135081789005173557375326861885745648278800019971477522192928875412477688377954724917514241663266966760623396354740696917799064682430676924790311526615870576539501210862879197066984918587731997970579198059011442055170157967373220921881483857636958466313904138602571767951470445240541502719625075076539122136937606553334390347179945285539888389000486733388301647978330511970130189802220196243791778784807043879962323055419205943105978239363040301172938684388090380557303716063217677576017512532899927718715074399770941230411669379958769306416354767760999539753171066904921156315276556603499971655615888934616646791603545728265891741400805739870813179138889322492493630729284706768447283871574364441519556422802688236334536589402673659864514064913118061789812061326925501731672685143035128438817697719200377569391617571149371872887508603399868033875351158731254173320495964262870123032103317904506222219832859203028778153027551788297736175866810223839197801783898531599141107467737391966774456538629046317482291906192666564723507653880777471651382709566977972430885859991861284327688947403896497771384196248651053266566024700462044767552975570342818034083061123085231910217767562990607364232807183419973647581417140544630071497176164138448358250456670176408214850479486865765633592377807543287830485858799629040549008907243697957720351131753591980303337725499534805357335880284330936558655415204006828486512518311799228019675893695923852110681244150164263813254337603271525474777516299217354729512452205250989689361149044933100303099390130762687597410083340130108261431786099483762960017413324047041071363419357510572298639342583994099363206081817845342809601896058157395517790612762560269564641645080962708637970108659326249357083159231743504092279734336449211847411503262066927726166143944133344807906984712016025499210851725783971767319313861343889501948838953353677748349833335045108196791409238061627421278205166010314426702237777290067758822022658499348372553847544311046580443709381611146123726214440520109899331094445156332969593071015281875804539495616287402232896756850367355138653997990756453865475966927098891056883492637763586980058949443297098423496633382608414858960181143763299018409879123433834231729638780247414320285433559120910553382172040790769528551586717294346104144412194522)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126832664879801548590263447750361368995123869594115574568648586723284196127611412157673683]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 212 s16 12288 (Replay.Compact.unpack 212 12288 54087800412667655827396002864020570386248799791525898732075922088743925948080582613592306577186154511663823236316394162046208504072875292094278448740885214497986472282703098817903476160005570534817269774734143260717001365935488350656237043629558910386214765767325970662784155588364303002160641614131910859558701753903541148559019483622254222213544305392766239976435803006171290413643369975022185993507207496175657332758103358099529627864948758490619946416538224204517560543786403271821905352267975021644064445823846536141145649432529506554443513802557083237565340260384350814579885919363540385469172034881491437982886198387708493212804900583772812957298161403482719426349661700414063480187064078167346603467981621153156948831105047882503429053209112137001138369966365975831958659009620343739374532473204613545254136538980089981273825843279888441209967317129419363642385869026965168625629242040652665436745545228356428649568739321323033962626318295901744080281033543328866985330545907520303609715586425464076953511990712066757986398721964297042612349160031312596582722495200511858578722331944571618652404267145886716137392838100752544554848665180041504098932)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081371053252258937662303132884963411659078619520841833490894710877978632 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12499
  rw [show get s17 12499 = 61518081371053252258937662303132884963411659078619520841833490894710877978632 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081371053252258937662303132884963411659078619520841833490894710877978632)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081371053252258937662303132884963411659078619520841833490894710877978632 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081371053252258937662303132884963411659078619520841833490894710877978632 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=45 ∨ z.val=53 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b16,b22,b26,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = true := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b16 b22 b26 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b120 b125 b127
