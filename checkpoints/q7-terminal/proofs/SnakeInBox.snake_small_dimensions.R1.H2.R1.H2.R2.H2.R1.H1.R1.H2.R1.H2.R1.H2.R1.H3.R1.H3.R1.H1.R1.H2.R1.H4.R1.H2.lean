import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 12645390409731) (leaf 21442020302851))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))) (.fork (leaf 4210951) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 61028197326863) (leaf 79715733987337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888))) (.fork (leaf 4342033) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293))) (.fork (.fork (leaf 4227349) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 30238247673863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (leaf 4260119) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (leaf 4374809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 54428443107331) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 31339772715047)) (.fork (leaf 4358439) (leaf 57727112241189))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31338833174537) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 100609542250519) (leaf 35738356228151))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 68723839311917) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356146207) (leaf 787387293610801321311109300254))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260159) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 802244386511814693860875452420) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 4342087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4292939)) (.fork (leaf 52232104501263) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 53332689952847) (leaf 4211023))) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 52232641372183) (leaf 53332287348809))) (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 53332287332425) (leaf 53332287332377))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (leaf 70926889394269) (.fork (leaf 53332690034767) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 124802288115811))) (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (leaf 61029942616163))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))) (.fork (.fork (leaf 4334095) (leaf 67627817787491)) (.fork (leaf 68727329300565) (leaf 921101138131064978430174593076))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4301323) (leaf 137997098901619))) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4235779) (leaf 70926889394241))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (.fork (leaf 92918464454791) (leaf 92918464454789)) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4489615) (leaf 88520417992841))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114909770817679) (.fork (leaf 114909770817673) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516339626117))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 4473237) (leaf 102814874558491)))) (.fork (.fork (leaf 120407060602907) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 103914654638235))) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 88521357615247)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 124805778268291) (leaf 124806046703747))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127004935774343))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (leaf 4407719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571559) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4473257))) (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4571565) (leaf 105015105871919))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136902151184567) (leaf 136901614297257))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 140200551833775) (leaf 141304358510783)))) (.fork (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124808194449539) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 119311441764563))) (.fork (leaf 136905641107669) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 121510733455565) (leaf 121510330736797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 4489693))) (.fork (leaf 140202699612367) (.fork (leaf 4563499) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 131407277777123) (leaf 128108608643239))) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4407783) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))) (.fork (.fork (leaf 4424169) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 140203907735783) (leaf 132507192058063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 132507192107241)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205941) (leaf 136905641074869))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 4432411) (leaf 141304358969585)) (.fork (leaf 141304358969537) (leaf 141304358904001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11275427880) (leaf 11678081070))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10201751576) (leaf 11275493416)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 16644202616))))) :=
  ⟨⟨⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 136349643374616))))) :=
  ⟨⟨⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12886237248))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 105564391079976) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576))))) :=
  ⟨⟨⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 136351119769646))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 112162266251316) (leaf 113261777895476))))) :=
  ⟨⟨⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 105565330604086) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 136351656640566)) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 16643981379))))) :=
  ⟨⟨⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 136353267253326)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 2301963) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))) (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 2433171)) (.fork (leaf 2629779) (leaf 2891923))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))) (.fork (leaf 3678355) (.fork (leaf 4071571) (leaf 18321965080)))) (.fork (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 23690674200) (leaf 25569722392))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26911899672) (.fork (leaf 28790947864) (leaf 29462036504))) (.fork (.fork (leaf 30133125144) (leaf 30938431512)) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))))) :=
  ⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 3285155))) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 23690805288))))) :=
  ⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912030760) (.fork (leaf 30133256232) (leaf 30938562600))) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 19932807220))))) :=
  ⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 26912129076))) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 19932823606) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 26912145462)) (.fork (leaf 30133370934) (leaf 30938677302))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354596406) (.fork (leaf 19932905536) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 30938759232)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))) (.fork (leaf 2891843) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18859262028))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (leaf 22080487500) (.fork (leaf 23691100236) (leaf 25570148428)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (.fork (leaf 31609946188) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 19933020238))))) :=
  ⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨(endpointC h 37 0 35 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 42 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 26912342094))) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 19933069396)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 30938939478) (leaf 19933364344))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22080847992))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28523298936) (leaf 28791734392)))) (.fork (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 29462823032))) (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 31073435768) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 12645390409731) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))) (.fork (leaf 4210951) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 61028197326863) (leaf 79715733987337))))) (.fork (.fork (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888))) (.fork (leaf 4342033) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293))) (.fork (.fork (leaf 4227349) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (leaf 4260119) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (leaf 4374809))))) (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 54428443107331) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 31339772715047)) (.fork (leaf 4358439) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 31338833174537) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 100609542250519) (leaf 35738356228151))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 68723839311917) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356146207) (leaf 787387293610801321311109300254))))) (.fork (.fork (.fork (leaf 4260159) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 802244386511814693860875452420) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 4342087))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4292939)) (.fork (leaf 52232104501263) (leaf 827006209981051255601953849358)))))) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 53332689952847) (leaf 4211023))) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 52232641372183) (leaf 53332287348809))) (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 53332287332425) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (leaf 70926889394269) (.fork (leaf 53332690034767) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 124802288115811))) (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))) (.fork (.fork (leaf 4334095) (leaf 67627817787491)) (.fork (leaf 68727329300565) (leaf 921101138131064978430174593076)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4301323) (leaf 137997098901619))) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4235779) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (.fork (leaf 92918464454791) (leaf 92918464454789)) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4489615) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 114909770817679) (.fork (leaf 114909770817673) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516339626117))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 4473237) (leaf 102814874558491)))) (.fork (.fork (leaf 120407060602907) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 103914654638235))) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 88521357615247)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127004935774343))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4571559) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4473257))) (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4571565) (leaf 105015105871919))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136902151184567) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 140200551833775) (leaf 141304358510783)))) (.fork (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124808194449539) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 132505178595533) (leaf 114912858316945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 119311441764563))) (.fork (leaf 136905641107669) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 121510733455565) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 4489693))) (.fork (leaf 140202699612367) (.fork (leaf 4563499) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 131407277777123) (leaf 128108608643239))) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4407783) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))) (.fork (.fork (leaf 4424169) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 140203907735783) (leaf 132507192058063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 132507192107241)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 4432411) (leaf 141304358969585)) (.fork (leaf 141304358969537) (leaf 141304358904001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11275427880) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10201751576) (leaf 11275493416)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 16644202616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12886237248))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 105564391079976) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 136351119769646))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 105565330604086) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 136351656640566)) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 136353267253326)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 2301963) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))) (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 2433171)) (.fork (leaf 2629779) (leaf 2891923)))))) (.fork (.fork (.fork (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))) (.fork (leaf 3678355) (.fork (leaf 4071571) (leaf 18321965080)))) (.fork (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 23690674200) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 26911899672) (.fork (leaf 28790947864) (leaf 29462036504))) (.fork (.fork (leaf 30133125144) (leaf 30938431512)) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 3285155))) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 23690805288))))) (.fork (.fork (.fork (leaf 26912030760) (.fork (leaf 30133256232) (leaf 30938562600))) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 19932807220)))))) (.fork (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 26912129076))) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 19932823606) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 26912145462)) (.fork (leaf 30133370934) (leaf 30938677302))))) (.fork (.fork (.fork (leaf 33354596406) (.fork (leaf 19932905536) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 30938759232)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))) (.fork (leaf 2891843) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18859262028))))) (.fork (.fork (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (leaf 22080487500) (.fork (leaf 23691100236) (leaf 25570148428)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (.fork (leaf 31609946188) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 19933020238)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 26912342094))) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 19933069396)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 30938923092) (leaf 33354842196))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 30938939478) (leaf 19933364344))))) (.fork (.fork (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22080847992))) (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28523298936) (leaf 28791734392)))) (.fork (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 29462823032))) (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 31073435768) (leaf 33355137144)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,43893531317140859200334999466348546,186104251986542214890497141950568992791,2795589178279578608743152335584827031729545696354209435676,42512821916204311943080085215842333,4536095224758256227553485590558,32886730854116157514563312765433374896712696565794,281815159094122286975633414628268478504,43567269502090665129625028923592748,186104251986542214742670987781759832122,196739373710084838569004015051107209275,3169205089899514502266808700988,34400878286054996355003299541553215,145237708864,281815159004971260743622292214492958788,147387617349,285803329829589708031888176537700601934,1484759985806680735895459857299617038740705919328587856,212692057929625910616795628322530791509,39674790119581311752153971198857308,3169281252668872079474821173342,25962752094399687139706233443356773,34401264525765547754731697400451237,2341300877964058310528334680080217579884726,43242750948432238402841872903016632,66265298808847388578039,40242836255903469238386607994999033,285803329997958015855437189731939979515,3149471794041146863022618120444,4199373111202938668743448072445,34401432955729768821830085427597567,285803329829594543882776625237187825923,297767842154862020708585894520412967174,25962722349988821341376621411569929,265862395022569459364472591800288678154,329669314667782341886507307093751009549,32454242362093741088905258800255248,2341300877963929563555027474510490168103185,69726694535405809225787254734206162165574698325280313282724018837116878532686900296060892122109612307,4912455596463784758257670164757,148459852054,334986145461866096401557601740264313112,37321971159045143031472553543995674,8511555309001610157299601079851146038933022599875200611099098504696819752252382383951758954500380,149533593885,36348603640774365979220955191316767,3961659608259324773984574607650,42594189297145527381072347183255844,34401314102605517420796239815282983,2994150965488978790862776632587399077809135606597195195526856177854032900133392680,4912455596463820795857493037353,329669314529129430118844100839923421483,44542568424457712653901311507501357,1285034502275586757944407777213740097474865,160191122265759653997735013575931203893,126832057669766504323584898142651030390787554676833632526233386210655670046457702035755324,38133366589275718217158620500136254,334986226591504507170974256626002563391,24016036850396227171037260188619073,32453915510860388584745727925981513,16714210981492461002214066117611851,51227060179006876563907649244209762012901771013451728196211084,40242687689799242288995239051301270,1137509385371621685994188157317080332076561649256305048,6253303244507675187566603638521998049556854660722368188825,4912454387537965143628763894172,4199313873395037688543783948703,33330803127183548864712159140297818331913601915120141935933565732993543427981774852513,305741993383089884747231710163694391715,11280364530980378038400388012060403033425221266563219853734,305741587804222453912633502745214980520,2911758290802529200292499755433,3941850149484205748954369036714,291120890849837897745372305292482318763,291121621541477460303176515840265359789,4476666848432088471460024291758,1383005856507937219655295756560047774142849795557298609,24502874109260193320881697697501619,1644360053834124834132871930343378427253172,987816540688065477514866987859479358607506060278567349,256314707251108159758799286,110356576607101797108096338200095887757124739273145,40242836263157024156072184019194300,8511555310991267486761194184524042015480531139511614139423583151527130901917521958064163835515329,24503042583951422942627205405413826,220046931581730594809975235,11419370053890726902435704295835675097947705800,289791419692923541869961864077247123915,7405832655303097847726643039886985252297947680081566765516,22068856212264766416218882123764173,33087969515655333054387980176611114301484479828089722102005240138224583686836377260495,32453915510862602248077773164024273,4199373112531194322840518398420,42837340469862738669863241236419033,42999599746691952033254819246707162,33877178753122035165908257801591933024406778838603556176285637973232610258195739742684,33391511530065602898178392324886053297746177128840521295972684870797884186894437618141,33270094724301495154786679730375819198982205469250860182122597551637605963574365557214,33512928335829711288651612468728759062312506324132377622279074102854968999225016619487,33877178753122035489449011576258168857307957606454653782513788929681013552700993212896,44461359499843887198057040104985057,45110396607160740651623352146137571,44623698062872319335597100512645604,45110475893359959425771834543509989,45434994447018386152554990564086246,138791064039,138789753320,138791850473,138792112618,138793161195,41944676733798531495709248820711916,139867361773,139867099630,42269195287456958222492404841288175,145237447152,145237971441,145238626802,145238757875,145239544308,32845135904127116596982293663591938605253000205357107055620612630558817356680472728053,32845135904127116920523047438258174438154178973208204661848763587007220651185726198262,43893452030941640426186517068976631,146312434168,44218049870799285927118155486925305,140937826810,140938351099,42593713841115384949275560861864444,42918232394773811676058716882440701,143087669758,143085310463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 153353692491402339454519837179713717077403107435590187323562740271247321270469128280347427525289613700960739084069531390686349829521025874250295088604517307162679975542575676960480489196473577158608642904024284102672573038229156862016603622891961596829533342625258853237560073941010440140344041360966582570571177475888888241959760066597724914762643725802684762220480774448557002536186720431822443379267621225540308341036274159814812004847481061327262358648292480574086956739987554929580192104833578460318000072391308344018497095372406439898446515839148702402361544353681294767015709896971904132258596999588300657611109990533854834758054295088701688554207953990346495572017895492430045157959680047949279432287873471109109591254295208940004178889441615775812079147081372668623888593828537450718265537780015635472600168465996627165712404834892439518675811734548868650332656291247162314663943709521636976291523749189757357575058586626241782144931994985519548792117915180106452765007091340280401822426622281146548415008010222913154229664658225559649362046067476768506717247349298058240489010138990153039066010476886160388426362269433399127027567837899003984325397041012172711193512235150935395904395209169457223606499554545959889879579508294464725795883517988667501086382552975629426075406846778592122604850938781328856752461101408730937770207368986754335894387138670078681726624263521544240736775826632401085099665278175682772547953833462219721426362750126045952424521572820696602429186814806697567186898029186234640750736788452110302140506277939210042531221646280420507593822914798389165948717888248245141846697744699915757865853878565125446322967052480075031911113546895447719003906993028493547107145554701363350115107469586886489240707829324694122462339220546147076526078369821443632657376307242206301242439301136774566766489348877563569598927818905403620579125042153483563825290003021475205994241653809462050819524551275455753518727990996732857801715954472943682109946278229714413706677341900246824476535734620712875076101580193812559959441211801778586071586374703136818670559578502827019146451041423516479780742029837356159097041740873635900346924693760348975745577373074358100805629100653352154785260844700138562789897149430248339887614404124694537460838361576271969500631323232028966302585617232446960294791345226939509017631284471298226875674557138235325842600064795087579097481362793710683670375810352851605541036709790228636840285536520504328700899793784957001162246631165358655406339332070064974797135816604490753235031926109789244747203536422362862635780590839157433420800142981784395183644867844479868412663822949761395260060347388581512119122313740107631674095797731117997329437275679919300458765308907528327610158522798762061442480426991948734405535687854535900000397906531458130193725378655513239090093043155198712417501422240401571417050036736790431621373173463673596289478211526403900408088183457488671683418280626171473859041512996984687038076680873469615980961571415841018504286338075927373420286352074884905822331895587639432281282965509713618436446833117754311560660207231612476730887648807890875241926659055206302014364792958978107231717350187923091252897135741980852365245002539354814779188079180667985326037367011162623027038787979107689750400416752951250511444481305397872068617996350672039719896170673333206652502101218498872160257229838674405991737401169593124861381441040777641361124385227568026435007261367179670475993426262582389640716490261427004544465361244321193382959909934)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [143086883328,143085048321,143086817794,43242988661935772078342186262139395,144159052292,147385389573,147384996358,147385913863,147384341000,148457951753,148461097482,44867086978116139380684467528077836,149531693581,149532217870,150606156304,150607008273,150605435410,150606221843,34059303961768197266306957355356637921904504479764694256402995386645632534933728039446,34059303961768197589847711130022873754805683247615791862631146343094035829438981509655,41945350216704183943947613135671832,45191149885203199064922868645237273,45515668438861625791706024665813530,45516064608692549449367529447625243,164843419934070030979772996301038031388,43893570936058114812846908625850909,34401264526974030852492955592593950,25963197756440607443559670334099999,40242836246231619887554211526119968,37159692081219635016118158491750945,37322020676646271670718814619046434,3169281252668908119266956415524,4437086614293784211702045217318,4437086614293820249297304687143,3763492480381300689683561189928,3624840776211147409582807519785,216680227991626147812073671582868935210,4912455596463784758257938600491,3307908778618033211142551573036,3307908780684086572792720855597,2753282622960706511864854680110,2733473164185317259833700913711,2931567749578026538715247284784,2931509719957967308410813944369,3248480404358026903089242706482,3248480404358026903088705835571,3684254645279851767947855532596,4714380351965818014969986159157,4575694797429831507103957062198,4575714142308998702820923478583,215350837716757361802056450171237143096,4575714142308998702820921643577,4199315081582879438439014732348,4199373110022220940639400628797,4912455596463820795851050586686,4912437462133768681051288769087,4120135278462438794664872776256,280485769175762097949789580204547707458,3882421773158037992859834126915,4833217761362263787724288037444,4437086614293820240499064181317,4437086614293820249297305211462,2931567749577900431328611144265,2931567749578026538715784155722,2931567748397308810611199840843,3248480404358026903089244672588,3248461060364195340917863092813,3248480403177309174984658391630,3248480404357900795702069695055,24014927634359034497631122274652752,34401432955729768767786889899151953,40242836263157023597555461481075283,4199373111055364716153771659861,15482428914766418984812609636554080858250433920511918032987473902667928472467981210198,2931530272877618485211369181783,8511555310991449700909020720573541759605559867486271499665087737545291625325424153441745400926808,181245115454917082018488752111769658049384592708185,168823957093254055133703095283208956804547094123098,2373932095302306522208932002361829561602653,10544766670267242386942714080437423178983288814222006817374,30830976061325863755319075576910432,69726661091341190408650223186817220453684731561479700891101876757448896074718442278282914806434796130,1211817838318160890524128315398943209755931274108754916500818678730568637816618868136105453835971559068262,265862395022569459364706811967606887017,33270094733349629482316779960341352524667251468013489677112889871462872617867990700651,8511596058175996116393230340782764698318437545789448351985161893130780242262056397290493076476524,372203474579307724337596985681841820270,40242836263157024156074383848739439,36348613544294975356125141701792369,25962752094399687247816819930993266,3961659608259324773984574411379,36348613544293942338457013966606966,36348613619248818930129712503493241,37240900967143111301280301044535930,25962752094399687139712835882324603,34059303961768197266306958761599075131121974989728443453910673339628970397354398487168,200727544564406592507241439458740343427,233962301564917945138945061923259388558,34238985495089327422093531833012881,37159860451945310204367207345001110,33573636738711764998577093284893195404461373279965408573597720237194244326053096362648,285803329859305104825625751834766807705,233962301564951795799655930503409701531,32453905642403350847595833979310751,265862476172013705378482625205320028832,751327671079381300143742187551609514912241527158018721,36348613619248819002193903611187875,36348613619248819020208301852234404,36348613619248819020188510105637541,4575714142308980684023291908775,2931567749430452586125570871978,2994150965488978790862776755187042347080244275264957367551590867353162674821567147,36348603708474949747400941826478766,36348613544294680244259755021210287,233962301564917944548577176378059788976,36348613544294532688325962169225906,40242836246231619437187652528804536,4199393671353677495840956224219,36348613611995264138558121526694620,36348613619257083251618719209001700,233962301257902770029004739477326795493,36348613619257083251634114519372624,4912455596463820727671933408095,80354749476168737627090410398808483717963058545137859859616612,36348613611995263976402144514282342,763342678270225428690227680112937458745542224753988485,11419337390107384065400202550384531895783003075,571203542291105694501898757185240978188220832668935908929685594448962924417837809714932888925697189450745,150202181473121110747799218126847691216054059441665576561565301771164058698501972232868863]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2911131129445809540035812886649546191452313812467921077966021845483982718624499519792185535306095915057299723862030836974240400874250002996499535398009616434672877765673642838651677493614017141874019490151772263573861514634807558885763182196133850260145111279822820769694224051700353976673737177386399474533269673257551524021622970592821921276763447148834298583115794631874017137369697042701277365256575202903408333243869945784333995797140844796338684098168870499591238229965868201310079092816586193283052050912464572472624409086719688069148421443226951658699963580734761632144834699639939895678533774999301221392860117738257113103287571551854936268134222636575447299933372731514280729212661377588158111235495961222979789709165610573921579113512131674921042700346712937763730674188306203546405082749848125546443961810886592153357652520956485649068809116468801472730425389584099815276007046164800589496024030469749694578024243998900820287389592991629076099530263892351221339453321985035625706556484008970713661049002869807414433332505992887356456773817057842295365043661605130278716704634967301572637851269578327870828374982690684696040487158863885226086269693962632640068103217687581663993379130983646907663003277226701246337681512233821566805056689137444263561589569613799155686457359057229416218897279935470836446461073235352320718350345026876143313813897109137632085064047756190423253305881091666712958689681970274517038914275664983419684203598438265219302909369866848214498001197589623450926110233721141170001017178153412298891935002250680264104209289170348891138462085437613563477577329177276144252222736064939714640874946855040984670460780119968882037879832372940316559411159575981990742825833390217368528098159842175504362816562033534560103667912129474922849659875484981855163201851712092152058368306499416477784265616390029997999464891488749701131859801816553584114164420338274152134217494857264374498901471459190573421763962355602304442140975772199478426010404237935111756620711785338252798590670625486919384048627334987246520641424673120020176541161109763960520457744674919230815173157891389901589321991561459789625725688000521553201640452659616358106150121531034420838526109443651839954906819615654097223419095675921475648122386292634771633060593326176518454978742792051357225419299522854067186108093907867765005160678712250513594249863589019740504457092920530003141687993920557527001886185657631417087936304453857412469593943958825851111637339033594062347489285480272823424242448697561057472533600812274503347198474090075682400470251109622279778863411355933249785541379997147812496099009586865257178170401928911605793698024364087905203617546263526292018133058445660533911645245774741943757055290644167725417994014203348221391575128161285626674641181548155312765763164372195481058111322371570137445570666906863549843265660126947410693857454721998355883918159266554515551334991074694416303571578421231344920416365004004244016674718298042066809756728653629723748376575257691846685994362087110484933249736484602329062958627717971733939259083514569250059536759074339702424306296820535607373906617917579746994856825901646209517817172873789124722280517246218149305990574088929500408264616108097417806484650149911324229377671738037200836259495580926423910731361616764290892039866270137775440216000535756112207654239881276208580041957159363814834046616795962542180873996577736113366660633137714283335742727016154546)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334986226591469448026535107444248155183,348928272010818129802198241841128772668,126832664879801548479835496328082231062833824534982245576886111760457828528944589532402754,40242836263157024156074383580238915,3248480404358008888690196354118,88431287059663199562113333663126607758584455468103,8511555309001610253645857766587079314682880903790639718766417485278233482060236235665787411928137,5358087406120805716087221326922,8438462950027488275032746026439760,1039013688018548460143413910876900127432902119120752931318284213947779745034609609429115901009,233962301535207383458027994200604152914,52093929536524157817942,32846217878075587519249317425938715443988986737762754180053030697291051970972353991767,19148843016445345784024781799429210,354245183993966258135752028319805183068,218001829662727834747198721987784578141,26449272401930184010181749831210078,289791500574969112473386972039515608159,34239015205649089571513020943799393,289791500535351403996074101564446774371,233962301564917944400877120798183134308,285803329829580036330057194135986017382,4437085413632196007489959269479,1229735796255583324209013034793523618270940973928247568971517318116496632966987124508676125082012628718699,10794834846150292915268020629002363708123714675,329669314667782341296247521126498342005,34401432955731096933360196986868854,5138008103360051267256813921989464843521793051116968302342489984340341180712987168468295716569074703318226039,36348613544293647100473243922863225,24016086405474498940258565040116859,4437078158896686718790319641731,1287202962679106736687261877917840783126101621098419332,5138008103360051267256813921989464843521793051116968302342489984340341186694513149511297476976709342549087368,1377018814961397298710094143134070100016189727008232585,196739779833647096794409754901029819532,24014927625896258540359344638301326,4437085412451604391172205089936,40242836263157024156127160406873233,334986226650931677965451300636611843219,40242836263157024156133766066607252,5138008103360051267256813921989464843521793051116968302342489984340341180048373170575837780081142376159089817,305741506674584039602324779197553579163,5138008103360051267256813921989464843521793051116968302342489984340341178053963140677752271306176578938049692,329669314667782341296247591502758712477,40242836263157023633650230003930270,4437086614293820233901189403807,354245183993957794326849152608494523553,289791906767859638938543304787067802789,4437085413632196022885269640358,40242836246230733993472114470327463,24014917721167018437698118224188584,37321971167507476194809173950993578,3049095516376232303599166139747339716334764,163707095806951563424863613256766459896982276576431,11280538133259982205459231384879482356524236259778277807280,13312135857841098865102753314243708523940918777007188136853481583228697970481686489376248510159150517737399975009670428851298329171214997133375673529,69726994908580746189397733212555502717275589813074906931500988646233911967349955686801372842036729018,34401432944848993723449451261203643,200727545634117359588183657859957331132,5138008103360051267256813921989464843521793051116968302342485599701532157350222295511978217685892567199225023,665273915421716429789536811981268147884536851763165836812841513898700398986603543629089391859732947506370,359053624936848659371365573,41468604950067456087241,4912455596463262281318677255372,196739779833645886687998519554443842766,42090562382725539981367819648937695998130528674750204332789674958560721693267096532299863419967883333992859145423,1000039293707990491622726405647396228896296683751149590036307386098054766783508706958462230208293322951652937156968477467171100002823839747773656,13070007970606138236865124198943010155658872549020031620313,334986226591490000061138881075369219294,233962301564951795799818071074105234656,2986071227425027344413183907807046577299339008249693240384345500333408274505285312777652533449930419961956065942016464099,36348603698803543262561294213354724,36348613544294975410161736666748134,28559851261621995177147189905331432,29695695911199014045085832713802986,13732644744760477662857886165045544297675492750495447061824,40242836246230734389795478748697921,110356576607101798486824804139141376371162039457094,9926833213547354015337638831880122534778269928763939856163566076195074687859357149995726119122273552997717323,30830530399281401352353118770599245,25962722349988821341376621411341646,3169277630613869768457377846608,4912447133983083493446827644242,26611551471292030678585444024489299,24015403025097441221909818387502421,354244615838900884223001227105633670486,571201081634028091895131311412249391940069806164918308374512017113621464151611815101226587080778847786327,285803573386873259675482277098955412824,28559851265248772599962280142050788,351586728002387962581041538487933834726,126832664879801548480253405121107871209363987678383682264805312331295333576504490867135992,25962128094038233131441306458691067,133425567228,297767842768886324823232579614715319805,33512928335829711288663133612272143321051368458550564822451943571300887621380118844927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 120361341962688208715326550915063393809221289810619232818301327859210070517646750187831597971710908001622383916547187204317383002796467434354610709598572204385297934010788936760982745033299141672336182343060583278318717109329391649904033035241285658285376666057652267004338860339680154911395085657797143458533268473876069055880841204055468416321888602522824095563631174209015218326911818958612730866946912349301950028857818476157682695505294774282096624893598615185832707755019568601980690982017542165220890993372316116542266842942527566680794614133862985754859307579118885018455022129989356277484799932863838348059306690356384292065285873264236213566276518807460131260618237487358288355626119604229863625548302992128380355554311556312712925597914415428007855141266908273356531241243130221584471870082080107738172874588978029165505838283488874829400692546560130081899534551937787814324652233892269092238168232444487092020097365241759819983115675987903713248428837394333880445416512594062751989782259027409876355980387677843322390830662497369136387506054083248663434801949579318260426403161015263334232962065274384264750712330617718317335404454172005817954834511405961413927237721972966623782910447231765720132171965369522656112253129764837705420143768337839006727391397360063872555587226793001258852981364981710776915697304810270149688536138082277204080540163072335844149812151804156579383933087769498984954471583285294161546805888587494701243693816533380310820695300469608955306581505557156400116161423898194777957940782461884607314903756390827521803430125100224675653864283885207610749817864452421023485915134845394738322847755486100682759420444448141913775008010609550488328578960673690649855079519918092605557821421481028037094561184026040624156053090745830628348938424749797734836116641971099114341977981786215087329002215898204666012142362561796617766402581348383829553593524461989511205075914061516602996821883523714576711584071826458916303296296230445799974135054302198292999062484586314861272787066213570280365083872214897213722920902783509731887131588350405986513144315635485671687310741460962900845964864468231330671209141782289182261007020895819817077989956260701217507788258714327109075611570023468683451202997439478943289685752422478773364996358862289989808383972701765548689925009426984823886325646160408251895835823396241554920203983091830600935252668193622485240560481091119099363451577878489699757706591926520384650201283093962833426948510977037205527141899569604189577278855474140234493514499260428416148666982488474254537090076306370079851498543334411455301331786942627076678766420089459560644478911680180808240538094059607874958687019687774962528666643161125114193293955783138663004391634848202761303298067515386403353953227228539217104069511711367363042565307608684246458000814058135308279254397950047961323966878611824110404507634044412720634315014175760861286219251198535700969068715667936098828957850290242634444027167135221929803641666269758858375057716644535438079495828823366659904542871155333969041613939015121661784455655872618578319297250880275768382695975119708078968243366793813243681802727903639854356194373038570761030253207802425430806839931560789103302514765980686568065038102010173137242313)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [274537908927116994876728398779658213445285866798568671548971831173308603345172590753125903,665273915421716429789536811981268147884536851763165836812841915328458824831447564907301859919952408057364,5138008103360051267256813921989464843521793051116968302342489618964931847322643619665510671382782862696748565,18057492967247358327075212297037840503920785156432117847075056378958982078843547401450558772909596,43833949928823906244127,265862476172035466043487901105787508258,4536115777825355249546074101283,37159692092101738334143883918808612,23853123972658047144816119916893733,4199325962653197797241613719078,4437086614293694133112160032295,4437086614293658086721343985193,24016086405474351366305971874010666,36672854840491326993900826643240491,5516497788721093635854842369584,5358101920905531593365101155891,24502874092334789106400322591856180,28559851261621995051026607250609717,28559851265248772509870494774728246,24015403025097441167866622859056695,1039008216430860626665754121897836830405625110326005825040740931756957778468287519266704889401,19983776343622017019636671540078572498660529722,88431287059663199561875624992787363496953995433532,364510647879031658253562488745977365392985718780480131882854675333668002258945961032428287774649709467996818965108286,147926982216572374331558632250847546301394433028333978969320285258219827219281398318378619432917702207,43893452080509369971880380652951107,25962445012733657300747364502115916,27098557094836157474879251874780750,126832664879801548479835496328082231092767570409194463331635283943314191380138213364569685,291121134763639718960558638954847082071,8511596058176178463958876731597072078810379398882066859174165839982095638370135232159471819134552,1039013190695334285150788492808571952416210789693967319115615136992032474899044085876352194138,8511596058176178463966116167128346964330623782096835038038275159864624214704824514942535699895899,8511596058176178463966115504021472411020570253170257478196518193477340274123053632440324432434780,126832664879810595068778494561493905887382742961352137006746917608764876572867307925247581,126832664879801548480320804987775747808850655216101231341489405192351685007707249892759134,8511596058176178463964305590463915581653130099009613656854082792373115202064786536582243036534368,8511596058176664153423966284782187632339198342006254437792201241832418035275868704048174336153185,8511596058176299903006674623068159685124340606563820719843263508957733215538530237653713013544548,16554942617639601275239136146868980384223605332422931886071795784569846055193938366600010591737445,109371047835208772397089034043498702196668273976769470068880533022492582855352662512628374429197506150,895967623866030263476953618861498922063449854370124555410406997663013246085927784879934295755608111027820,895967623866030263476953618861498922063449854370124540442437889719241373742488289038309565825538842531437,16554942617639601275249087361482155584060070935784739262082138843034390243696877926313891819787886,135618089923703613646759003318684421906656229073564657837118171260709634958448902952463336819008837231,69726994908583730068085542495320110100514444220438949031068289295144890286481360077488180128420828784,126832664879801548479835496328082231092767570409194463331635283943314191380138213364569713,126832664879801548480320804987775747808850655216101231341489405192351685007707249892759162,84326752191330156751732258596105163606612368553452842298898082961667670076246879781529684757842556016297502676608,24015403004543193477223899436586626,36348603698803543262541502466758275,69446386386875149786959509022657337486859277297175440127735950640612618212486636067103010576066587597888892802692,343611846874858987872655140025574594203,334986226650931673685770582966497187495,40242836263157024138059985339193063,18724988895084702548195325285623770160184064314951844575418319886433176182813106061545892310587126,19180029382980763326010922409612572752151484151,334986226591504511303081021705903937273,11062487347334487942603347811156493484757686010,5138008103360051267256813921989464843521793051116968302342489984340341180713230626723898510210282584616834812,4922357907851473458932661786366,73348596419514594498317,32845135913175251248053147668223707763839224971970834156839055906832487305479351342863,1211771632513100658657765671520743560520222198528983164325598720007230554628925947690616413828828779419409,571203542291117916717756764127997261908880133342757321775937247669057570464323474208437706757083597215506,571203542291117916717756853061749550350717415305753698370532724661027824207478557951211799084738088638227,571203542291117916717756853061750212918366707199877292107095503255471259513939886308321094687063573370644,1039013190695334285151230137174899880622007127401615331195495323873390323287143284667649726229,571203542291117916717756801186894234600711157440076008214912784990518129306967196631323459141981494679318,571203542291117916717756853061747010265417338453985231502311008376026039499109272635433258251269024356119,7339766774710519967293560479774780714566000095855273815073656534228917155642584618658812643185699471778486040,568904797281281227055072683313745791152424090440876193745091520987306837510635053217799512013602920980249564837680921,68845159485685048413898727113110554453897177847281669876700741358409555042070530590063173109934305455077178054426,571203542291113842645804184089578228166697631688658183950777153545006183321758951176645981015589110519579,68845159485685048514031267565808552510508894106733062761346721717452317378340650518527140281100884584228259469085,3683345480629484795899510170456034660830184273621442875404650686090893593549379365,18323802802218611000516916262370788892674029667385342219941582119167820821196895518735208078022440,153389502062560611267811912763337918169759605440892646575309825154600063472021225660347795247447054122,2373971310124390039708249346681830655825708,21073670943453692222138927746238393376454786664886776364006063677925298341911559002223759397035929799032907943720301425497904,170161873974571343774956152075113404215,18724304450996168367652821382243386694947112266090565179202306903737723534834518745946509639325497,951961515960355908024107184432408438334969420991340824947280038272704470975073804509000572828395111552828,1110983119115132067229100554791724038685936902327383689027455636797776629908381669105916600388280752641855,2991094064390740015298436863810,1350361405726991632593307064793224102287171,3248592836820578433420333684549,297767842709465203822978041957615834950,5138008103360051267256813921989464843521793051116968302342488888214113182535798515704671179356809961368819529,170161873905298689369787067662849414987,1110983119115132067228796990529852341440302408134455628590338007870289993137904769733909915362599381342028,289791500822561956476607513468725761869,47371563053654512605006,30173966177316739124468033541709600108619690801660415213899370567167823964523311044431,904041075565377921905630841241999991822377204750489424,1393966066407292553257101563064116034574161,388071239078751689385285460,35569520371000612755285,42090562382725539981367819648937695998130528674750204332789677955004587533425976460312482084608661190934372915032,16554938541577748472846568790262234736155280582578896235934736182608247786864709534195332092630876,344805887039287623527365178564097605616685290903553673894213041807397581073825599162879764101804546596040080820901726,4922357907851473454532463892321,69726994908583730068085542495430538042063093241034911969511468013207626883498683314746525166153602915,45110396656728470197317215730112356,16554942617639601275243659607299156387399591045862457016401516812503188342257528352063520891836261,2020866521188690003650238415564000745935702427357698712249699296675570481450491004532748818278,135618056532604915793123353401414829001575950040059154476898710362691407331017254127524852961233704807,4912454388718646845140989646696,40891873363216485354799449295820649,109371047835208772397089034043498702196668274123904009961113807196766240901278185764757260228091811690,1034831797881054128510283182767996019679577481706696148136392256429406764751047446755385760692910520637292,150108592543547174295565367966326895696743846639603552631011184189376519341315124097301282863816546157,10794834846150292915297037800674564365531322223,107069505615490646057029528997785546528875578533956164713027440,198362965889585742482740188051227141560874466074010708990295597315332406004065181897129267173197963037123051762055507587493358133122695272305,3683345480629592645560612383935502393934773946987584411707943585911352194898335602,45547617064568622492821135087411600102427533386743251182470810261811486637371488922900741521265014466243362658163,122075109095213683059414844439379422472692466278216502689978928967047701023377527704890408960972859987685001144460028369263756665954232276852,403908896333879344806541136297509169557378753964306902703809838117802431210917920629258061095144138350706286898812790,285804709508811731431063030512051754871,1676260544721728074391595157166590254937294052482652024,980554908393378670689491457915,216672439516622946709903086815627286397,1747759363501921314341154154637757568358271,571203542291113842645804132214722249849042081928856900058594435280053053114786261499648345470507031828354,571203542291117916717756845651057053869837943336437246331538382808228437001661561413960131182561180358532,310057066782068731327254759545638344359192162103012056377897442916508163559962447666437672178285435191796010605692137161288161157,68845159485685048514031267565808552501460097049767658142258912169437456398528784940786877402000488743319543846791,3683345480629484756404789079048490068529828854887424218251493746267645960774915976,1034831797881054124531515151446098918313646900244705331693382466423214755989558913701515275605992563382153,30173966177316739124468034947952037317837161311624164411407048520151161826943981492106,22554980399532217126999318346274699,348932491227475346269392866984326141837,1039013688018548460143413910876900127506467891393022103897837833544069391743557597993624835982,14318020388172696730525442357800960131483146131,627198254804693758210060293211604595156468878310176794719542189815055157143877394978700033127781111011282,8511596058176178463923593678975220452937861894684476009167526773361615215418048423303672055830484,1110983119115132067229100554791723928257995353678363090071361840365369390690638114379731717787893171853269,126832664879801548479835496328082231062833824534982245577940826795797133793957554822420438,153389468630717712806779018278586621210108220821092807101925332502720643015435106764903807030264240088,42090562382725539981367819648937695998130528674750204332789677951716075001403446130737326215438986851743554443226,1039008216430727222416499441045639188836699062573674577308315445300734141923685380952715335644,5138008103360051267256813921989464843521793051116968302342485599701581158011058999788444696422720859784976352,42090562382725539981367819648937695998130528674750204332789674958560721747714269649590777931421080272986001479649,8511596058176724861826849774284534184626027124119971813822647023665393360375184514928262913300451,334986145461862468295627003542128826342,358114513601182223973640895850166534932385558912337326382235180898374198448007126778148188497607296970168284627790988810859419627,34400779250852296318503275804760044,13070103765463135331502226614322835946057890073998031689710,15320075112497217923835755538035663012299051933584649827099209341271060846871622869347413813270511,135618056532608894925427313817349112303267366616461360157698642571110921811089091536401345075789010928,1110983392654980006973685586352764337959535145877321176374083982171694799643327925666941749037889050744819,362783066937916750142330294725055564244046702543909763993193697679027880761335,252563705030939839641123597313348868088,1269252068551100783196012873197446002658504953189996537,5449923915134700992835885563750548667470125889643854535170800970370734700331027212885547269694892581796812799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1147790892091979256936729165280851217882769264717978554578707623163060876685289533492392880875386287551041487224794574774638384443535287948102730248999217481795106925370585170164958643954689807199096650308797055154008656931003348717167216617934274152635216687736268674354980150254107019651469528461941340114743452685035637971549959641723048980693059179006652485917093811828783154047348722569966880528237212024770376568671664067960291622237426813716139584613504908552081858889932136421692203234369175323823858081418472620677692191716783030980613288993863887811154592941983531719186827078500915506256088447487569243007373973598735192300871087495626040367411218104304745311009496048058421281731771474565780647381874654722719350923909554460034649654424405855952606626356493775156099896856040788754901896975274873090509350255215891340365732459950599285089340363591516655611829049883762985112095476144084129634328244783858910655623331575240010881698112965853884566738820132404810729633854845237886842984225675063887080407986108924181361411902973351839674007654889829336420133250240952566265615768151244815639977758043535339936393364612797655934108138036789521990931967800277238304037268804090614992111353069496582126761736218977686962814385498702051857488593247333726138197625637076432220970612881270154193734995826189904191077864769751817235423645636204737631009484550188458400071521537813505532327760795496709167813103512518446104093686498286906403037059362372111377914922588325083481467316480945033136558989545740956590069220126876688996714744411126207496011855413698991297727108979699926585938902249525531461582230665594595217764851122887611779551636859039915443096892726732385627121424924104946672364783893231672738313901810066721438180423565096444650024487600931888912722454407501290480093526653882466285720054179818173166956483874032796006396581818023778759601428008073996004984762117837878660639306809158888881586183837770833503669715107489412921268795488840227490671454870403129459764935704457213542348967401992399702730463871341581910313028656660972770001673026407769370689062673088866611293488929152940819177687292062904634864653996836066798019979735542346083082978641492179749578712822500716971696905828279527498638554246368065201271050717237121489484658608795331349583933134957777054497507530195077759726039670954271198866230949500262151121081706644351325029300385518463895841506409201951969089203183446153981895361004207284189491927550565759757779100588845367088129859427593495980880847501251718601220621526497673933919819479773177325073225121425438310058669994308707536883748880720614555894713656128883359463620888932039333920910126997400290781938376101414906979833488199820766058084788556517668458243515743800325312621732291852672779131567950022551564029682259995453931727894727685599207316561456641018703250689111596209027133639677891626989270168426449988338470995276427018921854669681097841325291127781054959068630433913715492449086340357641428401040130565854567444706754957588596096276432758856430943517688791400555588080599130085380299524319404114582170792106116697144798529361496597319511115556448473776053559310651995055343359029184877450573614592983493819401287590960131267296163562051363562708216033035154452687010567706700306518997737453068754264674277561037985792899796896062948382386778428369802410090909357209867886384706286639763482502245285055698849253609068548360031850693437115086447067448822459616636020072831796029433792099103161920227732602777471696425239649512675236489179469898883080894254761972549208579476984059772654926212456931465013049788448914339147340253559088658159289102811471680503604023304390977521388949501943342357996904196397280935676296193741185750351866463467502733433901014959084937184036786)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [16554938541577748472846567244028413535064636439041579950097858157497103720895256025459973469346004,153399014568355070129035239017474131783757875779012051154524317129631608398739347359582999171288176872,529502791084886747842493257797548340601426607660286333366668544888414510614705781194743833817258049175711725941528941,42090562382725539981367819648937695998130528674750204332789677955004587533425976460312467576760920023639680719214,4679299418448537588327354472776467558297398313112249714987822897765702961232634782281274425809576812823550319,571203542291081248575116512790096137487475380018585191246359965093757041715182455030358389056981780502896,4679299418448537588327354472776467558297398313112249886690180834048035905000835739977203849700029877348047217,4679299418448537588327354472776467558297398313112249714987822897765719297444865277791889661552751920564771186,4679299418448537588327354472776467558297398313112249886690180834048052241213147365126233692124900774094412147,571203542291081248575116512790096137487475380018585191246359965093756377101184562570798587646167912388980,4679299418448537588327354472776467558297398313112249714987822897721101470170959538103325872971545197215324533,4679299418448537588327354472776467558297398313112249714987822897765702961232634782281273097607974707911563638,4679299418448537588327354472776467558297398313112249886690180834048052241213066235487817757241602880982587767,42090562382725539981367819648937695998130528674750204332961344395075872596762876846324916964239790535510054771064,571203542291081248575116512790096137487475380018585191246359965093763023241163487151491308298969536371065,3046561925523937918859731130089228641969128335855508593786791154562409529958791407144348085141321463846027438371847117178,5376638963953921841557064412003189164139290456151417746342588645178247785603701359023257171011524831121225624538205755771,4679299418448537588327354472776467558297398313112249886690180834048057685731018100141647777917017577473808764,571203542291081248575116512790096137487475380018585191246359965093756377101204374449196503569531601525118,297767274722768139061941833841035876735,9101173711791161894743776230670134539945179618719994794737796109107640080939768652930437300146464724931942784,135618056532608894925390257629504652159574331861803436782161211846330127944078035723217770482612935041,233962301535207383162880075824964311429,289791906470754029510015992413751482758,34400779250852296318503267751664007,1595389806252153703421801825166832420255186735115377044,44285042350819915788858678555304634306469506408979494376532779409543174552,1747805223165612392653747998189517231200665,34888101789465955160890588653885850,35537247895951966520913191889475996,5138008103360051267256813921989464843521793051116968302342488888214113182535798515715552249693176564065343901,3046561925523937918859731130089228641969128335855287710938808667026052881239874120309951498048866228585046788411985336734,5376638963953921841557064412003189164139290456151417746342588645178247785603835190719031875007015260745940900284530268575,43715150586081814449907335919209782096238471546916177536893942980758569146485244968035667541211828243428745682087996878330272,14901746715724326545338726127853933407311092074977600426022818477422815066330264612413380000118757322715454241267093306668773788847544737,5120215518397971807012783364514,1247607548387945524534472101380334694973561632159862625479382906369640001048917202693633972786326352796067,265862475864986437616253342092771203512,34401432955731096933360189470579129,40891873363220617461566728757320122,25962752094399687247799226938988989,37159741609703309695206128017840576,223313615651031287477727546836907918805576349040105680580667847855468123170899083684583928,48253138119924078371349816734912916357964319683085635673697275899991750269640246880618373870594605252665814391289,38332820835931787055612873563287046980544193664482806551010105375685885272078239541789415275087776720537511893499,217314880696609594385674550561650565617253988678409140924359264690349638610155556259303363812869759098073928938026155924265212415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2054383663079395248418806744645835711747929656513283732560015500675655361746281280157989462591366271535590910760563258242693880594189866687139285417628261887292969938579101392384171140939565325854644863897787676455584418980896937916523689053634528886290034937707584396071199037106617542789586282285478889945977143681653235991767288124462008842997616067082161937573197777965989147911533621931137682755581411034765395031908300156748207329336863613981590340594773728817690276584816073714058447211879629318295585963560233146886478547892399956122287308450763891942430711047765425890476437750515751722541053202086975753013692340861478554926183359591875263567774888666462210310262541832687386546619046265508425194728247877828564707057118092715434413296846787651480397503474064419633282891939053326148106566983050809441542309338593054152636464892546745485281848389943314467218187545365424846078766002440291553552077237426142212505294862835258145979345486733646305437542564800844385032156915675921408524678726166161357508832942398050840557916393252061389152744970920560455306423914781052127005016737605882462351091622221358591268792798087687571860016408645563591673728907852248729763501060814643409797997892391695205770628367738680285393796986776626685124439177957509087860871357201371001629818915979603140887074159638942531843784694208030588254337989713641632875972196419836538114566837098458188256965272269403571828326994557977125793231361585480055476844337251998009208314575194483111584642070775996018731424909951014401921576466611681658755490972698769454946829183845225940005978991088866603653442530524284319859535170922763921079466934984978428561739641029594442718446533891461052085713712985413543138529460233415171909048450350731008219625874486001092693187386245256040583193091016267766340235279572085054285419098714708461431499954039860270267031959880428195990057380833659190437038000214962727313949389687864795069011284505365797943212037667557531255603597439386767410362989523171408853637032901879838650061664278049035377195896749502245999716244238218331530464828860867346048878240257246984190444292384282757329929415627121236867043738884616980570160219371874439922724216761691194470670102086056742005403013200237158845508027568789487497631255824342948573850554739117384847760311411316249741338433681730341362219684229033143680119535806384397167002731444522900848718871543263768336423556904782300260003824421846531696339706471040279722221666206524427607552983311660963180586408675510659239964202500679631130738007807254313931797307442618290243476512703594210502366541473160393536797980672431065844722644032012335315558171242925119856434043793874028994097067885578084194364165812009941114911223029435679186439519496103675284765368816882054320470381314144257366873605432661472371369338172896735185021463386096732588338205789507676436352467807478187079104145224844640267103955392538626265631933341093341072895414407501657423981618978386698480427591437112168530168936350956792151450101720166645044966344822845821685212)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5890275649404794723065163175648549360103066367564164510928418027533023891874347543510037737635737363166632453,29694695652020051259087867949292038,388075961733464935182211594,27106532933683855757714434410292302371224994092495328795660981074013584528940946209870105829021012037495190590529778409904656,153391671424393968927870527349915500150032804372875228230937098558194113641521865540097888975255411222,1039013190695334285152002741816894065276693084562062043629112602514867544389121791176936102424,573444380992426457156681826723501258434914875095152059640921396052891856402999265048498293057001351125538,4697656369089957537027537524467047453451842753997132794425027785561449654669084771597366527817751126259898915,571203542558136666567633758111546410277648751336248072662933376008071327318667063565261214547457117100580,571203542558136666567633758115165796530308583195370592963753781817646619648437261201037420110683996002853,573444380992426457156681826717168878581715674343305446017094411055916014192254122068593563232125606533670,4697656369089957537027537524496692942946723251776000321860276236206983835124845582317470702384364664924510759,573444380992426457156681826720787712667686424730929156064230805017062234203104626084651546774087439325736,4697656369090224592445528827336782887394979188518294770141239829114018217780487696594969768079560065297783337,69726994941178792305619355237894596336198843369195321492616681910949846817847418960414244365783898666,573444380992426457156681826715358743682948988036950262665034231176018619362428841612123023697366954908203,8511596058176178463940782671770429148542565829992135645236397648102053060417888235129194030406188,69726994941178792305619355238888528689976686006505310337829834634994827421273222246075091164841744941,522115065303202436682558615470910040946240640583280483592195340419063639600026139468496196302067948182096882830514734,69726994908579253976602896170603152231736882030203552880461906925371599365168762434884631066033887791,69726994908579253976602896169609273776460814448997474821264328867342409471256237977132208250664622640,571203542558136666567633758116975047884180337188892754233965993147951271591817402814089849600928691362353,3032734707991435641814544391611203216480819,11231324672941383585605293742003649803907127244287830923828,48253138119924078771859633550519394112959282307834029703826470667959128950426529442276172778755583020182953630391,205443057468154210105110252613326866391603510677958637358828753725717420799180625749805659198522159621430260176021568107910500190790936009476,620629850731332971671933117628759801585309739825359726017972906871924354536695302536931962593505377774287714540165934,10714348990231509966297679766194063133471470445249392502587523384878019738225023212471609370712958,14583754773844998611435945834501396965045651309474311644634551913130030912571487834110176173882710379213612662163412939914420696257764351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16870415676422013181452275533707255356411809293752698196940082984462836176009434219538828287021379960144302530706384870872672905630693312476254022596631081246250011544056872986521000056817236075486671097184360300191557311099984631519990304074618398581485922316060885635014057215837046076079088111630506196108864447894443010588655411972639766616277819849705396213446919233357206532702632937217074022197836923462800492459470278569521199557507190607017222413001268246454775362366737083286123585304838023951542631336484738481739352137760622098047858146710083516634484251491219878495845134272174620130789675593690645086998981525384913454184122829409642292167753783466604024007837570876681525626917430748073095850684208961468796417155498608500004174522906538730424840843230397397762440048456034224245393825979671504279336165430623825061306915573457114467101522658105438075575166313098275144466119237804567456893871717622696240099809479388396078382179247137549817783717088345602833513009993224745480998306504715525608484957692064152224479900042879464221621088976369740579235324184127727902970934333420889243374540165905772069683963811662578427347913711558634069155234177952456318666495477268885968375903467350802992753820857322708678212432437690963570945706462878874848949197148161621055554306006752269802802961976447561378895938481323397645854940456821708425561597085140214267424995956610477407108066198896505026466719301381070251715815809608296950351615649871465007271218454964551476700237077654390770618446410221845067562420671480645531599516189178623893763654672526365236369421190531224481072107939884334735603986217049337550035632120176811776056164221170740812797131807860318027928751604977693204722217442959662058507453930779127761458677819910114098178258595935015040079656787423033770272278366397212043650284980866551892759026445852913901781676480521452294654778579155045306798702694594098567400704268437636035567484128459171068195897445943818334643939084015930402273050880629901146111787689097260193267553064314699944185124794266363677184906779701941383371263938508648666788657733493600743320715408237741395609591469332377698869562635085241861731716732653942190798611151469759208952393540973013451847931334421448232451119298914578083026538243413973548653886702993481708919716984580036774584593571962952069276334385801531944048300921321476578726368410784940623166002639722077433398552724524393948991061833910814534853231555045337995046342509559542157887167239850465879319794867869636663281892201329746060727120519602398314139349084837797458374460633945697097864702269204062960711084696998163264714260610802024308675638450799121949334345432617724589665227404021696496171020345336761200989143752564053104097701197685792394943051275900751851541363464448076237791293047662892527318175798754239957338175453868368751546140672955268007280509264)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1256646918499809713263842654697333077585725419654643733824620955809473863716146781350863732157345902795937,10714348990231509966297677557392579474441056604635677123832299408139885152732884961664085629443488,10714348990231509966297677557392579474441056604635677123832299408139885168449953958601357552360952,26527453311609280376292528800369033155270977039442696773485967438805369865351939019453166591965779306516323187814343706254847]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 49756440684183829357965485357623524958581902406205935629835162283058980983066372822670492540571885591425558471053994552305461877838186723208316268359273873808859373094804875970425016619090609601295679612626564473831465207381546121721336713379653832232034782732710611036015028688860812929728468349169423784050349023397014063767847747995516595854779872356406296960598487585657315900499974364037116812267292875564364371662375765570966208313988050228371099405399682876386189695090604747026886889183572003282552607081556688366128670771632132161971680374423735246178056387790517025972782222181055997378195533938852580122269823161312263892507951999769107745987755497018842090714553991088881786069654226403394510390837097531903331528418430424530958929407781672607961573147115359319374499905088576907878516860286877429225730991968992988802394885251928789700974400405835915711920991124111864067527669878076833779929563865902716937978009508335593927056822673033418920291633020219630420584887487931749984202252810503243454596353701900476064893894252191551158287446246312211863133379412680417801120012840509963498804628896195547800826982231428734911044923505391501571637931892335789068694524166664140091725414028280199755997167518758206040873688647937592567082653816260378123699597082746256685976359112119363842300905854581272507486127073501204062565540419473608652335366523513514288244884528888980675270368948231181622484400329846918765683960921161172573094410056543376209695736938261719684668952863976635877300646504735073759686940893416646969235739897833104677031882695928457891927201460738200500099841519311904492975527792805274184497436938799578097736152788827517989260242233768096501441135463908749126526041661073542791212045308002864220857314059200784822349690227245634381030553577556777955094142855241212661024838685784483775089177068878535185236456800246888143997712590109883472208048789369776434169266618875884673519471988163483942074110588245080981254782415282167111675682060026215515917549761515520497858299041407512841591642655515000054232892818925229892203441147667813918280359852787561457979718877528078941723120278138811306127028199992201705834174350146672765009355768498975384554869266124607138009109679905879732451263963954980434318369165069319213073270283932667975803627630156487223297694629322044074035225818830360938681344302675287973748491083635988761890265307103809404130536159304196796436939390233521740674863169574980949436554392795793064444266686118279566029244774423419299850660510434246561405339683709289798206764409638412726840604991423365378186157975675258624884645903209863595691860595431494875427743107181949896514904603026485938979149108633681432956532392215444536099276817585064482082499749357380652306889130388900025493014754720796672198293962519372894172)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4679299418448837973751864079610513762238143437992404305300650737814892839240717936968790160199572343608155865,4679299418448537588327354472776467558297398313112249714987822897765719297444865277791888333225027035853856474,147921341818767145885585779996892774131624188437152937740903136130888573020913701210403929177493774047,571203542558136666567633758108832643614090701655028726657886049600167551270809667571771310022659233914662,40242836255903469112285819234066220,233962301564951795799764034488533229357,34400779250852296318503270167584631,285804709201802601688288722337874255737,4679299418448537588327354472776467558297438756323862721383734485625502958042583445302086120831237537612799929,4679299418448537588327354472776467558297398313112249886696174818307314091661881735158531257027156876227354554,4679299418448537588327354472776467558297398313112249886696174818307314091661881715351490628461072477841366971,4714346501600092891179363770300,4679299418448537588327354472776467558297398313112249886696174818307314091661881735177875103482938037821874109,4679299418448537588327354472776467558297398313112249886696174818307292311596313392697211343085398887239884734,9486481479277226853270930339482221683272080270580029312954948022903138324002258607951226992978383471422578623,9559873434988909141642476608131888465377570350233414308914550865763519856037090121809467586677907493392326592,4679299418448537588327354472776467558297398313112249886696174818307308647144010980336075214467353569549983681,9780049302123956006757115414080888811694040589193569296793359394344664452141584663384190400938271672547516354,4679299418448537588327354472776467558297438756323862721383734485625502958042096627849052086414324407367475139,69726994908579253976454652440197282408139084474924948276438378762856096293387548844656370288661995460,571203542291081248575116512790096137487475380018585176280583198825317141160018686901188797976481978490821,38332820835930419923577687840984822237572286981015551071815064111208141645896957142455405715324977833052226035654,4679299418448537588327354472776467558297398313112249764090537564776998023041572503196115964014630718811512775,2572472060214820864114265446755104061605414297177943131360332287258577253085072900645307379694289736336132616332528164808,314022468287962158538549420336153029111205413159521135327893293332751501914100813475603388225034743761083053534977993,126832057669785506433075934861705832739311991847008116558525765265608342746915440218775498,4679299418448537588327354472776467558297438756323862721383734485625502958042583405683169160330533833548079051,109644454175806648887635614011212214271592615487118035137623329336922429125220742776852307215462277069,573444380992426457156681826717168878554726107991349576509602986416263971040792145357926924741214747074516,7358114763638440490496089763002639678028634459506883488342239075391311951032835904053174752186806217107152895]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 143062484815180547032290119958687967481133420976370372216762874094570033934651524221015435572035437502099411866787729481433652422159216425249652875106350618285672809046818900767962522729423545329442481778404959446552792771319593411588181689571600236316898534226390616925848921248674111899195208074038273486033101323236503946315796865576252804838999366811183431167892408918972348036907176398763253292063812018107361974047680059222372367373034418618597330111913280296611185928282999080208730646769549024945106628584931419606323405827704304088133329988694488583818747377136313036505397292672848545553946470007933206293463225671131573903037875717311782388950878822601336715671822285235088771180833832402908703001987801231330230372055150506915241521560756091630078746230290151638732376341453671276142671230616640193613877725394250151311275943921476884148842225929111747603017805815780391137032697858692656541838062283409824975761866714482962135133824715114654579305324659929290221032385614474312721187264497280121211208668289566678345066615463318059527212923534455180796295993113891300358219692260110196150135762912377838617214814606967336089106261327886749160423579142484003834698427501511473775520968346446306644508584260331948165582782026496997184745107623541509320782225760332822519533732228601383269503094754316492020401850901336193050169600140908905262677850523968885063809842615124324577041688148081568727367622402617246257615584678543468651182210679292852455270245261199389849297622176514680670041444894450505103719860749378055094852863169666095408740940706296240724165983372525152160484757884236846322402072272173944566645243622723567081236730534602372127146849529604451791620344634793857421294424515774784249166564656454394333466342664929198285805689446897257207991603047695136730712542244964631416834577590672962449688599213796794054055410806773007431978945767779929611529252346549602285541120709015656600680358739081416841860934717113425520277908367650167433295150554289513693311058993843127318832261646736707982393424645206629966990848909030120072865303233471115509608501418532988048351863227834220987306111796154533353162585560003661057149999865012809269039521872893585306903710147075071113976589177497043062541905582894448897912275344232460630484289191484165592583853447684863566360875640914493203828850934457612279001825755163782638318814411695471216746611468164561295221973624042237257902440439272436927416824639304554431359862012362201384358717091226995270256652584201851532499925569243636185754751815566163573210538971271803083338637486024798683259515948469134400440482907854237152900863977320606855149958414687853000158831869478511328946752848804645323967176653523315083301687198674559026280227818012888202272015831589721869637662731735049942984135997062655977463377218301044936543221905860248100864926536021497946205359145295825129242961733028531261376890970520902614249446224501188820186979357674286214151108133637385098216534612463572223980)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69726994941178792305619355237894569354860616973379848277586995518073616615927430166605225038641733634,8511596058176178463952541701203664723872216672247087021499142028270133801495072461111192711176239,8511596062155614295119547991217681649528228001875546350719494321115175344658400432393520431603958,571203542558136666567633669174175397948609554918222043382789358912889722857056292401449537071453367804152,8544987156874335663865233858162655663270167829486952302373471110024681715007890951869327814533374,8544987156874335745385583969293892723596390569412976579103806051570673931088764127984348003672320,70000534789114557758384024714422310991661942255507691277464889693892406001511649696040958138995810561,571203542558136671043968096619571886624988490233543134969786621079026345673228141266703936616242434121986,573444380992426461135450072958228315022970089258078472676599474164413353998538448805526255485826059313411,1039013190695371341334877486265222534314236650208883659965508675818436814489668853857874190597,4697656369090224592446523656164567036782049171591353610234191042032751265231480517387780578536509954186125576,38619926541107960964539155363045664,314022468287962158538549367356307561603144132314530907986283904494258540969390771157058797856631668611231617200005416,1039013190695334285147585624154948104452734840810204747340874824520585516253164779417370730839,210377886208024209373012325,571203542524761869131369538071410097928714117867297810135942510665444116112093329209453554843009283105164,21073691125901105888736352440107144608589938034626276613465031607360432320218651472232410332617443761437009386514577650459056,38332820851612461108183898716219156869494964745334181151620797467151661762314752631438417795993774097961108742588,169496691663153560267213718483648324030,403611731588390484522342708279865104467242931929363414802546755297638959053799110436449143179754277166686487665185221713268488965695310169432488196551311468978487009734,163017752725104145302335617212771969093106344841018583929767079455388234653314235746416764148779705029304481169467664843725458089807729238490,579467788532209114142395214068606823994533358721934455280977469965623269741955236054400104405608827938169999493924191323260452234112518152502566881528383806793770480703418150079775791893859228483533584572927]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1253327060170192037196170860742582868820947945423678484228877201506975716636877146402713811430164297478108225434201868519256512778884205687658944092534867314379922256992806468607007106520401226312524668223806399903515739212117447540246270629501830636280543505479294998741006511705633423726165461372943976679023018789109041740199802900328013302003569639474609777280507123323689518489374807161359342994812655887070145171881973745070656556242954895301531370754194642920876282858937599896499540498529001506541609615750873203612619174851555582944744717378179471840098889379309435560823582266655373221385973285231071018341140690721968267695767991522481583613299867418809483949323316509309072233201627619571783752913230731338193992523675230040057224159012069272780730420522507723223856973777072906091929129610609111145309148705807750141032377506521391492346011877734358603645139309660981691653527886463297089188279706402529553817141108034956338959599836486332829155907608322275264263585703785420080525815103174943506633613888297952573010828196133061014188074067014680069821787001740333824099177298853198522879204120277297575047804094221025389670659453704168283779386788006605648991179632862848637174432963853591116833154529871861029584558220612493668839826807759548004580036381083584009370953194952418386725131742946027975983295261841554149847406726835439806075469302077406968924885931431502250480713792322801312295354174408028290574288117091953309454881614839068553080982499077004950755230901154677030702350911552993471284778203944310463407331386979525729586906103155732875437318242034230048240062942148584610417463779847352330438314761583771512704630296615405257390853806859346681214556685053072360005610243689363411409736101532399974600227042445728930749216718918418262952328500130430142737163308579103855531824332478617614142795281031809359569486203104398163829021646242925567598411661040133494155935116186462720044846383929361215748041179309709080612727038798405971826538740869884740286124710546826206062737122128169630578361874908321219967833462377829895429035828578963259846306842895627171709462642964048040913448200705210168064758993429062896966769302901554688591477559894560035438017030682148243997872068447979586427158333123280613815970849877966412329948076986425577864460212330913167856794340042141381391945387978930869078616463822341894639689705373013699873192221398600005805354146260585757578156332940209004394303377379006376339221188323734484840087407680037686237250168146677587529879685293388368629363478755972271777223127498382693945503415226391940332379527293725013546454246208194564285594577382179314848600773587936945698160991423764200573491583845505642367320619762625182037557660514924587662871698375231217544857173516801468835269518298181413263461137299855499798433976089686682868276656227425244553811217998777983923692448006073712283725682154601428543037059865233551969124880993116940817380472096544214867209173747855203076193991152610201189443314006089157738293)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [126832664879801548479835496328082231062833824534982246907817859688029860151330927143920286]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 159 s9 8704 (Replay.Compact.unpack 159 8704 1672801604695913829864077873174160963355217209689659042696250109305343365703543413542471553462587729574845508657729611442061866333567565845533334731207738358483569542379533208896101387701824658337068918684836227071171104715809299332525877564124385099459432158600798436406988925484820202164437781583168996470460724567705835708031310405775360519916936588336469588706844596986369445480888481381126114146727560127922422785824835087991005659578740418809803368435134393498017644677991766024429406195045744821071656439667844403446973759666942968563913835192729750569575076034611885999134487967734968999817694401524457054373182323014944152534183095244036754701155387090313514857150496921909134375409635855728562974045988117928212823489364597373577515932488888875158291604815303717294223521142540219429158137701028214220949154576350667371308430102828365644077)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022505542911203219285209687102633511758744869937610760 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8862
  rw [show get s10 8862 = 61518081344093305591787022505542911203219285209687102633511758744869937610760 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022505542911203219285209687102633511758744869937610760)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022505542911203219285209687102633511758744869937610760 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022505542911203219285209687102633511758744869937610760 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=52 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b26,b36,b38,b48,b49,b60,b61,b62,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = false := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b26 b36 b38 b48 b49 b60 b61 b62 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
