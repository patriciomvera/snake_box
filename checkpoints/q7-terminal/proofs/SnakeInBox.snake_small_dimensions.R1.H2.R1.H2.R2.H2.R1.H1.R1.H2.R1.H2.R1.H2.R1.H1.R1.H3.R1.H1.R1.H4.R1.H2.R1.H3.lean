import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 14844413698051)))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4325655) (leaf 31337759301641))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4276505)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4374813) (leaf 34636696870927)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 29140078338053)) (.fork (leaf 95111044505643) (.fork (leaf 95111849812011) (leaf 95110776053773)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605713) (leaf 99513654485013)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 65424633258007)) (.fork (leaf 65425170161687) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412128261) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 4260167) (leaf 58829174317131)) (.fork (leaf 44535523156043) (.fork (leaf 822053845287203943693542785036) (leaf 822053844696854088489839919116)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4211027) (leaf 4243795)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391251) (leaf 117105840857173)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4325717))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 65426781003799) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4276567) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 891386950115555052973120356392) (leaf 4227433))) (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4358505) (.fork (leaf 68726792478765) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 69826438324303))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428660183123) (.fork (leaf 67627683438643) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393833)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 107211310260227))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 114912455172233))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190736521) (leaf 88520417992845))) (.fork (.fork (leaf 114908697059469) (leaf 79724190703633)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4440469) (leaf 4522389))))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 86322065858587)) (.fork (leaf 120407060602907) (leaf 87421577486363))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 88521223397525) (leaf 103914654638235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4571565))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971407)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 131403384938639) (leaf 96218475782191)) (.fork (leaf 131403384938543) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 101717107974323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 105015642841255)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (.fork (leaf 102816351084699) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744825) (leaf 141300197744801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557171361) (leaf 141300197728417)) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 119311441666247)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4538827))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 131405532717199) (.fork (leaf 132507191877839) (leaf 114912858317001)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1163730740281207899548793618518)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)) (.fork (leaf 4538841) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060)) (.fork (leaf 4440541) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (leaf 129207986053219) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 129207851638955))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4489711)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555247) (leaf 132507192107217)) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)) (.fork (leaf 4440565) (.fork (leaf 135805995245751) (leaf 4497955)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 4424193) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 4588033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13691543628))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 131953475846196)))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13691805772))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16912449603) (leaf 16913031292)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 131954818023496))) (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 2891915)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 23690608656) (leaf 25301221392)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25703874576) (leaf 28522446864)) (.fork (leaf 28925100048) (leaf 29327753232))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 2302099)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2891923)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3530899)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3743891) (leaf 3842195))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 20737884184))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 23690674200) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 26106593304) (.fork (leaf 26911899672) (leaf 28522512408)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 1 1 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (leaf 30938431512))) (.fork (.fork (leaf 33354350616) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3088419) (leaf 3285155)))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3530915) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 47 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 23690854446) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 25301516340) (leaf 26912129076))) (.fork (.fork (leaf 28522741812) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 33354580020))))) (.fork (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 25301532726) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 33354596406)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159902774) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 21543518272))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 25704267840))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2744387))) (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22483107912)) (.fork (leaf 23691067464) (.fork (leaf 25301680200) (leaf 25570115656))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 29462429768))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 21543616588)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 38 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691100236) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 26912325708))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 34160083020) (leaf 18322456660)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 23691165780)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 28523020374)) (.fork (leaf 30938939478) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 22483435632) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 25704661104) (leaf 26912620656)))) (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 32549765232) (leaf 33355071600))) (.fork (.fork (leaf 34160377968) (leaf 18859655292)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 25302106236) (.fork (leaf 26107412604) (leaf 26912718972)))) (.fork (.fork (leaf 28523331708) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 49 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 14844413698051)))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4325655) (leaf 31337759301641))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4276505)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4374813) (leaf 34636696870927)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 29140078338053)) (.fork (leaf 95111044505643) (.fork (leaf 95111849812011) (leaf 95110776053773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605713) (leaf 99513654485013)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 65424633258007)) (.fork (leaf 65425170161687) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412128261) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 4260167) (leaf 58829174317131)) (.fork (leaf 44535523156043) (.fork (leaf 822053845287203943693542785036) (leaf 822053844696854088489839919116)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4211027) (leaf 4243795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391251) (leaf 117105840857173)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4325717))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 65426781003799) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4276567) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 70927023611999) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 65427989127267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 891386950115555052973120356392) (leaf 4227433))) (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4358505) (.fork (leaf 68726792478765) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 69826438324303))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428660183123) (.fork (leaf 67627683438643) (leaf 66528306159701)))))) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 107211310260227))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 114912455172233))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190736521) (leaf 88520417992845))) (.fork (.fork (leaf 114908697059469) (leaf 79724190703633)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4440469) (leaf 4522389))))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 86322065858587)) (.fork (leaf 120407060602907) (leaf 87421577486363))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 88521223397525) (leaf 103914654638235)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 97318390046765) (leaf 130304007577645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4571565))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971407)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 131403384938639) (leaf 96218475782191)) (.fork (leaf 131403384938543) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 101717107974323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 105015642841255)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (.fork (leaf 102816351084699) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744825) (leaf 141300197744801))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557171361) (leaf 141300197728417)) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 119311441666247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 119311039013001) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4538827))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 131405532717199) (.fork (leaf 132507191877839) (leaf 114912858317001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1163730740281207899548793618518)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4473305)) (.fork (leaf 4538841) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766861) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060)) (.fork (leaf 4440541) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (leaf 129207986053219) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 129207851638955))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4489711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555247) (leaf 132507192107217)) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)) (.fork (leaf 4440565) (.fork (leaf 135805995245751) (leaf 4497955)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 4424193) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 4588033)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13691543628))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 131953475846196)))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13691805772))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16912449603) (leaf 16913031292)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 131954818023496))) (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 2891915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 23690608656) (leaf 25301221392)))))) (.fork (.fork (.fork (.fork (leaf 25703874576) (leaf 28522446864)) (.fork (leaf 28925100048) (leaf 29327753232))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 2302099)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2891923)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3530899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3743891) (leaf 3842195))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 20737884184))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 23690674200) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 26106593304) (.fork (leaf 26911899672) (leaf 28522512408)))))) (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (leaf 30938431512))) (.fork (.fork (leaf 33354350616) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3088419) (leaf 3285155)))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3530915) (leaf 3580067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 23690854446) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484)))))) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 25301516340) (leaf 26912129076))) (.fork (.fork (leaf 28522741812) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 33354580020))))) (.fork (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 25301532726) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 33354596406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34159902774) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 21543518272))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 25704267840))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2744387))) (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22483107912)) (.fork (leaf 23691067464) (.fork (leaf 25301680200) (leaf 25570115656))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 29462429768))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 21543616588)))))) (.fork (.fork (.fork (.fork (leaf 23691100236) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 26912325708))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 34160083020) (leaf 18322456660)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 23691165780)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 28523020374)) (.fork (leaf 30938939478) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 22483435632) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 25704661104) (leaf 26912620656)))) (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))))) (.fork (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 32549765232) (leaf 33355071600))) (.fork (.fork (leaf 34160377968) (leaf 18859655292)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 25302106236) (.fork (leaf 26107412604) (leaf 26912718972)))) (.fork (.fork (leaf 28523331708) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172303811665255981355008,281815159004980933183323050757386932225,281815159094112616011870430550123876354,43893531317140859200334999466348548,1862084285640941804983915515912,297767842154853557047076814216054706196,186104251986542214890497141950568992797,305741587804228498985678562294759821342,186104251986539797038821883895200616479,43974660955555465882030788471492640,204715715923834479875035254791665913891,22717804197570936019325552790081573,43567507215594198805125342282715179,42512821916204311943080085215842348,30830520495764038548345119040770097,180786690887057399296261342489443831859,252573765106100831984798803976665862198,206045106109574001498458168018311352388,180786690887057399296261375476134842470,4536095224758256227553485590631,32886730854116157514563312765433374896712696565867,36348583891762914624401709066096750,329669314529127012267222960764056244336,30830520495764038638417111588180081,27720433160354758784526786173949073381755484330075741254974727181709873390,2177945403340812686520137377560824216293615,22717804196366732980586534314742004,22068687851214777970012097658523896,2308629783299049774904388932634775343337723,233962301564917945434038904101108486397,2308629781919687460694900454526919250284798,204715716399240931661029344854877540608,13738239170499473369203402596375472641592135937,43567269502090665129625028923592963,1481004571746774251303190768474697601945861,1377628525435628610650907862255917913444614,252573765581478272060221599536183152904,180786691055414826934773596026428461321,180786691055414826935007800800579948811,180786691055417244786286724495748370701,3169205089899514502266808701198,281811994949073091083036218040371122447,34400878286054996355003299541553426,140940972307,145237709076,110339658006,281815159004971260743622292214492959000,41216362200273177183272971102195995,252573765135816230549585931148931764509,337644682622678749505226878858565652767,1393964739126586348821742998580177390014754,233962301564954217193286210091148644643,26449559607646075569163022626820390,2308629782568823610469485178274284269998375,129667010857,146314006826,139865002283,149533528364,212692057483959033993285391561339703597,212692057414605377573633345066795798830,140938744111,3347527697054309484932488565040,129667797298,146311647539,281811264772426257750606996552715342133,139864215862,142013272375,142011240762,15578396065443909484708332898619708,80391199148197091341762919114097591663240705347911,3288099321908733349556975440200,30506011848043778176203174583112010,232140323415797669238149452,233962301564917945434128989302559871309,303083537579696611855188474320744878414,2341300881777161219535163002824500014649679,249914984615784383621548223609961156945,89890915189354903656984574309125426797839245119837,212692057929625910616795628322530791775,329668097554835392535778668967513035104,6154882267793533346930356730734165266135311712500276597091,89890915124020689208164389324157502170939748520301,212692057483959033993285395959386706286,227085788314826450627090233363655733708242774263794750248050102702234911641976,3169281252668872079474821173626,1860286776770724925119632157534900570417308020526838599110369544556061312835948924,170160738040838446568459869802175402377,25962752021863400093072131648688543,25962752021863400093065534578921921,25962752094399687139706233443357122,249914984625692740377231669061352165827,227085788773145543968651109872995436224261196429369094287592732600381497151999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 29582948197757217671347804010162264117732537867892946187206741732843148146712484012634105005984047532125191394771658650355746432976957113463870513252206831701592437222878333749662744460716056137045942565182933600711164581760777102077242931326932733697870593384255944164072249225144867658974333401927543688414399734595363473480941016183073785747589102947796571626717868828186435042289543477902186250209283892156928021014521673438400814654467709271390481731036343789451757805552252396199520904103177579815592517550335126275173047159692025344639752120043688523707601527694410452249694314386207418763153186203004093551884011775898545839478925453020475674537037207422208099751040004852402622823848237876065270482063411970734675704131042688459265981634857308524256911351245108853743792558546456221142535690595803137430793089251108799641307110538919285120052704560196320485847837197064225699393435491287539364316833008360066927101240670379986673872891777645034045192467294445670965052421226970705009281883737847234638880275428563242313916918953440521413370602495677526593638937115497352079101450209111333964033417005798926306383601006107068332608590344557425304199721258871158841243073693223922842441649547413822469236687070997063942513586958501430234396555755220213598653997424071005317570762347635262621742497205237160827056713422787069340208569745669941722108833853255117503941642947044570512009682189154536436432056917163420373077899451123023302292279151522261324496660158646741367725111288094268263485842792810277680969324763078308393714144526897622730541413013754730499717771567317085484577263204418431926240838566654486501054375013799423756527321939233783793523000706110001345704057466177615858599748470652885842138589462871406946066944099359317156758777533117963184982531681876318416859177365423842667508921316785546289459067329248569240597895418323015101802686372568157264750805444485730669693724982977587632800670866900495472303304866092421565776105024071518475493057293944829777452566710162968385340218606456417051530819334272358763133613895988247356121613491925116566586777385406063653852143692562529877474076586964258811217919846121809813015843511189738639125815970588825421444108697931636504040138265948538500574958114101809421326960120009023310853111966918043282943041046473408990717092725073787047420350718515646575776023306930147429275179108482628352422567467931536607719191521084009846798348263993885236960568342608896964564016302984197350618270057721778926255892938090434266837737759942792656465173259647323902413192581409106730617070930364777778533088390425391928766637285865248397381066947865802086868506897983165898270383806578511925206964276268335663799587841674643295052397455273485817028279732076767046670250123773428006828003690676446633601797374982442767578126260976913692101477814620964421376324595729785496235248888150061207958568166768580307363284888640671951334215506584537873753063355536136644629740472989582884982804285046728184556518963972998062786587055979275719713688384671440443349766385526305549654481820949252488151273925894912490196080662899256729371195377972279071389721117184292635110644966156336965454247196169134963430229090997366271130508118628098748827049145234097870)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [249914984595977343288003923809345999360,265862476112590165051119559366939251275,265862232723678548598829126245079847505,25962722379003041012121119165551209,34401264525765547754731697400451759,186104252075671479867369263687937561275,43162096766047774152942870219264700,186104251986539797038821883895201075901,751328401830199965595201289394025873053751355124290245,43242750948432238402841872903017159,253903155380969617994779996593158066891,144701559534,30830530399284353119650688324735744,34400789148326948323602013210514177,281816538773338266188432059822844941058,13684689653834425090325070962673278381537720787045359336027353736745376526140673971767926860911363,12883694515364083631558528178472724296610299676132607745028567570690405086128421428595530748760837,297767842154862020708585894520412967688,212690516010896621932307325074059301643,25962722349988821341376621411570446,32454242362093741088905258800255764,25962752089563983969351706162402071,25962752089568706389893164498195225,4605887303120431456248234000613538978246415647226315934314330110290379734698791394338123502260690611673600795,40242836246231324739646833957540636,25962682735907564155164629111149342,4437082994599965164110731023137,4605853704214834747098235823121574202899763081513360545276296390236700256109096006015203139577822064549925667,2341300881777161219535163002771723456516900,149533594405,25962752089563983807211123655054119,381792414177947055480980537100257668316214752023762876096341349175,281815158995077412869076037362729095992,122047429718497046194311240301905140033911867413309,253903155380969617994779996591278756670,827662427258572401453511522205702636180288,42594189297145527381072347183256386,281815565128544398711162796566763541316,35374632025900666463176820036080454,2504646385162247045344412018594736892187465,1646049910793071255569410990556675795507190288928027499313568782517837021903422427232190960458,329669314529129430118844100839923422031,1916619174338915858696245878534242788873043,329669314529127012267078770800868201300,2387034936694494037037598643032,22068687921332918247504166001185625,329669314529127007691781828566540882782,212692057454248473050364196373801210720,1312285673601271479247810171397950893986681,20716328964574823176134805949324834671168663070055709193992211648759143341381623400593826405539316252012435068321885264245760966448223132,119865403781001932417795232972521766033275149974304706496323667196624171165528192297997221,10750053648775712142116405828025769985263276970,160190797509488863931906394332414612399,41945152189828673927506035142103984,220668399459952862018772237913366631346,220668399459952862018772224714126824372,311559842919022054320755966889462200346403630531142065835417929848233834702588187845619265059597130714170650853741493,2733473160643470340087429075894,4555904682500627811459051951031,30830530399281991810323858977592250,1045448462894654228640717292309933808423869,999813279286761791826310117152228161210990778504025024,2693952182760441666778899551171,1312286334401572154756402450942347593913294,329668097554835392831448998308226798544,27830968940044571850354729580737124194214706592323704749536835527466587100,31898492705448950981080670666512927197695827058307774818746319100919979662698106262889366411564481594680051693013715017798655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 457984878159399510130265592947737558984672535449854761963292559602659019503554506984340418315534263780237768532963214527964787818457602973789538183028324960310139255312284984285089041627238924145799517387629761394547142362572310471234167808049315288190820719502725982782129938319769524604573837894204377524569440412782178019745486898608514947675470429756711319135638001173713851597867789509697682774158747137836917994820716756990670284425429134736919001559034645881392222062206100670138342138800541750719419512969673454351638604696519358851927652828311789045253537484747577620626468709290517811085541209703002131075832905074188331980572519389026395024001651145723599971343268003843710597453878316227610035309205829698506524968343929116109929236207853691205965245346303691490319537438024146128682092450673864484487279485045898741954253807494045952963604385257749793040977422727436617689509494658036786310536910420606330560613615072932720180411036061394542424256546646208537707493418492736469912010952890116482583941036294219463609318287361271511711550331745811507358141150113450029751864180467465438279434411589150090148298484812571095360425983935643220578729268016521094601572162400565513072501913242112509709053632128595933680099950318523113067398189326518592047885974607880122787481459742334064203135127501846508268877478306064803060788545301081869869909999617542034840846216527101331159222566898946841794117127606269447006060860827248580968825631983604454467932467847306427612498411440778934309874317984831969870526893816148002880775628040791969050996559648965399585137297464548903341795312075575535628093340463992341492902965621032354882263174231601503967732542750909016921723069589218919179971686138791906686388264890710935588700083230681325217550651307432117281618413438405338061565060828337414804999740909717208743483824869296284040096260865838663653246989472906057778205060908655215602841470357840650573215882066326268327688545198716079469058747998341896904690161245565535927372780510253544187052181766877373683382757963254361737116804426473558443664850120728658521099355416715178698692665911184934420196191488858406549423256883960988691871146338843593363953483301013029644782014427155434608734838974189413757466074588780310749321905789029478572572122128747218719378447580938450241702050384968131457650868505701259763252660599188100886842198723858488080524401144392144468079873375490945072678776386411161458455280414422651945615410573063595229041045417253626820272492064177276349270841528837322263413273636825304650645163520637814872665220345130861384411825481076789764173251800768632814214734940065798317393544749684928124400175112687483529667665305062958404403662565418061299543587666944262037528471292744483904680467537698766965271979455553057613846577330927071519188238520392638025974446260887770805832359214965741469467697999921249281754248656669723089379534433062091286815735260549840596459810902665216513444483113752921775546279420922454597379523543859676131596907839617531407023441504530183347919876352942786788243443919119837527585254939259343599847182)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011848044368562085525836174370,34400779250852148744550678072136740,18323786497475151497658349086373302338489062756509707768487439165612620950225990329435262313927719,15320054728211371694290349812072369677329009521945664810749411904612624460846964555965471879173160,170155869668251019964563625116552664108,30506011848043777671793419247850543,421297581372058143406683827457478068587878954452216930157405672502,170155869668251019964419316406108820535,253903155380969617994779963607809233977,265862475864968302991017218532130722900,1393924860663872436579984627290353708045401,220046932698750865074033754,37731208595615584674505730623084475354240092215249683498957588973784469957594680750464308755061888988008485327966,265862475865002157194043504385235358820,25962752089563983933327306921514086,2439312172984908144473368107450164577047659,180786690887057403723516010550748517484,289791419692923541869961864077247124590,253903155380969617994779963608614540408,30506011848043778158188776342066299,25962752096825803082443093659620476,10544838503802665154547823053070619421558557720623975765121,25962752096817538833002882751960196,34401264537855543892709526683784327,42837340469862738669863241236419726,18423910889783944335639025373236972135812471446024182669347352304100926542716470192131373991302291,44461359499843887198057040104985749,45110475893359959425771834543510678,45434994447018386152554990564086935,138791064728,138791326873,138790278298,138792113307,138792244380,138793686173,41944676733798531495709248820712606,41944914447302065171209562179835039,139867362464,139865789602,139865986211,139866051748,139867100325,42269195287456958222492404841288870,42269433000960491897992718200411303,145237447848,145237972137,145238627498,145239807147,18056788117985037737358971373102108324163724691215126172244058964634843484503410260682392053060780,146310599854,146312172720,146312434865,146312959154,146313745587,44218049870799285927118155486926004,44217970584600067152969673089553589,140937827510,140939859127,140940448952,140940842169,42593713841115384949275560861865146,142011307195,42918232394773811676058716882441404,143087670461,143085311166,143085049023,143087015105,143087277250,43242988661935772078342186262140099,144159052996,144159970501,144158790854,144160363720,147385390281,147384997066,147386045643,147386569932,147385914573,147385521359,148457952464,148461098193,148458738898,148459918547,18457285687220208377808037943008899345651731789156998566609129266101509683087280363811697444361428,149531694293,149532218582,149534053591,150607008985,150605436122,150606222555,150605960412,18724284066710322138107415656280093359977069854451580162852509467079287148809860432564567705228511,42269848960903835281478738002482400,43243404621879115461828206064211169,42270086674409139736314939791774946,43568160889042846643447563874079971,44217594224227918884573400583509220,44542112777886345611356556604085477,45191149885203199064922868645237990,45515668438861625791706024665814247,167498630502384936122017563281205630184,19148456740462739700920832449975529,44217990394058842542234905365320938,45516064608692549449367529447625963,162185288936490540856786329507153974508,25963197756440607443559670334100717,26936753373896771997326899487872238,37159692081219635016118158491751663,5031294213900534324130001360112,30830976061325863755319075576124657,26936753373896771997313700248065266,4555910727129671834804542805235,32291636424574613711617968346076404,3169281252668908119266956416245,3169281252668872081673844430070,4437086614293784211702045218039,4437010451524426632295009490168,30830500683885788332523516058834169,3723878398533908730527935632634,3723878398533872701730916668667,3723878398533908756916214699260,5070913132336810622118589895933,5070913132336882697304813868286,5070913132336882697309109884159,4952064843050818288247934424320,3723869935610413541557664486657,3763492480381300689683561190658,3723878398533908756920510715139,2614616411532981747643557483780,3941850147122770305940413682949,3307908780684068547398021354758,3307889435804919377075756274951,4674761435005335321266384278792,2753282622960706511864854680841,4357848780225334956892925728010,3723878398533908756920509666571,5031297842006212819711761978636,3565402728330794740662689600781,4555885338949590164649665762574,4555904681762703998716461061391,4555904683533645479585176229136,4892646137688395506226247963921,4120135278462438790265752261906,4120135278462438794664872776979,280485769175771770241790212776003835156,4120135273887592216790255015189,4892646137836059539611008308502,4714346501600092891192249685271,3684259480983130226464554358040,4120135278462438794663798773017,4437086614293820249297305212186,4437086614293820249295157204251,3169281252668908119269104424220,3307908780684086572791647114525,2674006099871630507778622297374,4555904683533591429792578016543,4555904683533645479586786841888,4555904683533645479586788676897,4476666848432160529054062220578,28559851264043388645279596993844515,28559851265248772635984480359683364,281816538773338265745710202053815702821,36348613544294680262278551577204006,3169272794910591342927906903335,305742966938750860027394045238614332712,25962722379003041012127721604519209,12332962937225450169641896680101162,160191202929879413422214153419522577707,41216391921713714539212265485669676,34401264525766285732600836907078957,1312262408297816423598194070803927000159534,30506001937269170889557269914817839,30507200268063640538086415674381616,233962301555043439782256570371100022065,28559851265248772581947881634043186,562238274509276888283807686512002201588800943301385219905130198676378357554600180677526959004235305162035,4605853704214434249523032773644207696623978218602455537428140928323099861354483812730682036339091255754954036,265862475865004575045682733644121642294,4605869383248449360093631932398342680690438997572047989931759155742882765848760193547538351508671265753634104,1125543340671128423985537237217934917347341733922346300,30506011848043777960030392737830205,30506011848043777960030395153749310,12163153798247474408329677292126417546444008922723361494338,6686764547738475070682433983862518524335637048030787169701964385097030,999812544253998590460794385441513639343217746919921058,168166895819342624697683112634161567141,35374939035030261663501614721930663,575683852328263663490748596444118260580548094017018202792323073974062515140694135981444800810221960959402,1916619181316134111173579707910833572943275,816255437956356820151352094237938164578708569283446129465296950740,575683852328263663490748596444118260580548094017018202792323073974067832782844021376396551300564128634366,3049098175318932368396167613949692149077503]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 421752410796466028300719033719966427730827545143072312603647476224005460463239755876585947228971224066049557218747583995514139181701694246502146257503960048042725603686153641034819511103453787944831150110560850076709476994948679748429752525905541008091993155556651348333046610156339442707644484424357357485970874700649083202721577945999212551787361676746156814765454465607934649702027115132850507077746660018824279396125669527923170821798877781186681147730019094494735753993222818473042383487706359115806276081881854470503860572821748750518673676059075287320625820240314586130291184922369214213286528438820310451810704615958537012437859922665253116714090736109265387109566177451605713609047229355009468240005757230023098981791517634454721843110460902617348965975790092815847787563809906381817035868949786343068918248710719019675637756022879993549765038124110385801570831116984330006451610847277621510950499181123391853382337406510570166119532740927583059183106880405696468146439060969272887216509948152614236188576981222702023860229330892886557440566627303144345875235710642164050413221786794423981267634989674264775684725052622335669674301934330695209594763612620639379905610238145887991840667892314772442231124509227721903277608245581619357115463152244101302735971457788986485281846068095911172623636634457428502510290734403046837709183769903272991443739107437839010294395005796009329950344953717623208275743822205315326199226673772135546521346157578797815109182347363683883680251121856651738904265301085635724596292309211924051734823443590694850381640529175044505870580589367360009732431655981862590817732781714208778101406849966433058985584113151705852543321829446118443069353320473221668318848531136968233574345010035841182436941580280281332776991700539771810367210188771643097085486876054958458645755882426571132127614635802589145031423417478259273181411943351204569048531834691005819933485596688290579853872783118819858337340368403557843602104689883954557713983031591602555046433418540486660052660232728814667947946360745048821308465488321175407297399317751313955430133800955754406466072895902757917741533092723962599313668899107978157895908198284279114143611508380386565658298880472992550196319583196430980421958498149997805780114117620114457120366867614339691561156599321973151363055918134656638011046843660034050551875596297353277070293584131003833870906898543912117545135755514703500848123879212130462052330702609778510568945831283871307127131484397775725185403437701069877737321857283588407833788019737176576919787817140298708667743814823392814277951207908621352472194417564613598936652092145037367810357106627536568759121403552694739402650918789593324516626967789422880366231196961237883849913872414836476215880409247063831756629264424154418777691800280639801238074196017676591190436968472171928611581005082890216926404364435285461172630551757634194562011473029193578806139225042346645270846675994796817735527521111307804447081897478942754581446659379184127196745663321898919531582535737597855135781794528719917210496420682907268735852769020389033068210531941888319323579047422542226083864682205519191434074998363159556766717188088906708481167966737682285121416573870803311079938355163766369166151822493136863904694102717557738921645540926175795223500205176787803045202490602515358703104898043284903952463410026526320688199368761717166606936631120833766964878713428554038644385681987143558686911441688301396096565890480414331336339423878712246069235622720315459022391183372479015339310429947292355262082611803018507260626240133044476521854967814129013174830865501989810824387996579846604930753891772955910086815116656093802555010467121383208348118558823977865072)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26936753373896771997313703469291049,12163171757179683133445531437323056686694169370967317845630,5110351897358949323736796632707,281815240302981611722361493741374805694,30506011848043778176203183173146303,303082807254490927556011996220332709568,99640556391156837014599531520711254150948549623780150090405572,1484759985137642021791235604475877358354366065877980872,281815158995077412869040008558193940170,28559851377683448706738262461388491,11182141141618957240807247810009132658033833863390147122894,2373934754001716723890069802263060590237391,35038498459206179159304800646524007796039287821198980764440450117804001811569947858425581407342591884452380098919925440943828,285803330275256584802972368094839117531,163707095676245912167820605346989001079831575926497,127827493551936705038129047632681643756475514841583939998502751722494886156011931423020770,26936753373896771997313699174061796,30830976061325863755319075576911590,18056788117985037789252824932866398589301161530956025176203593156317620333608464946276114526738153,81323718495506008139652030924690997232843909836492291642900131834066543686279655505607525671032641045032533333741,30506011840787713996911619969029870,233962301564917944548451073376853661423,303082807244587407241764982834264807153,37321812696675042520708286523021043,303081428020921273522829946884962129652,2814898823222011153470953464510555282020085,37321812696675042628810070742701815,212690516020836410021178806148493481727,353584951541336113086410922290035365633,1341079759840499971006083916684386130050996685400184578,36348613544294680244246560344676099,36348613544294975356125141701793541,8478221260739914243913310235839156971117853354338226386204061559627187769598311056207978814347212,233962301564954213651421260552936101837,233962301564954213651421258353375975374,150108458987316441493931644077159158608908284864127466604649295305619310501318362498162905784001599439,233962301564954217193286221088143972305,253903155390880393487528392235268413394,37240900967143111301280301044537299,10397647096151864567876851001816500979657023530190236030933,562238001002710037346796578458651858463711108216021631866486169787701742113606552427826207428415438297048,4605860424269480551087125320200741620390636256744346130243846310276424555370444427546912689826890745606150105,4605855944779996268822941861007589369194910444891125478326933124064164957752806557660677324045092619182512091,18724284066710322138107415656280093359977241505926605432466065936518668739091111582142221576411101,265862475865002155865607695309296113630,45699528917154055037249657419205937461651299172381470538237108512201756316278988789599258681885233983790482784722779730614240,32453885830526723783090145503746018,34238985495089327422093531833014243,37159860451945310204367207345002469,562238274509276888283807686512002201588800943301556871380155468289934826993981770958778108581889176344551,18457285687220208377808037943008899345651903440632023836222685735540891273368531513389351315544041,253903155390880391863926667978708064235,233962301564954217783582020451196475374,265862476172013705378482625205320030191,37322139518890485843187749662103538,281815159173344405303593612030386640883,7405832655303098032860191661111268814701209764465127921653,37321971167507623768772758745552886,150108458987316441493931644077159158608908284692484971045439442816679314559340290089886094179674462199,212690516020829156466243086382749718520,36348613544294680244259755021211641,41216391921714895419063365491628026,30506011840789780032247875438811131,303082807244587407241764982818158680061,30506011848043777833923005833189374,233962301564917944548577176378059790335]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 354157967830604238153328206546001712612705877251237823225164770147653592561776473222382033844716396617945838389229950444696237684999143126514219755627428180811489887463867675999105760560172426808617862382791489699767481086197268117253552201574754647137688819892360909486432658235188006618540271803566445620019847452391613260769775009701888081922925095117395414976950571026836267493257513772553017171236906200080427758623013330088675700944572866390943081841172447511079318268632749793820990979433918814364148439314975524453848890908949451821417954846791973316990926423469597340621027087797972236870478128438401536393460980336904455145508795854471353494890632481084997657037484712995429331087737808216231164305612778849918392279328239853935461305126693376570951595795984347587832333587173609163637461467816615541697403284381691015327017666217866870423227518459827520683837143366309510231007514904345651056199786633134937559072282159013248010539181422626444372119575383771141472580795196132246506860801309982361192769194765984688654793588991308567318908106502205825103258395868185727191621223694380845049568965555984040442369711842811151897509893262306838844794328931252370978454651428352632735276804252234917542000804056346880000295325465453670581783395732863931232612730292557896706081587093483951977307814094099077515536592444646481486110083821733543524688736816369563242294911731884253863924472852279476962046076093841519827830388375403285776940005790682513843961584228815604830813807836032200553257720988788892874995882279131238009720715713498263862683503446860791362107440217997338059761971676200695124681130808751412582324666622276506071747561299254881020469170813791856579251253151314939864646336504519636710881770987432226419834304041749248510619710670501632526750244111639225645930647576731156119708140614128080021906048576844517084379422285389520651841543670073439393825888344328697422997419145908497200357655867699532388940757180634250656767347559538423750793875960420127168949434777280393647862341616277017983229294504977250333177654295758831316059295511755122511221172981046076362221348374581087544571875544857661048464781733606997494505030248444775486881565679273781308940294029758768049473961135092007529229459392357238284959771604459326576692777412804343640323377852361134878243046683209988343854675586497760925408445414621084132937820372483337030639951468783791497558850074661389035499845287284329372525725265305467688673602981007259182654151248113431416797469065200994196753327673259855316893474243714712914745217780274777163456225004946317571814049805254146156911704882492358379744198718991514488564386153082096617415695822963186921450542653406091811061359502134657239013868193535814299492724865211044394867365926916684379699112272774633183402557414154336439260272391086589064615996817889678683931713451170058990409781064923106368003532301884404247371866536104077646601396501494913910601366560781829957954815926329472981331786229348381259061483005577393554203765885746004753092811286327202640736443604440807939582255004582698916250675467132)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [45191318289781158529746954191280129,37731428787162574456198507810773420547642052517039785045096010167534834742425656662831020550488268701090897041411,30506011840789780518643240049317892,19179936804909312769443233098106911814829119494,4555925234239507208155616024584,36997412993724048717548217946085386,212690516020836418285482280756957943819,34401432955729326045929113350576141,337644682622688423272516633379289798672,22068687851214777970012093631698961,30830530399283615051696364278159379,30830520495764334128664042811562004,88431287059663199562113333663126607758584455469084,126335341539639330372074364507650872592663237964403640758351142526119311694675239072012320,19148842992262549350840910433327138,52093929536524157818918,18057399240713878104549188816285299005945796215722454376175126721450785557501141507464994982041639,138253991962742876746046859520825104425,562239914947320478527054679228846984067334888818171083548346489726415857428344747546964662306436083980330,2337505251030925999026462627885,28559851264039846780347651235780655,2814900155290158316873581431276759979202608,343615741612568149783125404800753408049,3971604240612295381216374364211,337644682622696886934710375181049501750,3836087548218650282393803440915119821295818808,25962128096455789640779783964760122,285803329829580036330057194135986018364,36347989618887069809970807240136766,269415772397458143863466829732639541073837354066745408,329669314647975300667573350337057658945,18323786497475151497658349086413753777624635022215630852168176724822317183241965981979104968022082,82526172297886210885842871871466260465940846810449180743936131709743299658303389737725401988963849409369205479493,99639967436954155279560344552999197373611961957568040608995401,82526172297886210752331448472116935974641609926933302350680500771167097653209039627452897874304271006690416891979,204715715923878005484186006542571313228,212686865177196978851373818865549482063,303083537579696611560004540344373090386,25962752096817538850997489246410836,329668097554835392536229035534836045910,30506011840789780536655439535544407,5138005863614841830040916079569233197956512745036074909007011535436241410476072398333343113913294151833720922,35374384433056663080426609337604188,281816538773349146078086733716388059231,34400957516636542958292661924272224,627197981398296121831166513619291161859925872196786487915894873618826018436373450050482537399905144641634,354244615769565360657607717522465986665,360822198839260166544321641913311520510219457775024650545014768193754852983644318655350989763802926461257103145995277437262469227,5138005863614841830040916079569233197956512745036074909007011900811650743201801949254551293020077862835820652,36348613544293647100473243922864238,3723877189608053087101741963376,30830530399283615249872344632399989,5138005863614841830040916079569233197956512745036074909007011535436241410476883744244762896698243809196218491,168093117060717443690197038956795666505882535041149,1377018814961397298710094143140114729438555031939946623,3723878398533908730527935535233,30506011848043778176200975827376258,353584951580955029456525739244800514180,22068856289649154070303106226591880,200728924847881181770702995869718222986,206045106139284562441307294615890335884,252563705030939839788697532302248220813,25962752089563983933305310782462094,206045106198746787804854419809362548882,5138005863614841830040916079569233197956512745036074909007011900811650742537187951362093356532145535676684438,350936555684355638941192705867319154850,329669314647975301553575556216891381923,281815159173344405303521543444453660836,41216391921714895004714603023603877,42090544034732784271695184523831158357659752407335525654585441494372358460529326262216068863959260199338918385832,180789044280397931634582743388680100010,24502874167286566609022247913330860,329669314529122172874523561740882942125,212690516020836410021178788556307437742,181245382982185712283525437601411127642498677512367,206045106109574001941288112178397485232,36348583891762914624417102766184628,4555904683533627465186666748086,1377018815095212671564847581162046186099149934054971575,212690516010925636152086164764332398776,37322020685109933053746711951349948,4642603440866202925454914076291399712415285152152970532911571793783720184972652196249196924587203245711923389,265862476172014913714006429475520649407,5138005863614841830040916079569233197956512745036074909007011535436241410476883744244762896698243809196218561,180786691055417244786286724494137727179,233962301564917944991317048532981881052,455767690506018993347860703,2703702151933648721566110947552,2693930422095688636439908980963,217345493802630285886509327437654104285543237234643602929617901992192199984582742879607014,26167181931661568119333132620805448591943193146412517537423309044374542630706941368554,69453588510942875082675060126764066751555794283911282749782342280169186502614540584311237785885448430,5890273409659585285868661607374138964265061795577343877959219783985329713748373585797660331472705343860087027,1731605421799119654909423160482152724175564533537890789731891973616852089424197466711481227509,25962752021862366931282220647487735,5138005863614841830040916079569233197956512745036074909007011535703888475118170412564634721200636230820272376,233962301564954213651295159763369728249,5138005863614841830040916079569233197956512745036074909007011901079297807843737624974805362863885122300647675,35537218124944732582975341588060414,233962301564917944548451073376585029887,233962301564954213651421278132237015298,36347989616469661018706706166716675,30506011848043777960030392468412676,233962301564954213651421278145392122117,22068687851210498055109441380161882,206045106109543777467506034965490145627,1137511577891686624730932940520992638815472457087588701,3724005336778040008700868696421,233962301564951795799818071074105235815,5877966123618708124673483716254079953046857996860332274122132233689448,281815159173355286373839906644562286955,2177945402286097666895687446139895498152300,10397647096151864567876851001816482845327007452983586199917,30506011848043777960050183677712750,281815159004980933183323050765439998319,30506011845625926320820924791429490,3723877189607710771739761482099,40242836246231619959596413208762741,154206999769849879935613096073354287478,233962301555048275485498986883753482615,30994037522091017587401644041542009,329669071140206928168818579449109289338,69453588510942876964813424214340983382776091581224414975012408380986226240844631262035283136057809275,562238001002738555849979586626490197341794216137995060721208609414440901044248512296225834514049225562492,204715715923878001794837172006498736509,233962301555043439782094429789128497534,1484759985806680731905260841250496298775802666720434593,4697654129345215359223327634891298286934999550196132101861774875693183409419723332469505222635927341426121155,21156353386434583710338734256193129008922199422898141830913732486449280290530795152102426192013295969537332218573329726020094,184602501614653247127726679690054817327422608401422192556943296895439413704589608968733670022694219481405000106170756231286148512966553475583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 33238421649039332959989792264062613514235467357913531520506395398102570255282519321584008812060484351219666224076222361758004559661683633725021677184944150530379270094294067859078407896728026598109835937870217665504511514514828641311819727473265733381023237467160149788051618485970390415693248223297272594080361785925864687906574224637129625763062673844637732892496835808610726688747729764005620581342100960694542867417350713959955703286821425263153109037332064550809465674181689873343422144020606312908290170794432486050358932580527498562474782154711311226943381829811652001457972378846180625884602842634424461939633420432260018016760001597445323659418194190937901403648141096457662120469633967730174484397845743964173410670570750849101718890975380613738668924850199349311875233439105557224688975988199488253967614474959007638558672630343434478503387906389654879674825200493500460440185965050848174742660915294432316685698788713506994989953378841580368947506713218026564545889478630974581401301201605768623232171338160201576532211797396478458399598956763278132108717067629922790716126476487886823360673891352886610318454313272669525914109243322626511405179809121357918961155484786904183028384305046520552974692302550402097558732139549911511982873820697193095503590692015240974469063147666646540122051393281709037748279837124992332981428099127952890443960767280093591681636427855514138129289747786549424831557819673476229592886575226578114744166136462313358258550495168745101224452960755182971891553334900878486128288223918093647525647172651956119787198697184698562035944835304497405182090816220326999972731719644062981424092923323969088509459019395245940433459121651658648902730507493537988286883681108244583928850131128876597596443918173582861328298359753568132755293597728342368899518259106324521490243582869338343468356342764294502457966315504259779755078241995546599589300219109126506231950388934401132790078691175886228941900535186936988794061394091612427962346654126210534251946855508135905748023314734489518709691506645830987107993625550606807049799108169784854515933197054821163250735284179706738045937805262903731898133270709978284690517962440759145707320284231210074787841583265875529153734740076343930153015960418433271053175409296828855885001193858846625177518430166259767077460982223892021763279755137179084132409381652263537591673967196892979388655753564191405554238930056622523539500334476237661518110866526827500988522368011703249756520381109820618942663729615822998367620572701488040696513680281234317659651303552824606175091878909784997432462322292326660929659245042657014193150651829333337396594267065009198844573225102399824767053771711903955751004124716889251682056447794588645364545307177158860722578665582371443512582711426264936120803715268859965427011566511963674775691223671862701667140755676955192463726985150904176343156660805888432289625921972528664042935892190403672075179131131404876626906875388549708932077757982605731598088508452523925717400188105757638203501241355301585449927253080434835804622800500225269921331192180573874417768182969465658360117284881889083361548074231559847547029063196851106461538469604945341778403523959552411742581179237216373652755446111652821578762039462433263616948015406701212132544191124721838350576338170432747373354742618364192379403584462618868395495396058313431239635674518882560843723559795839898)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233962301564954213651349200745378912773,28559851264043978941089957041674777,233962301564954217193286192484198160922,717525161574549329067330228589518008473068374864370425005232396829,281812643986184034713948628240204831265,2308629781919647840565619933301245562067493,154929522061197964722051639129158319831460158380582,329668097535028352350492895297073060392,281815889647099267244372945263656180265,30506011840787713996911622384949802,30830530399281401352353118770600492,25962722349988821341376621411342893,265862475835275876673440246468148992559,212690516010925636151978058582066207280,30505942510100885079679265815665201,281815159173344404860799685675424422455,35537218121317955232211248051067518,28559851265248772599962280142051968,1034939117892725422451871706699954025544491050184209067721169830128774848779789170429451672196,30506011848043777960030401059363461,150928678009110071997606782474111516611180411791083841454700039420075304436679133144396551291879135879,180786691055414826935007816193742740104,37321971167507623768772767603923599,150928678009110071997606786997460912259999165266208863638254116023330235213825827034130716653010131602,26936109651121710621469832621759125,233962301564954213651421278147269630614,36997412994931793837440328041503384,4536115777825355249546074102425,27422946905149826026989546490665627,37159692092101738334143883918809756,484814970777868088527395485,32291636405231357677767748917238430,21905457970150020451226353882208927,36672854840491327065958419338992288,40242687689799242252896064964663969,4437086614293694133112160033442,25963197755239945819331059543710371,4437010451524300507314308258468,4437086614293658086721343986341,40242806535670677038394628600502950,25963197755239945819309065552829095,4437082994599965161911707769512,36673023200336669877675805619886761,5138005863614841830040916079569233197956512745036074909007011900811650743201801949254551293020082263566686890,5138005863614841830040916079569233197956512745036074909007011900811650743201801949254551292984049065816857259,5138005863614841830040916079569233197956512745036074909007008612120669196293715802492212786019083781855615660,5138005863614841830040916079569233197956512745036074909007011900811650741207959955577177483664367272415304365,3723877189608053087104158898862,3723874771756449871246443420335,3723877189607836879129082043056,32453915507237153225034192329906865,30994037522091017821621812698258098,5318301638800411886760642353844,5159845313771883211573554453173,5397655544949697129464526445238,5437269626206829298261298420409,5159816296010221388152397011642,68632802117592831851447104398052610359782090920174926495001808165897077006900248118162969463026981565,2693952182761000181303219722943,3723874771756197669658719722176,3723877189607836898917606005441,3723877190198438934259764468418,34400957528725801118401359754042051,5138005863614841830040916079569233197956512745036074909007010804685422745025262383125517325193342403219659460,265862475855098636879760462186579237573,20446610168748161147707222080232134,181245115373247317113187936372128560773595741297351,19798008903380192975681924988672712,19983776327666737325172204517606521071232883401,68632601868808213901809739189830040904797894316123873662335319259999513589533748644267242798074141386,562238821321958075083877602563567092332829820799766258713109414623935866494976846938946456551133067188939,562238274509276888284050520123530417722665876039738159768460499531259874994756657228744322039885956225740,265862476172011286936547585587996531405,204715715923878000761675388690687990478,181245115454917079016206844977147822267810532563663,22068687872975737888951016173574864,4605887303120431452172669410494802310625545784961556355891168740179336113130988398424365768755085725878033105,168093117060717445231679977085205206027005300153042,1377018814961397298710094143140111630061243096511912659,168093117077052328071880808247320090990790454647508,12163153856342387330883067098790028765519683717097245383381,163706025371154781616953599482190788302644208736982,9927211730408448259234867056236693093303284356419090809925275818220433933597009528035896556035736112175356631,10073608160796528718269044222092267710424453479743654632862784250788269658245842720439885610147982646904199896,84326678745615922715143029749749677323224421543286768521441160271094297447765665377943252326310198777357802150618,122047519106602082881585457265569086092315010898651,904032306555553959089378864881746533872071292051987164,12163081962518817783149456122162540424337363116729341319901,26531432348953892320130531728334858386938644428734793697658023871200587184182917962463,25802931514369243918535733513276038796947741864090241377188594217548498077230964775648,55635704398676391729889,330041766593454182076881634,44461359499843887198057044671306467,44217970584600067152969677655874276,8377999082248062362945557637569953282726293668153643977326852069391086379264807216813398830193381,3169280052007283877461758483174,10073995641831812852275741195173232073834997311754506100173796671192572192033562099733588680885401341871889127,44045416305794837099736433105885524329382348682420702767609941496920456343324941041041828269997709603905424514020025372351208,212690516010896621932307325074059074281,22123733193708003007256512915451443979694283499,388070205934956382462778094,788459602835098024993184347965002761002325733003398012769700244777855215077556178253327744917668488125168,1211770538086673851551412375512274751375669338094255267728865307893233386392473418658468442765218171165425,81323718495506008139652034406560795422957971679810738818254588524231420910249828143831569036003066718857521371893,5279133646005376947520297605880,69453655358316969541393652000351592646782512451202582721428779459358259931335957065511281781333138169,344805736732530968753726951619224849265948691720892626162363936697950559296470720637082294037814199395105080086731514,5138005863614841830040916079569233197956512745036074909007011900811650741207959955577177483592287687339514621,41945746405877330293529838219369214,9927211730408748632411793859249973288866857539781030314678918021542390742286427099672280977327157881300949792,3495972896744041673226151107369,41948588736767976602444545603509122,4650411969010423421042325235182579246860725923875031337853470051399285085582125979797535750046421516933549067735985658777,126048801236874839348396431445578561569237053632139231708127422609612874486556778577127308386887637985,126048701035076655607238237620572609494968050492538816067921494834569576111332861421654194107311823852,69453588510942877268459186526874491201216794752043655955329101150925493514730584114427348930514754541,126048801236874839348396431445578561547844690819855719450339115029801829863857452785946999204769537006,6477409055353043592821635482425651971381706698710351085269763783013613700843635083490068318608616482255510515,126335341539639330372074364507650872592663237964403640759162508267549313726480237266574324,5538283257752489885431194743630927551386012091783777927749517564644474241786718813991597871376732285165979779484040928246,94768241655,69453588510942877511248355604282128134652709645926604045244368377327888968677018065886416232467504120,960895679458087037024869907855560937153441534640921598,10397647099441313780197715840180847629782217529727075752959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3574500384145416615480050664716496576472742021863100004171746408613007126532012595936154788818613184488153434562358307067793631585831962595681939110188601413100902125300649747997623711130734746986131721318893207420546159690538645649235677946179309790298768261789565937163004202126636985884874946219105573854217567222926128522282861877756210770559396344229803136796660771306852891114480581840567543655968398141131388039295777310430373887593510053682419341375636389390371453797138937079518261242047028109195360264682808560241052535314436755882636285030765961048916138122662812434816121274698662362942711455555134755019839333929780757241342355107518472095191583643085214068885250614375809444583205569684817077527350049928874194152955569106423403355852576952053283964387242095173922547768159688304108958772278012209573361020365058388906727766636103325356979121182928065354950729679955636599615858960302623958094424025286071696735924695078445669514671296697537370011698299969796544935589810998201404205538533349070230695660774406491233093614206027565907051623295454093164488562071272069118216817047173617783939172635832997303109680257507443287337010803530982566754787000372119756660771639753553132123557900497426496256598849104127399189555993463242560899011215744253055251890544406987648328797142616805829456463754468225901308158197087173560583348039189091410703507034716102851629098020289190747882118897333248570551861604864198992201730625791252038482084511747196861100705947981874013222054412064913039689853823386772725055673725707991724295877745432753514935225834212005811556004500995071084776117150293540291521865110932498088106553661568581095028147108204690447518438348960797491889616817340896144965815254147656882162853939802157244257369437608160735732816294727908786621401107345694885426844585403457599432612295902288559404166227688250682751599241760570318703619124545409908190714389477938400874933923416873426087868157081040163237657091440215027816722860248958202603854963794659777809396842196058617686726582702970669906516464737334939964639914215651086218174326125524904546192023617933464783726848935452921397860704637014125600558895745093571647731279310924505901686041823009718646045882846524600839373141627589211271225356180980309042602870381204570630621009204076383004215652110276799461708582811710397934835754733761275346448032602496712736775816269775978548836802522492550573879043424726419737141608244778622405222147326586002277949952427383140504200008197765402459248637027286402656771990449480632799364777585201013280357133704032193473740420516966633255637031658762593160135233292783233523433360498336214816823326321666850004749398587730362557773471666594105069933249556734526836294306708536522810345079329114747918825066946299682925530401624737762265321280049666378559099288060571773967503346762400298879566418046969154089249638073868162956848118695983840784300975682432623140841323008502492903842579739529920295663324869800141575166883548580858466949367146010613240166115093828894410344875474180669980240210710238397843013883706306925056050617254799972956062876013581114189764236894984331651418408986471402013538801283474135985959051890050674201661222934611919514875949860697449658049941412119594764067208724051275100744122121681422024872862461204939787026884643449571941786924710694724181231588487224037778169411003192207354)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [126048701014703310750652136572731021799940651650130029633427977790160913478902629244423736445888896125,8478221253777206430990607925630392408178504886082807073938153300178354147394955851374334465645767,126048701035075163455107378198637249538066449811427529911547260270548981778197572034595503347231202509,69453588510942877511218691117978742701076037267511570539190550299118411966318099173534645988943305934,8458998578802858798500778529614812279562283139697346869749447378554126572047298588004633031672866060093988048,69453588510942877268459211856835912354893729537823358393056289584609075590059244793831919470883478737,69453588510942877997048985621526938786170568072909465261681526821445670416474080569587604448256040146,69453655358316969541393657428105775645979172931092505003674460081388791133237396415085532152261090515,8478221260740521350192304423681859479824297792072237931771175844134613241406368206538173323517140,8478229413857659052234515919018435598805150398950374103489655563101050427863162230010331812437205,69453588567981377486174890920550315089935809633610671887261132575617350067568057622156210874311875798,69453588567981377486174916250511736243612744419390374324988321009300932142896718301560781414680599767,69453588510942877268414722364607361782174143493800319798713445476813887538139432402168310288733019352,69453588510942877268414744076065994269719971292986740714943513495810448812200466848523380581816442073,8440643870640544806783874728891553177587236678057419837030151459224948925225568164309948641642160139588967642,69145754588289803814379577232340946031488970298271814695133824330380489719305365920080965548537807875128007171291,69453588510942877875543242486627641350291128913469657479556986995746186381884435953764258721153785052,69453588543536945770146263637119405842751542893988282309540427650973555159080905250172478183528570077,4714346501600092891179362196702,290158726737775843200113887,8478221253777206430990607925630385824553337556999648178519460978435171613929290323272088235908320,69145754588289803814379577231976695614196646097474415587604414535385038436983089759846250721711763321652030577889,69145754588289803814379577232340990495651237427690857346392067666537105374979477526057556700250066913769788906722,8478221258750742737330101422792600621760308551943752726872021939492444380731295492416738519260387,36672854840491326939714692990803172,69453588510942876782717856533330341106277822208691980548287985654566091496888445521445539036990119141,69453588519092514054087961011876745163599693223237403146687856347197732588335738591179148696618114278,69453588519092514054176889336411004001684995739724075459919167695420944541518042015697225980181585127,9101171472046152706334875215644275196597057587477148572621645916548268729604237632931569480060637829778218216,492563259969010265800707874850435318392011348563906059773047628211526021261331642478221841271828574959416300538010857,60127351070439651250986937746562618886627266480324218884078445081837484890046111682235228454622416312239235636458,69145754592773394393844150319551411219263765382886613657087599230383177361670003177492014747070264212643345702123,8440643870641012066172187882466626356201988937184217316950357790637462421835877948760384726941647365199731949,69145754588289803814379573751078335627144742340015120318646186963344049793545455442809718448133587826036160175342,8440643870640544806783874728847082682940227093285331352248572639989332525411675785500451021546496065057955055,8440643871188158495342303505752715441411795034533307804214723100636600019670987424293856647456960306984623344,69145754592773394393844150319551411219263765248081941397255370250436223706081039246047440643466010393345995676913,7339764534965310481201229432616079166930519978584232878883120857492178261368058229657033969365536362157153522,68544527687098608882677476207288131009805080637243789545449789042925931509665326686189409155409331318088913755379,74556796699002082970295297766558109916281376839524611200383086552353879681379766850227782776624667655922843229428,568963797382029457185363060870036751350294069302366568838533679386843869922349234697442742960403851091189,561516770812731963036705349377830539586170700252483605380262004994083858488740980504915551966723374338841717657148662,4640544229083613867457790336774466772384633655452454483542346640311237458524163768750513377083009961387626262745946627319,562238274509276888283625383443087695092104348831517889634842261123318367911472884885158269024017333460216,4640544229083613867457790336774466772384670708921010424724880776955651512038185715928775583546225380886889235003700518137,76360514105272758267000447322452508273482232435587570777450412105287451400335172327633986760219085913830704913658,69145754588289803814379577232280237628606916264805581510545589364547914505584986560041846410733467116215344405755,74556833401701907201503267245062931795590569051752863869633649295645523635236859293417334750647964110188057828604,4640544229083613874177571375989075157038053622714566723248621424372909366333237514293491478873292641511064620855023738109,69145754588291170846082566615097257913259744920138862896020787859315567154657669659108180050315280011873967250686,69145754588289803814379577232340983084957526239454348831778238383894511666483628126544180968037070847385761062143,36673023200336669751432079271697664,788459602835098024991302357820219149884685994305805710412325898468130626266246852987995567517869906435329,68544527687098608882677476703882799863433712275748996757733365055354469085716286931335813169190578089525355060483,102821305608,337644682622688423272246417401647570185,15386816557235698162646048760446601751445885109845668878215224002661356184552911717034545800912145,233962301564951799341646958827802238229,102285483286,31154824914384989420174084599246489052728457364617218991559289989069543414216869797450638666423261549377395879532069885418779,691536856150839460638153431867516357745948,9780047062378746569541217571660657166128760283112675903451891711730782642411053207110895035087182076926074141,24989711416489013764852949767593247,2052702877929124645903210152585007542148386,281815159004974887521045105129060310308,1481004571746467187767210688394810408148262,306421453807673960557852042707374185767,2902234423838251931440130062349815307672875,676028851320972059633282640661758736280736693787642748032655604088646087371122159883442137234393940956744328870468908,306422427967458138670536843845722316077,82523053139767097123154558482974068071324173244345951193959691301848637564767402554808390274807999812389371485486,74556796699002082770026141296207507484283156991093087605983845955925852598969516490241403610847023749023674768687,1878272012945142552692504504194387545036183513872421241932468279672225028365107220152994078005,30830500683885788332490530710003004,26936278024267008336379222115622205,110285931953222798264412677055629987372146114069757429977455937,1379929394223109479364013842871753528106829745201093957,126048701035075163455285225800675624695377741178663330453591540524281548768673604655993793481227640147,36997412991305459100454209546624341,15386804323083900238124857521500445377031001057236398921187429335798289166932759250744228446739815,212690516010925636151815924593944468840,30830500683885788332508126117272939,126048701035075163455174074442037943666630426698792534146470743781716390743084299602984061309903805804,38096901110374677099181364474211284059391144196016202157110339588447770964266989691262555334899187038882639730199670045121904,3169272794910591327533938548084,7318647008792884807978200560007454359918728366140046682497731803352253079814985477450052805678419653051771417933378779987534563003463554072336195280463688998324,8458991859568465378853384736011121966693389201427929548311334002560727724343753013297408751334321536127573499,960869372383980890032975194804743831626480884379655679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 48684055573665095542396485298556398457427814437215680944911087675773674462918939153186546552325465683147091554832824374828688921676797673606839825474183470775492264658618090189122258708836780099605541198354256249509697495548175164154298922590361931972603328941277500493485293752928041672088808054395202545509203935755364805309877989743634260779822962795519287348552933757229997449337643579042508548114391350359370088160512985209257432744457158183477140637485104820885453245412097523761709112778503888466773306524734030911802504843107266540225817536014309076252533376450027338893311132293727720893657942121109643856964305134623406188508019819258342926207754611205419590762346276046477901294965779716731647311557356113454352108503279767127466169239243267787197902078481520254610672334856444909723657563880079468940135345676937585928539381004014551626098521699795015424196910724965214621267728169401763124913674888993814360830203841967262432723354562000024189576115065534328186738269901317410218242676166696863056847706889647062656703079174695584253174522646612593717306603263159737409247828471404220917030584944985570211074951792804735340817241760072282022130916324303741731745698519003864527648667880387769100320174181806827221218995216825181119050444068538534541396536975652431949278310816474096351030066473109872788501292874482132505429403284403151321039268085770637669049783634859938974219634491942575335755627082327571353439265336594719718610101979333892233474472180323393511563100024980726958160416618970910359225265894908746932020967350437735153330932503462763512684115704906899992496816135076763681070765773706982893752367840009666322355505484436188101533671929635430973722198967953176183188982341676402923754069304947726907245885074049213578443703407640773987030734053301485851380848051654822468472740801733527269489541005377102158413170286214306151453531451890797476211232010724302057293660001856275031581310668926379903966893548196571271221653824934146606884414559475463956116150203671273855697461838003770449249464405680868737039707095658376689297920183670372414107675752036484622324484771595657685800915362258640539387016964058273874578928434868400492108439655445018603316083799427258443156630613048322550898592129309542530860661321330871770855021327931236588606763358013607542984515055543414518333845868478914202681605489878942340341401753807713052764991030463248915858640166862502014736988135356667742746248817871733421633275457615618040755554048085516650633583190858559933396218969728801355854804326922922935058807463901002080058879722726871608435927073824651952652504789422295635891322694963188982693734321502131419174970685775585684119556696312830871595540777623463161547684557158940664844987977876598198902315387658913523459588644666337132965564044849920569022094863605569990178264501761797424295410174966773982006729713286428122275344155754251263770297411703086241472853631931319454983856240713852550038549494401338335789632862475950298494807273368174138010543396628148282018974968853388825824422017680258038991919022864149891818443696506810238873495956106716200190255643187868547319619459879855971578456227147030228)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [33752148201164298551842643976756744,2341268975356205881830385299460412090523150,303082807224774321836418643356385811984,30830530399284353119635293014466065,329668097535028352202810854116779630100,74556833401701907201503267245062702061371203224430785988679820365907972561745392960470874470078447216544016604705,11329720546860989221661848876446249963960147580,227315350220280950139801021908056219348,36997412993723310739679069849525974,30912610779272366369140161559666392,126048801236874839348396431446241169671613989374631658445572764873479465517295937870348047799189348057,303082807244587407241656753489784872666,48253119771931322661677181609806378717493543415670956995321373000749559353876340511756797203935663692875361787612,30506011848043777960028193713594153,1032591779732478683942063566402179576388678145014413619914233902061131325975525751937095071927350551748558,68035789870358532988880,4650379954429285174588407393256164626980502421705481194461103291236549957101377306954445970085417278778293870053942206463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 21357676451540770255262808870748969896331733954092784512523342176296998843903458896735520936110995832100275808512205602162009870857141544103166686777407868425267165681790289358561830744543433272746374534990662188640119355926797211735422619184384394214578699364916177891183914279054011072150314074411189894036314774861525585219076337894455022559722429713346165062538959146428142571748264531966567409476399794936385784725264774083529801531899912726524135543414168809481366917530154133775657115004755447920504979733616327272499254525610526728367362246245261021238975470753488024177771770710729490252516319154038050597904568504035159595037423961120365735655928173061887597875904181695394901351580417519569991029965187283097197494080664056688315884026059939076862979521707613615164465158237078870975027028604518095971031732040233304071259640393321669429120631051322709633958425604356766752418935137738638850696061165568502413157759381894494698692830940366890277526716544404350547413969798380550211498956188130908225517294784703445171528775562043724197340858523325857724535692554787352604807656016492332754352311982130522725366290041846804484296824351305036908434021232328243978585982780067411466798473038066525965447241236463458821500559625102444250426310677589565706626239560859518634394122244922457182672067869192958192014329274826468547926125756593899368761297814067687595507655510870574673741619945517881918801097352310666312457466503745169530644107777186598668646759607907026805839611020196947296802180074909486531587155869997796166867906422191377470728591290579629028307625089631585580046491612230877687775882473772199429576565292017740858321630245993163790954742237641725228896645259104472093471103359186140253452948763224262047818914471023768803683427407659611807613733318786010413328598511053056591133408436989351334075250617869828984903468430746252035737427351469334627750857358964599665335304616011012038991774394882981437333271484690229685617732318137839582404585209352155639981962026655584666607721388085907114330571351825325457750326902197468901174458761691043290644103823326869680927436382413622653996936377221709657086250385385268836351777983806970569814792490088348789277141718415837181536012273938495586822331270091697892261834158969265975820116326111076960346195183429470519597405246082504963672375799375893235854131446666065376546562203330485782825464764609879567757510944482658387412454737793462933651217966891497856706979587029662319752788439378101673717917634570144716472708937894147357513359158255224338544250830934026363316872638494777910189929273160517210843435733658635045569332677353084382947987234489378487934929045536224231721389943375164684672202082964037061228334301625725860937974689517053157035591457720252402508972443600811880284261914773801351645428130139050219004038870340363373072238965335184073092851395848701584)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2069001871613459173593639282693170227159057,2836646320513669412425570823782266377969682,94766931994,1921986594551649649267268345641602916655133,356909400496916180094762251680888397855,25962742118342052648240021454495777,138253991913213185178547718289151762468,566724052439606943922114003601886638917893389679617520625773821782143564498429136668048473747723490533413,135891329296598717114857754204587539420299216394726938588354265706498475050980481281075502080846569514,156867321842132405853503949265734344748,4660951425692828107193009601521544854548626785446311328354552062547906974780863316457800381517768687448334381,38182514099434170886295247772581441936392670501910130779571228444721315288056077260053016691556308975792177651758,38182514099434170886295244788642023477672817569616641898646187841984410503969772617269155332599326900591924453423,38182514099434170886295247772945692353684994702707529887100638239716766570378353420287731518382353529268154245168,38182550829008197860077978200712260187514003666343227104895209266738481539164489971368051069438625901445422096433,4660951429520617016254363688521024066599133552171266834684818993858471206438617534430211154917120890829381682,38182514099434170886266729269277009548477236463069798592845917682205443462869447453996770180185666815381586681907,4660951425692828107193009237219252706246108332497443997660864884378359699374496109053296557837670129393049652,4660955911744164777841549648162810105330683035920538504365438506793672671655441104632184016360739992659664949,38182550829008197860077978200712260187512899346468074559275405541294134954371963577416994343391338217554015526966,4620119213670362479088226972097009241649635020337020311597949151324264142047208666726983817249381991436185498386459369527,4620119213670362479088226972097009241953177034747290478917596542364190528914999951050979163910098529398454233906332934200,38182514099434170886295247275258205526606028346527882632750388344265164490708359819589039798396811963258802118713,38182514110632894597184271312288377402578372836768992445576457480875665694128307370994215252608053198697147768891,38182514099434170886295247772884983950802940669229778170611154831589106572380072606713733229518577711312051216444,4660951428153585313268462862693495973469908662088643871739823156669413238386537362587264951624587184703643710,24989711411647997950219589423767618,95651886665602122319208209002735127576833144384499566295901012860858080991593953957468836798761445109114264119460349420752356497313906139206,25151990495518135063633940775215175,34238985495089327422093534248935496,56670296388592740950469748706416268903734861754302091775334060082006076677718631933137541371971108882767665012813,40288013329350044786766,2308629783948037376709519607059730924838995,568963797081644056053834127977572644624541352522208184690610742616889705869792264202414165686050260885589,153389335094862812509889647783457768310160989539625050663953623197953462369576169740301251705584853085,56670296388592740950433080068699362623607989670958375411936303842720996516227297980108913025241739257577832816737,312791155337426094369593286395727638543385983024130500316621806630777709184975720849126361347714276503858349363798114,38483182629838483195227502305046907053217375083332036983918768129606763748976971274028390798131930105418931609700,5013508843535256695008771026994295150788182948039134796782602584973307811095678255966689948562507295260222192562793980009,3723877190198438932060203425901,281815158995071367797147947480680505456,74556833401701907201503267245062887331428301922333821218375405959488907979562747687440743598935705071546276094066,30506011848043777617684252483952756,167499928754901619341197543169636212856,281812644075325389539402783025867792506,14986306756335528023519849555136317709618179385050409166540765520422395489416829551593697707925628,1644371352353842661622060278140493871227006,4620119213670417527534500218168896322466006831561592305276132730160336639423678739596120077196154288690502811837557481599,568963797515528646930784028398136237225163028783442936049482896059430104021951316928333145903874097389697,18824324433768419273541641257099397,281815159173334733749390673818695245959,42269215117471162128203851665416328,163707095507465858256234090525961858784857899147409,36347989616469513300632329734070419,329669071140211768447159828212205756564,285803573664171828623017455461854552213,21986785683805287798545153555275928,26043871829302538359198280382488730,47371563053654512607387,4720988349533279114104051131597103194284871344727547530801287508305336724205407169151106893595377756594266592102081208476,26044713632156326664020482336891039,30506011848043778176200983613022368,523346077309954652229998569068156478042523632696948130153587039111624993387512124601985727423722082633409138935308454,1408686131366207990154908105774920243849313230021227485822390162090898973556603695818179165958131454080671374802370970671441265139880,89890825980938897882577792926749163330785217093802,4660953671999422600031369512018680483191575804906818711979747246240045676463230659234957503511435668936040621,281815158995067740428888890052562919598,1132574708316795968929658889488231364567216,25962722379003040868005932969009329,5713745063791521862461891206091538400861889366865962901691,388068877769407265973051581,4277164151736871524389804977011372344985564214541734671276150073037081930251538522237731556365133791864169449984161325247,115656872675160770563410820334525128897,700482399175885653210298252422379993181732085902188749,4922353070082393895314600861903,2308629783217791385889254972650641752858832,47374355643907492683985,2308629781919707270153823796044928323428562,253903155390880391863800549596955648211,4620119213670362467889503261207988189165965631905069088320887588092191296710139230509921261544172953553501826591737618645,44541984052677983956524303715147990,27259933183538540721725329943393677976929546993379346018127453524852676291134871150810,81323718495506008139652034406560862119201372373939302795141953528466344393760995552796455763571455276820193976539,223313372639547728463554326092156692494577177045695883509695930142413590094662619779408092,28640545140307069604022170619486432,159521964027565905987051476491411923170,1372167394161502943310816401213818531258598,180786690877116401986188172019386982698,290170532924128617082429866,233962301564946960096539601562290135467,4660951425692828074596950956771115800934957555546504852046762505981887269762902680029661917812822138362634672,172477532835062244841273566764274415806097544978866,212690515951475500046591039888205816243,426754503997075399563649460,253903155390880393044806541060623802806,238297292897622551462995815789189019739331370613961959689358557747940504323605410268883724220043758702144416901367293461164827063,30506011840787713996911619162808765,2562387610757255294843841116687885477775170600523214160432034786666766370677208805789002065483887911018463378847482094022,42269452840646544884311788559409607,2562387610757255294843841116687885477775170600523214160432034786666766370677208805789002065483890328870102608105831506380,44375944290189961399212390759901909849296551023902843377252265895763034429600502318390872328325584783251178649951701055939021,9321351819491303499381248365065844351772216682903974771282377781109243208855909933605317822581056602254713294,233962301555043439782094427577488286159,28559851261625537006045940329488848,38182514108394790393190742957642008419973343108595241095341896252777179410190488540692274334171611769160522113494,76510729041344150196691461925259126197215397568689064977548997239133888219594240075979692703393082528196060881376,4660951428153585313268462134192661388821507067290428812920233165766848593834216893157611299535480232750457313,74556796703484306618181277261371120232847441751003406233335798069633851449595358238909040944748438192314646634980,2703893177414832305747809313255,666208711730394739490480232410635614431181910138448588018548898523051163522244441051005929818453253951413869117022698,171958921685576343014533597610520466508107251892643524440319293337730257488714463893740243188146856507428905955043099949408559615]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6435759446158262741952156495339921880622313660938932657404866046794292329660894850153949433966082286651382699609184599038999683379156481947452899240774026184516916837825814971434327680412462448007245872123966916029275749355397834727823422175664139725812147420936636163468433139414511173673599892240112391861004094979001669706622875111922357251874715115216175113627884809010798308123757647882677342505717117442290921156467385184878984091697800849755043439214227034043169376358814662984591198831865870578548393337791156448886088597460215471216350720124943392836818596319186169335246796956417308798643313805997223127446614436081597341615896975353032352128782561025351414893774067248771356190341008655514567501548821194610508123989490975267636714819693772581348860862299727773164740815507099474031409677994651319824302754586452168211106357057312860782108850732523683396138526970351729014034455794334499166896536787839039582193449074832816392257044972235308283900953254976262342625665206280298616282729222072085479370442472810260558686735466538742472012611821570657929125208921850078496513563316073876174961852332420400490086685938188258568470294857471424056777686465528818189570258716949631238553206589437180565876636352077589923569959594316171682455368639976913103784305994432990300593480743556250108702107977857724867492527657409793053753452517601691527647640711063141253679582361088502939735279829196836057268477129916582153760561486926841229380591001666727195816023240140407877566489463091497999225459597435720652022505412050876465436699016613095908598687235880336161945226692804161003672474195423813211053137749870716176268725107735999327210670996916142736710841879617109639245666530113342203284611085068216805038185102638028489020540459561882934568657430599712517768497235515550884812596769658467248477450010836161529585543109923368429295312484907378362809383200184084544523878791561860727355563475856390538982133667243002769067368329438505277931989955741821842516845373121821159829302384902310069256292559251994636206129414234183272265292195158877948059312530965264520463056665714074904619636194996078089616860899039026823081752171871707741332391753575606280707812440435909841546848181948161040887362526027860562543155354843450556269115015434031341528650648306464324118236615265026167681587964922959469779616446537870547298335514989284149109865101987578786920926971524738420416343699988279207623319530807138470350032330452046774719536525492393582707952600381132367544154002619159434793247230450886245987618378226234900658355619849541011732164059634725091838205251087572573614785665503256901189158297343546956931344802646409233534226145943265338067097766806537735005068619676883794774420241515631236414288100162989439683994489188272201530484394189047544043930329855890770324045040314436282378748930295111341085806361498555951660153330986957745977729634280594523333352846012591253216317409379034266676782692938162447917977231892541559375191136170807520215862773464385629101334462258808493284772871970932588218978407938827907440301889256078381477869500549645605613729820711600601231434689198253171844508463863208357574643861092025238682711016933924285517834070267301986495045446598438195986110044651552136431892192201700205020409569532118051059991447713484228836926713598330658464784751107759947398667745495728)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [233962301564917944548577174166419579518,44461359549411616743750903688962700,44217970634167796698663536673530509,138253748573827632040485981406441775758,3763488853013203693685460869775,25963197755236404044468907309572752,250574081778457597195904783995239506577,9101175952356189843933504302375815408406984965749757217396098969177056363659777285911667236690403139302564499,9101171472046152681887956701197204598605926819828216912332545518328953817146999736851274985575467398677504660,96247510111706301878821088601100970444907757372981546910965418928010081417418840626952478019194823318,28559851261625537006028333647438487,30830530399284352705286530546442905,2069001871613459173593639282677774916887194,34888131550802225155689387042218651,281815159173333524528423154010167714460,3723878398533656487157964776093,5890273409659585285849265333228317714537786061483271117592941040130561444564982972624143569012408912797868702,19983776307063703390506008487597511636887544479,10293784026564443690813358123748739907620168645420748110521497246893083823445410915475955480438856781400646305,85508105368150104151647735891403807691071281013411,138856393785606277432975212465941412166211096683172,9927211730408448259234867481269628347529049277320646656751733167104567297499176777205420621166237173567824549,9927211730408448259234867481269636489160283329612212350553373804839481754038762587132795444515011677419053734,1034939117892725394408033194046675948279097245404394625092412559772060362083993247943267295911,2060145019191591904061881328296,2060145019929749903983484871337,2024938602694849924964462707258530075998264367960705492008774108903470825732973798942166590122,74707103424299607929724854679001462373936374115412719260131533937854342164446173987047422020623992195627706589867,87588520700018228645897998331171190035591585080974305145954988,4660951425692828029768234183900045371057587265580828671597852044057640946470091359729980001909104782275093170,312791155429172772188614729279391901457843947830566232361654769879498828033563594626930426708581677492693605843837625,329669071140206929201836254181430141628,160784092488722312939297649208754659926335821193918,297775711729788235933144672971045413568,234622859526584358937813670010551050948,170161711596484910754253942039917306567,63734657391054497436936011380795303958563028223238445683621052865923002710846256726405281744550992486916617511624,3763488853012987520906568311504,74707048337773846277700865299200987808562226743596831320135724386607625789708042501003039299816162761275031266008,18824324424095979590810715439768283,10074257691966647639070595239315796561351803721442158796468162789285057581757353693679886194580772499391095516,364891909048585995331683781792820896481,343615579006593158382684746884321714914,56521787920759921922717447406243981745622640968730999334517164303575392301217712592503180000177858052781231940327,68633035761546737798254811354557411098719703379093460343024087091702510327127880544660338211474481901,26936278010966315509361283783074542,154206026144849753721635833526206341871,116206072773551609795660876823959775297075793818708598183609912404451567557510059468580051056803554032,4599941691206930365614040687674188357480554162993545875445198012157111637697517343692966071816682288913002846678124700406,14986306756335528023519850548947345144034118054067443891045554805748939655904100489587995280515831,281815889340101017833975168745608585989,233962301564954213651421284744607834886,32291636445128713828308099138691847,28559851264043388645261990043362056,31072737647331994195167918009254646500125540099276398475725784607473041095247534038572783556534204596698792511302203129045774,1372172710181703844851292310460895486812943,562238821321958075083877602563567092332829820799888870329000098747361240181735021285426452702307147424528,37849741464307055511915854278517473026168695963102490202431611944323973992156256094977070606466793871022527441853094832481041,3836114778784994564571212357823830638083547922,2024938602391285651332079339601584044520681941655388393037540382771358642573962661442010063635,289791501119667565757524818067067642645,2562385144524194565075708202153800814886679925466532837635128503693103945559156648262732607026871737488687598079951610647,28559851265248772635991076624147225,303475802705556403893314331,4660955911744164777844533587581268825183615321181896642800011032923610845173331363579863645174915876169818912,11196291815866810011968004041531986138970039073,233962301535236399153582388585734087458,21905626349338176376777806958404389,87498507212574254181331079692630484983495079649408697165262336502369863703104621700578559187700785958,1412935948984829909740118746747553524223932918770443047,29089025011917566897761720413243365384322274272573160957687404470250874015403341122536587211851049442940084990591736536474411,3833339953940849242443044920820076174770714192254412258931908201827222207327185239670269187914698684390521666887762420525,38182514110632894597155746839040992743793459904004769762966242944139818790913951003615473795912256529453929308975,233962301564954213651331181950702232369,233962301564954213651403263748223279922,40242806535669791162333526314459955,68544527687098608882677476703882785042046289899275984348452583734666323851865603613151543956098193082286700864315,30506011840789780032247877854733120,69453588510942875143413118449416707643290532309386875454874922795355634256945679152844144264509236070,212690516020836410021160787351937491815,27098339224645602340964829340574571,2595457130989980340967360221290256578254024698626544237287812071302488738070546605251436351556064544677680052872023552887319926252398,16950243382032016258489582540312572082906768242,3211666673355196745085684786210872366706303860,45367528243375334297729860347397509153863462569636072914777780834270038196942609463341426021232036623798508246645324088714102,8141538270703694148443032259683362681287707796082877309815,16950308711590272831140363584301844052973495161,2177945404801116462586411520497713007829883,233962301555014424677034017337763701628,22068687851214777970012095779480446,25962752060549764190503218990457728,225985959965216787201858560815813763969,27586176753566502289896292148355971,2341300876746955265890076960502016124560261,25962742157029449979516414812234630,36347989618887512621907166960296839,25963197756447100751516811624719326,568964071288992016603691921198954831223421751177244199038946978379393564588860949597705757385582945870815,281811183622982011441178835392545432544,24117587160325334129343725843839221607292303680482,40242836246230291163457577316525028,171958839053580244233458654700780232691981200575054075868200127279666955494173559257762574878837937703046736890842501483728053236,304683694895105715255911413,233962301564917945434038917296322028535,233962301564954213651349200759338050552,1372167387265444056730451748365685505401850,233962301564954213651349196348943279100,858201194014602454200809875815247841942990212255125400822470671326120443298712770085260793935147363474621231719151631235547518466920611977066820315673797631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12285032798164048133336709040932947306689078512830030977864008819150215872324538473959569892175071404618769205861693291118408776010911829060195211464511494726248266279322506759918831449590430226093264286861844099058480073435510664943177530763928563535281559833792119687349077779508434124369236426303811486838683817582564458522423815292067498631564533566803103167609765485130422081122785974508277009389578851633452130361152372724635126888364444571903921257639416238058773869791261614468018741467637116104207027946754080933988777382787583630104704614065114530640007899879251719917308970747024774392337904490154521584833725888853244272834260233457378965951063172882349834803303976077832019685317187071732199043974913282348016523964561845532697237252833316430297226355786272276319189501495231031576147995190196060663415563237058288361615831101515722396634662554889166589206321150433026874490081040463955009911740679536816737170163614864447126282312348663939364038820022116730271687593578603852488941906179734392243418901169809872411988243989198924399145010357837566453877963986769270416040903317355951119882421427531648211924404530818050598067902455723611041088349158118516016388054850839527759870230092397111666904781342599342885602338256444698543297607441776196193623183151449996969299208159864264504567818146955269832552074631676642534208192622188757017793540517859181834486576374744637507236901217991679314137027607802365764218226247913783822342156868863392778029857522295413506009761817848351531979960280288893842505635415321969828877534156099829043806904293960169672304351500544341351755295365328820641572701306455199847651066556864132166482986476268020231170004990056503826150234589251918105262019594038592309497198411735559823319249442590679050580804589481009851617190811325916380308964626919952870513609722524971671026940128019959787558697455557907581404762874585367062409553096212197559158171441262232711781908293106412919603367272831431516826628807386559738080750819458825509691399101879859850690635636364980485371720640033206104319272789276439134155957571218912639316241661869319979871225161318711182736864015301769392714637880557823999339504657400718896074313843900803082663875645842223468295406718739392265835816266060399015791592498378824131900333071620961886930812763869314191651795993327989221332632291482642276789471753507231553982134758344474216029951160895685011346306584408652330277304802055349110692985315227758519177095028336122545016084276346774600643640334109031218050193435111018400591835105841045732226133440542561027477266262693913363392183548316929573889195897455988927156969185719345290129044593866599971758266155111323875710938387359402761828726982492012818766964520071650206150566394720634965828683427254944017644126204193934229185904246406799987696118705828379556195766928304212676071758219369641181908005152009184921016337262982344165044903977624646142927807131982187155343206101642107409606165922359970912464111830876557244801764791387802491008301976626163088138214495266052543084186995478939775454115892679007204796028977197649340339310868806133128770151598711223356009176080675060284363670680985228822806128297536614150971748013400415845375414503037485767520501872131615099661831656187088289463711859009322031325564485808471487317697)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2528844687460418596938015860603726556668769789031887216327744014619254536460180990143733580490289105523974035955537569062209115235359,82526172297886210752331448472116869275683890335164320562509877310716645637175284326228777366082251722470435169322,20717255137114678619606764870772790374081710188739202691537243833750372021283770078621343770795670748250534624907604162953198464789914677,36348464991490261164546344451318974,180786691055414826935007816193742939328,8478225339785099276955305355771702993265118467468681917174860512903236815164430039299612863472836,312791155337426096830383908004861692316133057320185907242819017879393009830810116043291806998253337820190164230710469,199441857291877966768915554985233707747886245408722299145945646299684441936840581480031433,30830530399281401442425111318013130,199441857291877966768915554985233879399361270678335855615385027889965693086418235351213260,233962301564917945138836955728106529997,83127399199076312058671152022964499665176686827088521301562825335385456590951605191808417826771827592892307580110,116206072753179757091213018749459614419407606969845432536079941701881451881536373014587277012879549649,180786690887019920381739585985157637330,233962301564954213651421278145123624147,2177973983284185192088931761632634967270612,233962301555043439782148470785096819925,5516518345920857878089835914457,12775265998951518836801695870511915566751999804931871941850,185631939644418413812698728752427894909058838602971,610769278558225062052054149495548993920812889665474410840666407678047772034806120761102172100050735376164092532335836,289791501119667565757524826864502842589,575683852328263663490748722425911350780568712050010226097452359485371036065578555145227960146735784895710,24487568622627189143082147351732081937617265888,225985959965216787201858560815813272801,233962301555014424824607952324516160739,69453588510942876296991347927208567484355075325888046849819868167726353106251453394510358505760859364,4398416442289412453340084308875628433206949458891641402714928515702792970923611933909030966273181705496540574492274042085,999812545012223927210835572253728060613262038123259128,69453588567986350900775357838801792858720647512658767023575039964414287913372811197108477653705401594,233962301564954217783582022648610596091,32291161032627871301385623163086286,8478221253777206430990607925630390760665176917865059092336968729937158904924133045980912827868655,25962752060549764136460023461881328,38182550829012025649015558058468112921508114242611445031428575955467383228453338654037823751616783618143066105329,212690515951475500046591039888205587954,233962301555014424824607958922659931635,1034939616672985751581458173311975463045058406307958424269813506885231696000864875284002874868,233962301555014424824553915727936792053,1829383148966739260681698002297425263696021650565445624733686504186301817477785352943172429302,1604408734238964923575778960157139717014373053010912764,625545331550389954319371540887869975896569437113293293642694616949130371430324056682513593228331403137061901391996413,281811183622982011441178769421579331070,4660951425692828078671022909440082545386287727316955817466033390410952704086293827532700049213375100754175487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41346018218367457175357673600131744337741585800601146630341975568501703750661626417518132053273366817807224959489632239978384450972732527787432809052236741297721747312669940803248043293378756510158027611965805423714703087032963478648882456411368254895673153528476655738767408635919434086611506305109052638007778768994443026793283242708623938298320778147447517968099961817923083387397396971707317477646972155869121671431155406093506019651610135431205971526416999953479568836078590503178797723080788043185883890917433474368566800945228933317322880858044972190035115473442408999019819169998456080537659622691683009435302353539395836959516170243877607278435120510579307920757057487856955983419737958177155453752158438211829448407225820384213703323728096735279196009529312302889615054449434060418464311390330876448077423809647066499000777013091354365107909773151444060641601358993663606251598608849640288458618276363981036516901157517981642497550111177068525475536767545499664033878310695040208206317518109153865941503374775208450515792257367053582571896734155133543436318957778608581220577423064722088827603581284672139487422797742336373435384899949923729321455834279503464562036271550876282207209607868594358164874212542839256173468350582166377666232495719114186802284382680713356138919057811329986784426775600738138082109682104970342544986601487661324813966729138225030011145845975017649403178853437765076883014514440589021487867477910253501826409253755031388180547356058680554432142093498721461494773778127476618242964201956989643315025308201517733943264849672711311881449707540719032195424150522693392189980887448370535493620640216705794209592301699355659961337351070955507521068735472922316031631366817750534576558902419953426054695504868235288774874425558671553150631513049280020956683588377539266016597113751018070732532287597500595437695963694162994941141824582048951546657898667766562599998397901670890698571364255704667372465248031717082597156389907539219067620852425904550412905907838273389565253671904602003670452874831265490968648692640858553201318423373974176864145779823738590691522939948080602314873130790201332174515945845398059092740257241992496519049796105896379132237487566721228693786819737342658524059781126267714349533368467481735229026337178800851982999603177483892214381013183871840838913957746459637335502191646821192330375880243059393346022951343436368006537913519266975617106585837099748502584835032537544735718952765110010957700814812257759529614690784546386694421346145486327389461374418352728931916036286171808996676008259477843979619703444893817537461622835003745823056338498053775713221316873391463726477895473461551202651304612303323752890944210757453448960116031258079288911614831840615039090941700513309575332255067802849785640452773902855593486548646932538559868403867419963697410933199178784286577164028553208505695685230316641202113029835246127614115385951001191355351679616441957282645311969)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69453588551685089675232213636751152746113471308804165420150711881366261225367842158426140404304946688,225985959965216787201858580607022573174,14986318988000527522203315012320467221393223846019447315504948158271440419710923874381649082951623,11329720546860989221661848876446249963959658440,1005714842826345033416527748345557207578530547819183896688284933310249635321881559826905292654676593977320,67492380610018392253648358347478371898195224545222483886213532496914508552124597451375559825477378775968334850047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21578583956564503638216337009126347702402466334289259890187158130117728310936516480165134627186352100871585041615518508996366328182930444516515482202573600096487584133087375257354302746235798457007985963667852194173638085606033898503754588857226509338139183847198971686270847951781807687711281173138700267398147168994712795870593165669395208763236140676574833314497127756083987948697157898280400049638053514154483391434064290282233406121617986123627914779581467620745717333733534660920813851703911835491517698657412364018805008870562580799272431153219423534195991216399519081619439537559577387491476817936000159705676694753813363941110192916920829527011535349900957102434166108629686274641459972578118156678129316397052637633321382421504301738881993354797530056519263969573658803919371181328094662721458554040309183023817824897715695382218718150736437012414844927147855629052705286271155280065165358603630342059446391153266902958066243245253876521668148223083638952346485165611033793256825203779531437153178765614493822746357248616930465892218000589845900112911150728141316938235867540068539173211549614162703265224267912731221289411035131756076604833425427273601473473194732695953334928408602902657857060761553233961648730055082458971184207650295542918855238037835649707541746206041470026453491826939885165715872439188870769146188671106082134014951057290379034895812541280664796304974550950441634471753427150257126829545164886443780761341868469853776570669342855701423548912537710328560981529838708025682305042214497330893260835109644580925617416764226400960618388295998691265694459336495640065394609638023229029653295921023890730447461248224876669425909850813973594395306468529461599429146674518113405974754897868148358806446874243938098117085272652992069221066150327117373901131723162028837588888138470618236495759004601431253131417800250061733789358180392657844777464479599186111081656987780896922619239589073583392154430438189392992728976775399358105691992579054140291116060267158421817899557301493847137330895988804587955974995284535965100098032245541496220931007306303886197873629161021743806940637818341950284889942027066181503873734630662238673862177605451076893337315585642844589298943211885121670900392601467333540330375507567834979752323503652110161804467221865599940731562268105034975691322244679633874937702427069750651865334053653313278995897786091891729531343350764400339252900462063996809689313634776264763133550459069902201665795144063159268455776205099752530714597245358038466031816254112167684408657090972120890231269902506190724873294792505605681542967729210195569538908876203621462310892186790099771754080317565542380775469334008494142914038043531402088943452547269643772340056718365305986957827723125722992641703280334473901017047855793389196013993118818194779545304885455101907298903729014054359835251474)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [24345929845199947115346137083158399616965936734801136736249734910244319863327058405399,24345929845199947115346137083158432543501699572045706676616252383563540446745302247448,568963797081644046602567649401861007209178133005472249950909673346879998348399824185788574451795016919065,60127351070435823462028990015659603340702577863768075363693000794007808620568515429806033382890130674325934680090,40888090232352581659015770458275017811403978771148772726161186157220816757279941877501100304463895437769477040155,60127351070439651250986937746562618886627266358996230555546852141914922483880960193571198216826601890415378540572,7339764534965310481204710695270947673425607634575205936909351544688140405700972238712773202408454461723879453,4991221952191477253297823542269899635181149752337496670673972919582613787219300443981151184708096938985236510,7339764534965310481201229432616079166930519955546365509278402557102941041538446387932074815425060734408697887,4991221952191477253297823542269899635181149752337496670673972919582613787219300443981151184618020548391315488,334955235183432348950657191594188945911021394093250746172712436999952930875637285854736734797823545790447529253513249,492563259969010265800941498432489167932273304062950954668914422419172112620337952076430124703596985255161029111949346,492563259969010265800941498432489167895217120525638857048551261281869903020127173575982107712989034759499766355306531,40888090232352581659015770458275017811403978771148772726161186157220816757279942039809904407393262858707910371365,492563259969010265799873492690323015525838007006957225443732365236786896859423274671226093743998038849587700744431654,40888090232352581659015770458275017811403978771148772726161186157220772144900509318223228918997506028211919759399,60127351070435823462028991010548976472570938906981466034565902099961515717312307606768338536178064795132561041448,4991221952191477253297823542269899635181149752337496670673972919582613783894283323383823765836218558379567145,40888090232352581659015770458275017811403978771148772726161186157220772144900509318223228919735411819957320788010,492563259969010265800707874850435318392011348563784731784719096618586098698925477326733177241590779144994476680914987,9119519460974073233608991049682795697624364327932711053507400309677523257184342601718962450230662690043439148,563979396199979739683434763161746376972704948412251808891862312289354116838139027604576960799865753665256302200334381,40888090232352581659015770458275017811403978771148772726161186157220772117661968985160290334654674533549915351086,1366734840804053956537292051786639048026160,28559851265248772635984466669250609,334955235183432348950657191594188945911021394093250746172712436999952930875637285854736734797823545790447528985077810,40888090232352581659015770458275017811403978771148772726161186157220772144900509318223228919735411819958931400755,63885019202873956626652175879755480825021120026044792178593610012698059545217106688587454060511303818368117745716,28559851264043978941092154455795765,69453588510942875082675060126764161111369129311150564084424447835645205947219787187440501106919188534,40888090232352581659015770458275017811403978771148772726161186157220772117661968985160284289730302445639834904631,2069129481395296976457563914099343244437561,2341300879505531342716954443364465496205370,5003631275502838689747557344024114081374307409781414020866820807124222345500760904996645427258052097515475409915552573499,1484762177390098038750675224281390472106232483975440445,308696861262258129509035139233853339437105687137681538629171461571283504541726934903669535802567981572791843265109394492228479039,1113221769597736690606189747142806467258403378763755602833297171523733971571881215603357726423690014206017,2944041401406901138835904033671779979748288578,4416015825037921780944661925077989312310650947,1229688496190982509554326687258980560632917689301985652128823393863520575490814014107880735709902117120068,41216391921714895419078755432704070,80719372436196793204021361379822173795695554800633877733356841034407081823223701078645435317069572641191094233161,1829384642089908144799436302556129239496811280749975156713343163061394189227560215762278918253,42269779647145509667787327188379758,26936278010966315509361283783239794,48253119771932689793712356886560028471504273526910797736832500186202692634928167436539338524252858816088326121652,233962301564954217783582029248094808245,2528945550554058747860861641757392690270835639202522355705424898729951627599886543898812591902754577621772281129940616883440808208567,625545331550389952132120816108340831948296937579922474201629229403810214891502335625220323652639066305073869987358904,30506011848043778158188784126798049,1916619174420104947247400488944913374554460,233962301564917945434038899713799661934,44707944967666227636220714019072055023646068540131525772440489922755138747612815689489203817755062211617067571382683590306243,253903155390880393487528398829653043652,69453588510942875082675060126764161111369129311150564084424447835645205749138498798281502805700225477,10714344916158707357406938778268111308152327988163102402028921945438257380997562831143775590525382,13384316479394845461707299129496177139661155413877545636024778753307752699196209791009708380629449,2867197714562560479005915642496707677415488977478139310161345705958501288133035092222577698512213911381332013600211748145743819778507,5890273409660052545260954318174957355714527893433320388897783621752730420262165564019033299309209474228660703,7780266332954150173850223327931597191824012297973556284578396832155257604900803271405746992802596920919960035,59955234980063880391682474800457219415218328805076384138567826498756919280225040888878839775136237014458725338319463842728344550491380295153771628956161573927365119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 89152294039027673170744382876406286162488670391829525892964574262412440661629386204331112867074485722631561010131348072742604516990086456083432118836210797570955357747321748203663576198548292724922083507820732919476733254902235373653666550728310082853346594326075335737921323663909915123819104384392583027803591099453508565796135936108274207553729873399259692748006610021101881088281923900689953217676526176970071648166156289700540550855525099419624988409147635620139748554957557049541895739360720199495288283688089000933726265918727604059158669372272492394272298579048375268583005167813886221495479810401286069010828510404128233475075644327867391760666913049881607744464305407957804050181342702194567432012834108353345092985782469836086817706450078041789160827830530852586032911002593414021248527380795489856203218440785278427325175767894504644566504600774094617842201041289210584105892848534048587120155375073212117993691743932541121867544407692642853875832783852394746002260978831567349669825576112824111757313056857077852158151246539552148168521251415531924881789654227072222981258162554970234353268820271323259976988428499265460574667816687850130342155080963760612920688364794594992472048361086587646449381535677045475616791734772768308903801920631196783543461072492170890308376252377818610003039309234953239290532272185251038574377327878130078495863831119910911189454426721126188337915322368760126336200771469470751485888302832874281876702739298393743874539325471156368516016633158695514619774044708787578223048477099344416074611155621341637552411997442506325607389141164679183921526067999840269595638712958052559231175199000242704964677169041763140074048566387292363868523196710048358134326644664568619994322174853253733374260567753989541988577041117350924574891352258304051762217799892166400244642092494858835306729769111394895142371444288755857898272610549702400011763182903347151034389770877548321055385491935402237886343366315968282782271620185130334349250234672533795029609015126223461060897580225316300996922068015594541778109888509585785182132260913673163786555745896810946793701094919326811457347702259184560270576518295211415796789253992446912469684476193841407135873947112663614215052977117331993895024084494148463163409590286361066663561164148972021876716464425794578473628739479780520904099462841117125454467651912343822951994063698701974680698034510113486751935064124380657298923257746941569721549533284716069958627236579685034972563335398025692278161251391746593978602916954506653695852156915399194726848668328470545942060896464291053753732958929405042205178571534538617504920148315667471338185756731583635183538891208458371262420655140542048896797953036143384248662745648185598390615622998816830591070181852277129329851527073362033020941788131631717809592984241226339946115992835170226469231704467982647155595768836172411491863276846270075011920023674140767510412359223781986862025833989927406581533352196600801836506716731377127574450201718823182299614463051568215478508483223798060413817040128513573422592159587411065513990337040247055778657886330863394720)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29089025011917566897761720413243365384322274272573160957687404470652657593268544548722055344428795313136903562768525820013249,42269215117471162128214846781696706,38483182627592176433738433217118329491235196033562757622293008994368336164714593990570900434033021908529608501955,38182514079275646952932263618128724603060448166803991488276020428750988975640393713889784863885881777955727846084,38483182627592176433738434212007635922336696478192186654287629058610938614291546311655330771569378969247010630341,4697654129344748099821586086066603232136160979547755118323085021960229518361477874240728560091877560799046343,63734712477577798431959809002130878508443214977365995861992000284352876511922075511128279763878690154688249178824,4697654129344748099821585782509767434443617175367615091067143806878942358427475686447988967635070116891306697,568963797081644042625013889911744377258922163115713725781554338838926215366331351936312619528459254868682,573444107586028820779002155887899254328138352898910862511763161411416001351595538149941799276564365552331,63734712477576431300038723655974099222316275485648063363687549995003378746496231463166928968170036188141825665742,53062934981452133112476328761318689438863180449175601605521355453833773691473552453070876388695572174248928717519,38182514110632894597074259930099894169001927020473329504105893679922991754803507160278990240731598496077208201936,40888090232352581659015770458275017811403978771148772726161186157220772144900509237093590504390824332422914616021,33055360824658757878022615842920756994621303324932152342013843654140594294752664918129337002666027255689558653133751490554583,281815159004974888111431009471082801881,46030783411750552252486922672655658201038621706036218812483336163434927365328962266702884643381860224942648841001741240609502,8378056120748887288677753715652144650726056326969463147691052291985287458477574348614081503406815,135891329296598717115013396868018367585254318696747510111441847862141144550304442777591669650011040481,74556796699002082770026141296268341867148607929756114084191180854339717418260199558494309117624494566591567080162,13364630300459275581077350427249839229243026060363548601060,96247510111706301878821088601100970444907757372981546910965418928010081417418840626862401628600904422,233962301564951795799655928293380369127,367550364733101961323340660517142538984,281811183622982011441178789212788632297,2384766726459776369005769422200076659123887042737160624177195768964234827166674735594223058994834909635539874892196906248056262994666,69453588510942876054098450849302927727365468628623735310698139054060104980986699894135271332734151403,4287430837427688348561760504467391961198022538714532237892220565422459279591100570136733073591220308892570341101220768493,790699347577275829201859800100787594338052229653142436383780577088054175732375668824853001495554199497459,568963797081644032677274092558450572207169299125191840802499670134879630542706938431496782319719219833699,7339764534965310481201229432616074643470467212213707885148334250568832904464489512336748788267465084722326373,233962301555048275485372888293210631014,60127351070435823462029003940953123127023634946928145374694350742032211294265747811356651437653155020317067946855,3496198981664596182971603921773,2562385144975188253885250592233937638539493358812654099042634126397682828870581817422351043794109226071602325093896792942,63885019202873956626648084898569836556147926887563632322296310140487730314117868001359303821740118614562866047856,30507051718886589249034050872322929,4660951425692827915692229366238827087631612763168372120439891561822469908714547835931083176604632245459856242,5070913132336810586925625682803,4952060006904763897976054524788,568963797081644056551460743362888082882086895308789529626894963325947617754192859690218057885914824289143,625545331550389954319671926292484710264386659160821511451822834218344252956614635233605121058454956694861867374455672,70273907754908035277016199373507048837741200292522212055827080818152676321135119134939684062967737209,4660951429520617016244416131041576457335603674192785559859333535583810677069379638232085634165231784810359674,8478221253777206771886138689109570983888616294443318727478457790966104810926162679516460010810235,8478221253777206534743939931086002756415238996650483443981529195734229658117030631310370508221308,76360477402573207208440232951180673563892877067017775514495108321535311951972900995918208305909872201892473449341,568963797081644032677274092558450572207169299125191840802499670134879630542786166594011046657312763784062,568963797081644032677274092558450572207169299125191840802499670134879630867235395610237702068683839482751,568963797081644032677274092558450572207169299125191840802499670134879630299327926707991020274551397395328,77713237930246286672322826215931822388894105309176921855575994827406213649681886499710313896989536844988545084289,78915691732626489285002240281487962946910454774217981629378127804830704670540566022763727784162538420940895792002,9486479239532017416055032497061990037706799964499135919619469939374447881838937712284707799044664493934226307,38182514079275646285350742968228471500973104319967818820999987478451489590975939425503469049440337770879406680964,38182514079275647620501552103095395854993030630113995216293090621568565577006511953409047244337811007593989122949,8478221253777206534743939931086002756415238996650483443981529195734229658117030631310370508221318,69453588510942875082675060126763985865132971084618144629211385514511673640326841666314911468979596167,625545331550389954319671926292484649555983777106788045218638245983378420381400914854245081939317152354102954711690120,20991059103942201877100201592043936275551681949421836674582693324756431319279288751376647161668601185391665813446655584873353,44045416305794837099736433105885524329382348682420702767636916254936599831224860609910469464463619579834485201039324711332746,4660951425692827915692229366238827087631612763168372120439891561822469908714385487522571134693860874712624011,69453588510942875082675060126763985865132971084618144629211385514511673620522219627401934465400941452,8478221261734560716704839681637268189334229643728245378923577501098626291256554536525933492415373,38182514110632894597074256946099722843237752857889757387475356796471943530573006767142545710932353931272951802766,74556796699002082970295297766558050628017368341642194003679524263902229774870933778338789106905122678508827552655,610769278558225062052054149495548993920812889665474433878533752759841705410367407075336505489257122057890793305254800,568963797081644032677274092558450572207169299125191840802499670134879631029573900601965419874245987642257,568963797081644032677274092558450572207169299125191840802499670134879630542706938431496782319719219833746,69453588510942875082675060126763985865132971084618144629211385514511673541285592566130766633494490003,4660951429520617016244416070333173575281570207959600971624367703008596956690019599112947829824472872147594132,69453588510942875082675060126763985865132971084618144629211385514511673620519801037658735286568463253,568963797081644032677274092558450572207169299125191840802499670134879629812520379613598301202965908794262,69453588510942875082675060126763985865132971084618144629211385514511673640326841666224835078385675159,4660951425692827915692229366238827087521130898433571559854077297744933931412094375591862438089140444560731032,44375944290189961399212390759901909849296551023902843377279240652573949867372872932090993750841640466993671240592784577637273,4660951425692827915692229366238827087521157861673055949201140801010950481843520531349360690712575263195114394,568963797081644032677274092558450572207169299125191840802499670134879630461577300016890100623930214689691,2582562669242411154383819702534234976433928878670582257319135622686717893382665697681420645176221931186274994670536862620,76360514105272210653242624694940687300461938066956986805562660724585018509781977506196846925058806402648155204509,9761699073450825997448331004498240470602387766490740724339728164073821044016105099128248518935789374047103902,2562385144524194565075708202153800814886679925466532797190270181048501171095067925704278964630560444671324578883076991903,69453588510942875082675060126763985865133372868196009832637619987293339995194630219054180344667417504,4660951425692828103115454625453915580607568588362825873484167446864470162643295126924219294942212815929322401,38182514079275646285350742968228471500973104319967818218324601223125606665531897523845792597446430854711632571298,4660951425692827915692229366238827087631612763168372120439891561822469908713979898751619986983635124844866467,6972804756406899039329572795810902750593764739662110877874819039119214122110324951828664012580122264609074084,4660951425692827915692229366238827087631612763168372120469823846908690409355557355513172141968481022157892517,312791155337426094369593286395727638535971670589176366844515133219851546829074134298702368179054259934148842911542182,568963797081644032677274092558450572207169299125191840802499670134879630867225492089923509102875240410023,568963797081644032677274092558450572207169299125191840802499670134879630461577300016890010547539620768680,4660951425692827915692229366238827087631612763168372120439891561822469908713817589957189202114956160275688361,38182514110632894597155746839040992743793459836604903095065123528818426851631139631243559427186532633096315055018,4660951425692827915692229366238827087631612763168372120439891561822469908714060978872433022196076722356595627,625545331550389954319671926292484710301440127716762693987365549421124383469661030326610101551081383577394068859235244,343915361929642688220190325330777282014301351637341268687432999128908825522117183655785517886052568612619403787460727683726551981,109644320578830720225107117992376272664023540252166545225450250185154452444809600188793540153202027444,5003631275653145415045082670609030893104096783800062416169770697357405243744346754068038270697555613612228358582189534207]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 477066857622402462741049691989425562211178441334520536736707288007769815870335574505745726301861360943606542007333301834446218628994400041790322403991308339414008922526574459502509900863038043230208139986257394862213715758582399367226418944267180582326000781784488077319603941620313868577670434809176080519248488226771794123033115949113636862432578152198042778028449065255794588755550999230528253584199094786074662739041775206250942823898869724371992360011740240490346898605962957969915420836545853802737414258709344572149694457676435260134485276437496581713197467731544496461858789164343477747277515988098100216476236816334427192949629838297533158359817257596371339401911164310661300574768561568403107970738864165289667325628378488293033361890031430041081189383197668752824782446643734602394677064818374696479878511423954414514149247115075809340859809994704089380695622436222407020667853570215511065749920549444131334937486608946510086375087930415580006447173281203295321686697746356611345908554679400028509037957260343796757948454041603972314408461003496181394821002913276806038832847808053904701356570354136487977573491420289869700652160165337472107944310672777290968490703968235630008558306067592338189709245994964596833475041908367349198907507138778843161554876270967205106418280770830805674355430861872556842138611453470338677824276635117980663516961048454141865471603708704884350403425489595871547675350664503356349076258529040192896301461583945614916493759539789860233368653231419366086066678118935689850984660482686164308899658570187104662185206659219486626733040144291399832140480761828004431805777075513286717253093033210816440521674682030822126956275436363353102865600857883912734182037381359316073501070583912242643709035409480208548035203437140856588694480508958058565505578294072668417517162371776294238000086161168032974825773717882972770466134818002016205863620868181678929842698803358599528478262710788891385396517112958821417979672265252701234640112817108293941334635881997846096585694339119886868546714982670814759622224202063116203658686347156405678762795405891394895623721490145724655345546955707234865861626803593814183005097029939001142083342166910061279204455946916770613420194576283532437824382074241446151807096010410770174245125452679834783011508237656242018942954697438401676488108948925124936066021792122973057806273170851361948252111491077356291771671440910585747359086762584527800253134560196959468181312407775904814650313796295920274038579248395259547111644508856169794768838942128178417100199142062503031438103136265167753612122467406535351147153680359154068582717444972394549656199256863565510360571214161415653526735043061875552991353399551035431667683018844720554656460127472563200135552242010385834061173815373734424555121335322999340816721295438581863613838622740610022186538977659053888394542122101141756483452114380698215607830820864561727380784786055246956600882928061265871469467498086949448261063750378864401129317199785463422183529460846508271160994027845734845006128390802610809604005427133969713066713854849890708304779676787148880602211788127829362465224466045632641908441392512580417054034418129446060684031754719158197851323386013972901962973332556)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1034939117892725394408033194046675948279097245404394625092412559573969402288277317215219461238,434691563368055874456738511847677468355129484121616408050956554679452837157653879994256931069726799876892493145549986,4660951425692828103115454625453915580607635988229493750083654114402187711719979219785275646373415574954945699,69453588510942875082675060126763985865132971084618144629211385514511673650230361980579939269663108262,561516770812711803966893885090104004774402884294009405108456469476834211252676474736956597341476818338852247238192296,5138005863614841830040916079569233197956512745036074909007011901079297807843737624974805362863876323254840579,14585809187100357383055403464913716738709802263490623717290363256243305510563474276831962730442104,233962301555048279027363921040614665609,568963797081644032677274092558450572207169299125191840802499670134879630299298210100500485570561107406221,1677026496120563267219174400007322886516111,20991059112562293582182594168806677488693691020050669420667319946354482718582646580950892971967251599456681364479735243058578,38182514079275646285350742968228567843610294294449495151943063864295817910995657715471631301762843591191335906707,38182514079275647453497180693995368776563182132871319560754866100590476622819433751796517535539745078179233115540,4660951425692828058286737852575439885104611715086673586351922783257577634539277135339024240051876708399295893,38182514079275647453497180693995331720379644820773699197593728798380876412040933303779526927589249416916476472726,4660951425692827915692229366238838848096959752740416888664924788122048084838093685028140581841855389552979351,4660951425692827915692229366238838848096959752740416888664924788122048084838255993832243511209276327986310552,38182514079275646385491438527842962341266126139142094378697683715374715708142028547765557936593339504850865597849,4660951425692827915692229366238838848096959752740416888664924788077408466865201344212125848248863259910843802,4660951429520617016234468755590985809793106943241865440203270690371440946984040900503858176523092797843156379,4660951425692828058287732741948571753465654928477344459253228736964674378331454097644177527985997515025657244,568963797081644050083830304269462876599669236706340949067258649987202217820852888713832456052264749084061,610794830756592008049414146746094659985539637200407135600508893276062990590021701621806537100201687609556988384619934,38182514079275646285350742968228560438344779054901565451502295912731740157652582995049834929989500956895936097695,4660951425692827915692229366238838848096959752740416888664924788077435705405534407156755853358237577396727200,568963797081644032677274092558452007824335907316945420979605076669608850757501620790813140463445042376097,38182514079275647219873598640145828514607682966648435365429065514576555210344684054849055529333634911626802081186,568963797081644046602567649400956381511990207865913318118271064787838055295002108015445472658537433902499,568963797081644032677274092558452007824335907316945420979605076669608850757501620790813050387054448455076,38182514079275646285350742968228567843610294294449495151943063864295817910995657715471631301762843591191067471270,4660951425692827915692229366238838848096959752740416888664924788077435705405534407156755853358237579007339943,38182514079275647453497180693995368776563182200271186630464068339973565430409761673776022744381377769563664526760,308697109349903941006204450324183959312946497917542892186180109933210406848630724170933185862737430245797003602922314874975530409,4660951425692828058300663146095226206161694875156684587701870807660251331771658685957079003076222699532561834,4660951425692827915692229366238838848096959752740416888664924788077435705405453277518340508770750042990554539,568963797081644046602567649396432921459246875208289188049964530679700981338126512689418315062887747530156,291097155236826205293026675287440894894686505819032249639754046651332199743479264388819557819580525333951467423243192705594011053,2562385146327930426850441282205003201069176718091377781403890420304732937097626869876480680263013309998051882583575342510,523346077309943452685534571845016403632124634196691549655577644746817822338037810651072455253116013153595933956615599,1408686130870345401470774252009140293838002272159225952988451399966582822861968249774283608425587430477455430571708812111333420019120,312791155337426103939048904245209757453352764469725526522316107459209468283144451118587758605736635866219069814451633,38182514110632894597004992251498683935428460310948650587436544377552551276754751346839231875104330638109928697267,30506011840789780536657630504725940,247184887987217484415832250807328508397530035885267680020230188081427753650043785531207093,74707048346734192378276120034519344411768140180315336695649912911620144745314186535401212505136571672503404834244,5013508843535256683809226562919664643369969079285811207529005221273650254570133533937417346601556487998562218972431887850,2706159344057719319634787769444806679113195,30173936521877134597723739145850709989482736005359949096532858593636918001483259948529,30173936541779231637091279522173686723471093313666720805546233265852211511112030334458,1073195599497080955695461089079159129594950084613779145184005989033424980296848880570213105083808355469684264201249384984859230441393122237853183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3741819108373067107105076607624993480387541224529022986612809236651171249376295642794700043966132552917572785926530884426552905609585788768070056884806559970033264918520329606676939095556643053284148476250629090829226826811141590268591250842987017240453748314005766741758064582674039419701291288197761100638953825742863639864991452088372196936977162938441606120779516370701470642450078217018577167813381102698083429725759400512260610870905777880309190414611953340151879541835131162610926682827659091394733795857794847144619903117397225689048144241296284368427673122896025700552545533493474972922702573960035857703154048545334865419253089894086323244906434413043119964497264270386494573170193946956173458973496613359516263147827785628421643007495999612096268176649086022940328721856742531856745519400175344486464213146979144317652026307377435411315208949232387291007194455568769728230800164991994790380190727323718707382759554713107590630236195821913334821001577961778291215345465983872342987767749228417641042210183167218568787487194495838789714737256360665800275763839988472581939127240001387225952489294050386764683107608607819346505108541366069895146215568091457832214240821333630438995459317454264398546082074093970587769047324652012350726083519494535192787271516361165410190403482881712709131243519678054220725247479569382496041342961051266017290048825528047675787530737902772237641702073168485442905518176293342563136796808671481953042510506265274998932550898940427318139169452565258122326097606930011946949948405875165656727963483905808589925266268052111322941638066724563718472683971277887374768573386273274274485315424293818675123519717993665638368800863239787723950841004326259953919328073451418243376159998529440819418843049162012153833919256463866007745683044270357673326259210104289383371740071677015637827763464548725363675310348166785786008063866425275000287847620924992190634073087290481848959821480593522687941165367999524210105123332778307194466437802506640031239272236919161275301337198424364428376792445872998178450475947350083463821197064006774200920561584541275754181481612129442189043881030838458136327177944344002688457606082955258617613747893949608071081912766218490054534405495192496020988136314449466771337385346613400682249571144929778147094732794745893499373434814066299705235910625914147490668512219782425445400810300971952855546413371158088716012116413006568145153948591384769656443759586947399293919594460341761945772843670219884186659085911354375961242928167112294943866444942895541396229240191879614408573837739983333889629241357422278122804058761882279383800734175346670307465355721423988446293839435180056729186853039022309874659652452928169872049841858296874560529880061343573835802670038985851494416752559491370632402888514846451791117581226159418039073542313154776483556644915902647616312753663376830777139470751010318694258442351972821390170567113033096108823565428042086006704721464971162824245899768917696681388685340034116467365555661163962376372384135748762022502912645019995293)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [281815889340080464324028177186423057939,670513571998710104034163853632656226759287317595270760,9119900217579943087147857008257583553598997277237711249371615644624252870344933488302020907585152467390541436,625545331550389952132120816094910676140172806405982101672938321398661892626759785912320475769507635328308321957555838,69453588510942875082675060126764161111369129311150564084424447836310387921910625273924029071145152146,2562385146628543877436742899092777099448278349009874266736312612930215506656399162509460035313132449441598612255547698924,29089025011916815364135231419578737761148848951899653282392402068840393594190113558213345241704520741722371115627268710444781,16588309264941210083993248470166974815909906406665172566812536662165024754012998681014871770902483,135891429498398393008072691467607857691933953258875175413809056953676644488544984088785860948641558514,9119519460973605974217691649443821335876621614680510783500145113043539719839363823128751418570796294408876028,45369979367074345102880430007260287668941310401709503360492302723194120081711066623633451896405045044477558527515880790798335]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29743836246734697427402050808618786624901754661097525838113772868598808585157225946693613895623800650539506068002371374112740416424004876955901151974672989839922949289313432810386771673894024366263742515427156832372547886783777134147253485922179838025567432398874667572041784883909044032868237824439028371879902684050412195079549753337951461749481271295561731161458953124674335220827166976580482918681075997392714288720388168819004811995754121568542051469750154759174002361809012597308441836159731871276976255094976266269953396695446484401310712161668479457233749017307687184618532574617526826153817637507433665606057705488584978663259751451166074033924233687588372054958914464243200216595965874265214947123511301163567813826860996519139844724090357051142374579729826370136557082664155124429541538286167462887721886610286628808018936727171747774165229680408702284960062272300014731189701947375273737676492710209125643152298803027605413375803965710808602329700581078320038502261097269926906343284226813796141116058766141890008210402103491936902625990740942081596658577345811671870127216891034535260446116624576400135720764228816144709237080065583268478507144515996503587837670546483078021347466866569759484450563774777900770406023643524105703519107060183884081588272967364209539581312788512195760294725281447973138164426034775309419677492144913307964837727527607075851793079759729893065545221821912131321148526156452979669931758311469900281185481640835618778392359770458881276978666691109080452403968605896977588497311204005960232427074352720692467076778793749417183155071467126590857739999314379563878668077980539565622906305981585217386265782822609398219274482015202262473569560434732434670247771248163715817152777061403532045288140475498655650022748805809624095112244108902232373543829598199338871126504837960101164196741439624010885562746160764097828146168624051761181330896200543812824853893005187262059749200693945770464510139458893028411093741237215713438409697479339907425603119139681097891246291950886195052308681126095057349434028716803404981625165234082632945891149723319323483727989029067121061986966475022851184613825317996376134016863005754075866039267055431683845050330105677997213138038451239910933418676203272912812993603760107737405304514007332793451149640949573079114555430876127529619977290102643736099847614265141385353277635709409063231402800122712493177922843392882876588378920581234313415255077505439419840006751243800289966354166191288274988138082798618773971151169200091484528848686671016033362125905538091339511226636542388859466659950893595938015853384551043405024654252295407845617159989646386242201558413125540254759855375057418106713257070688459910363038444174316362570580652283592199658654302114616012335147827594874006299064477095022792934566917887230336)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3288119874385482498208415920232,38182514079275646285350742968228567843610294294449495151943063864295817910993663467750527646448533394414513533084,2024940095818018809081207088643429542957752246541905036774412646199414794004840539555885068590,4660951425692827915692229366238838848096959752740416888664924788077408466200587346319667911796966326840439088,312791155392479034898101878934806840642027997901935314824540298632529276731454621688731267623943811123855145511792945,573444107586085859280191339430892596008339123421119898016874685702091128502988067599777479465633891594549,4660951425692827919768291461837796712561520091474407974818558786097083412118588224231804421460710221401927990,4660951425692827915692229366238838848096959752740416888664924788122048084839716327323705693447894800971968825,2562385146628635624113740266210149672495395397975920643335759464997557208629381278854037636605551675494327360256296989007,366255419904691843847082742246917367223680086532210501540457664444881008487965186387104509331732391379769182705561330411563495935]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 284878941060904357570856140172579270382476034565133443458770158548111394147907176101890926293997905274386516956580693351904362581143644827739068041518148144092292727265318754754720504357667918647597140723142101077829697150967771737945088571845013683077420091092743954046164892921530198344968685876313930437752340008275110069089775186643542815563031341525379143074966764898938703706864604099223815340804029845625920665792202046276651295551211829948418998475937033010255749553814478908248546306790531474638104607314613224965158222013126434880356818946719995724931666662386505577526761518162053291379339616486639244851227558314615084423596669483055716275519425523550572917437999354817312264860240122340761775917360983200621487222558331348942820141408406375126402850765879628022259840048371686416422592432314224933035034816338339556310060547196326320281771669243318025166530551350033862490054258571737450458313638896211973279553101151661119150055054244573479883094278337168979350824181878421482036604209763117693318409625189793012552327476573256017486119543619654893468310889693685244512434852562243643137396598479212168447437719701230672616585377090832970770204256025681128387128459133644739844427523211627165230704387582703365119701662884836723354810531784327822166107787790466302057562194103393322950738451903887576467308003859808783545925852424078522002618874250227087713743167806656974987182196425606731094202744191156740087832163766625515109433108182761773665810227400000667376885372124545390734654325190793225749866941665878646891490911302323509432793804630850364820722050505699339847070768177235910056296647836124326057773933353264001587265698186249561966248631827313929728505437601680836173968734795170737448088491006035356150399645036522397272964238345933365137500647386115313548932441722381619960971579654129752796630107425950206707095092464220786699086518263493245398316426554535788495561650837213789807323207550042713338938072858484997617760886124747156665220109436067286889340075124605520464113412388429207881959754694761247049445036184197508296888139882485020103808887353546973216523454672493720999609850671702127571216750577121630946645939455172417933556142681002478390263836629969878695851881528489185601658777115956222470655636598699880989507891816089185591136269403678853257874838087087825020402119049555774911798796450555950196403857900133667332578336575868856150408092108855971263097824805431530516221658704290692690601307622239488970889165562265802299898344745979127642591297972011303167749020588297918868469202986388363521882983890206117944666844480229213846760183243914257384642204634096612899067410153378896021132637262610134577669037665255377532895171631389613083597744655368618146926428048476887588352554960753842815732872300737201130914535576918345297998736715285961940293972531691221200397)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1219656418840022780357387347734582108729941,14185323849531036181217415293215449406503926587422173355919291479410457929936864112769856608252562,38182514110635902467477313016208920092192164515101396771705281548004649544749773360937619975504753404914767606419,4660951429520984171625702077187813509428924067095131184278748044974150580783296524413216427179914932210741908,4697654129345215395891468392848620390463663305032751812001413391421990489147368015498587620892320015115727509,63734712477580259089025193868646006803678508192712247310345510254303131814937144885410149485495177054254534865558,63734712477580259456160199323423364142423257581153386298667148854680901670670518304323650617968092760638253806231,63734749180280083687368168801928141557570182663962596316659468261815929968853499141536611440279130176261686669976,38182514110635902333957751418022455441080377171191600339697271074294891667186559181730212433581537339632676614809,38182514110634261729027943322979942076930973260010525335204994033017952160642598415378538540929625388059455500955,4660951429520783902469231787627270134941097210408108458936254021274125022069129182648112898396857545823203997,4660951425692827915692229366238838848096959752740416888664924788122048084838093685028140581967964974943941279,2351395859370680933709808477715441026796611266352632192051574483509288633724626071950735057026973660223249432081324141583161993835197,19808706715501455067259476048196443365792547615339571801530204034449862092846421084739790962325726421851291565862800684153746088100213442,23139521292803225157882111489349140194809050583675309207759898104383663823906370813597870672017910832032445765757623070733138,38182514079275646285350742968228471500973104319971111838934322746956702634329642290546966420436275557207380177750,1034939117892725418833368918033822918557897768662711947307813497686494162282763128042118296453,4660951425692827919768291461837796712561520091474407974818558786097083412118588224231804421370633830808007558,568963797081644032677274092558452007824335907316945420979605076669605525659251385048787586889275699999623,69453588510942875082675065554849735796390768267680045574354052696187707713635823224117545363713405836,568963797081644052570446486313872627512560062461965647490480580097084659707355684138737879959314454655885,8478221253777206430990607925630392407375035863953311936167173584696131833073590377940797999920014,308711156819524871593291470548958669027845008463323056664608209655716103216550492414184951095956231866745301700664702481303974810,233962301555043439781986336797243519924,8478221253777206482869083952768347206655437709764414220160027801027838215377906856064555501597663,56670351439285321258448704051653039149225046209436235749892354480118706982518816555786626175618482546924784301027,8478221260740278516580776207547994547085944852208907630916295657382815751794886866960382624379876,38633489352893529549342411324746569355900267530599706352336232362537578918326776267885324979632626456073615815671,26219891114069608706835210810927364463789979671360804541280084812265109352482940075250639864067212699232753709862674739103464034584483844876865227961325080442155828743638201343]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1345146765767953315822357293410307555662195131286010390182206408731606321408032272381817960438920362727583706634452727016785520940705334990210393703445064159940402666374175818593321221299553801985125682347151123527277314504391200927187976953947774459016235263353602826862600410562392755403321610045872932644680833133727856558897338203632042624835925392074425746487432669174808875452687875643234694918356949228336500210055399845292458856192507758666836532712964085582736854042334853347174362209762837672608481320532830414483101909907717013202348563606286254864648194137256164660168222797869705612509157023233744213891262634784352859537098097797997004570437260713773735429751831107372579688493740062296402228345649537879473848838801971034990971024434909889837048400472816878825014344652895376409755530846955160770469443769303903632190864125734592744320823572891410434854792926712728451230241727342594619300605430427562253373296948902634276523233706515855266659156577839028065452086384273625441155864440344481560378714171382566104628378484269952732929671653169972479617679944052675384512949267141185618024000714870905181932132860633089069295648506454474551145602356785696546420869683109618741141312628819263125166601998890020408223468425783729146246381875405945486108011880870303389566271023412551079844956372393163832201538282614293551821033564829136177610039324450050907060234440462084727164848100982943066148615821470082898925419042572509894181014265834170808428285733558089724474488993660265155872942651398766340220241720354496479768860677904504027207463300625024128104819438598125229778834255107479431898896620096011624339401334531132352983822787105884053708834765648045706468668755607279447738180462255677307443088440639050369267051077249906094248871713030495273541657259454788178270512236063151739949498015726712980271523172647047836212736869089682816772298817613478965754260383626671931225872128851013516305905197993521353333317026637635089950534550657723710376402578677644920063391415592050413193014775208094528611130402672445920458675197921174201130926533869047364685512659582844183264123604089184339941917314261268091803996020443967436253123265106838548855362298996274260729194775927441096652569870266058933800297586326509668150127926601976224947862209990920249934418592240327269263763676568720284951152337388221535357888568963448623820135969148200514928296028497347539327743173762633524911358594007617483218532895076269870651587192989141684928586779974151466869952116197052098859805230455597732491945834708511758484588784206038875580912578907455020143058321985881454947027992945970146068768547479479759596024577968249107751495863008580675318776418257443347914721991091502943278249125280778228112830117594904898096972056138882088929035350529089477919136256154874211983607072104422526598602668065424388226442182578734346144244949647584755029086562198771685196492297495953147420450070037673865125998956663464)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8478221260739914243885266397326503693040587960533446571772333801718279584408109402800133813417177,233962301555014424234168026778808661219,568963797081644033174840266337621669013857433041309567238593601818491627455882351590796438155593070523622,42269670735022848777318934432036074,34401264526974030852446775298766061,34400779250851853524535127854822638,46299132343063493416101654247089218646498773835569313713646463267744530716247502867752349315749328213732977915119,312791155557608694683891754006598587738859035451013075095657748640255228729818452497461163277981681038483407585260784,38182514079275647453497180693995331720379644766845577536938735345125851712523859462387347428640699409125523698933,38182514110635082114935957788975774574729279592267052744890923394208218807974418666087336935207623082622364792072,949721224271899928152045374996387045945331484740203206257773080417553880522213388215174441873707945276681,8478221253777206430990607925630379242936842783240227127528222602806801320556114560856193002222864,8478221256761328352606973260083445709071322864612008054254574359603035706213206283807563658147090,69453588567981377486174890920550315089935809633610671887261132576948038426554997358179668734263801108,8478221256761571208496718962238004095542201661473593274110073159139025698374002209342290294584597,8478221256761449791690954854171071629173025191541928123682632400418947460098393527824464969053462,68632568481773639775393321864342918837748826190334446260694680638847659869020506154260146155858801943,568963797548948260651104474498193984692703725670940062696553174350419127894996215259686399013508440241432,69453588510942875082675064650224038608465628708748212935745493654244654315919652881015752106130388251,69453588510942877268207219320645270860721566146808808736621393757850465213836873653623472338680001820,7780116269235404211426529126444884186711482105082229664598879224410881170339211839179450429160130586888746269,7780116269235404211426529065751306310913843682746981909555585912897129605140380549900322902124723757627061534,7780116269235571097651343325954801757245601112638212298850578422123053187156696169794091715314182724473959711,32291487871769456527934637291844896,4660951429520783902469230876853009409858010187517442872413844880339144712623175472260962434055658677670622498,4660951425692828078674504172094951051881308003187315686747249915928816589031692982509895814261260075357287715,3550906373525001875504788991533719132041373600978087389017801228973453709653152082321612140663718762447026083773571773732,568963797248530267440306180720347894714697061336228514061747743494174053951238187514787235150432254932264,69453588567981377485908102327450898435608141672497627380937783468048672443199989392940370333402248490,1408686131861999970442133991251391582859586640491316366072488799015843389831863333072615504607379086676891464889114514528639025001771,233962301555043439782004355584941143341,568963797548903444365773371975035316681271383697781785847075124646094211294798004472296693374846962349498,68632568481773639775393321864895112470322522089045327594392531303952077540488284552558250181413156303,8478221253777206497690471375144820223684763460017667389781570227979460951901053459967925779805680,18418250380649432011517205115319795,69453588510942876236231070189176216362572130936366194948020832945952286675693203243853197665615590908,69453588567981377486174899062623490079489986233072287097876999040868271695862433430599113100027344383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5214880077590952865883511297186496706985493351570761635612608467705031894384327607339461685838211578181591663715060478943996634930859193668993438649700891926879590590110029777889538713757869421713995656845499704472335334241508531107515927263021013575396829807161690918572417336412223346563324802326205598632376431558882931562375893814060646408146276105190415990004546931966399198814840377415585769017586821277720740852026289571184199746817170728475132383229065086876562528172722406627586785806985584063961436542813923333223679805808182090996878514495294507159517629215617057967454832261965725209841695793293388227152862888715434097487615633750079039592791784489889025019220321925330165460257062741537401939542082284070255164902619005898687142095703125204408163192209073838662092473240302836202010159635527401502563823640135118496986828704049289610774688729577791046475716571142228463802569275974947702610828327248584404159723665972974748084151987431165827122535170505951336244162208127513103782536312727234210013565777689463847889642126572786928293189694705551058394506779502146174171721569413371044207699366928486402996177148679015740469964377492922313157381846945206257615697165556268553434948802278202413389430131644288130308277234135491802901243617728945454753371588259459202977216052332591776001655408586848249718855229038222321685580475661379573940492646222818296426993680390193001474513364027978790618375416518797252354721881976724292654382766184384470042655721798899966356411722970375088241200672659112161787198665514780422629482906512791486951612696063405079965034775429517573313435571791980073172084505783158156037824524711780493570813946600389859034480404504473036388503324157503860851828788686424362588893818441706148715884522202704470275139886440947412046910391121908612538479997686731369998902101926659442438804686598882860601020509392636357571343388249178865790809749545144114737804202306903348811147259656771216043458550866162144137858044325806625191668448462351548515420433938885380978133059208857397604414057903110029492905402247830722527301348454380876442837255118517745663975443279158092763599905342277960066984574217143412528291916820621089592966298275446498215043118308184036891099728165749552316804512448814748349912411227149628832786312422634704606395582157689779780065335523350996368922369591680144837444467483816463676952409420043047314927117008083231957354288742474846404814432655581901179888568497269664415367040854113501612586030286970759722533518866591606892362795811110941711704393651318738923564638196191625871761480883482839881253978978721576143409153284144118326800558896446132256131345803784311064171512683058812566007572495702120655792246148054826779778746892144973886773873551937036418827557399058532871742160780825740894963772966982170414682312399541202681653590961886504172511776651829574814038001242553220120718640835280400492970763145568420470226615010772188867084422667957071055888553033263705976644934658760313808181426227254518409214079791043575193494897491815872514050046280154849926887786374894640436116792669359458144904800052939319404085571808678672)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126335341539639330372074364507650872592663237964403642089039541159782040083853609588078432]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 353 s19 13824 (Replay.Compact.unpack 353 13824 4372484612605860657379426249098584954129764148736402961253986081045267220892245167447034107035734197984995818053657617343338591155866469083405481801152022220888824689878918015945649515488829689409338307368531701412289781115537109504140278797052527774992665781075034554129286384768820063859972718511117816737659290175406426068139782789540349995108918931085639247228556852034047470175512113476209046175223044715027959718262082240677659775507775412461173587679849089097526112908805515860137538289998525969122848784346048369620448876230789808216663279338128870434406827052785485517638883742903259168311215257255444632945444707624037094494188693876641156027575203345147232032073661334621553398911278154252867439071493280951830408567381814006204675935831566286570751009563969999062623866060990988092214325634855959124667662441551178424028987738509292510815219307646145543175705121127819443053167468373606207849974143888409033743510317037400087849111456889558603901706295792047880471857469095456576248503512149677855882439547393833965106911584133442521529858141052958428182219935990189534595480267335318224402252360739710899495342441642683988188585237398213385190555701019912973690145969971966890198361488443408531132009510598354621890854813312792055759225565647147754402574080127185861503042706599916765841215098259876840195773886738070086120369643748585243858435301282518549022454167294425703180868069957918319981569732882099755605017594329845489689406310307252646347515134423995367240402361399492178977115211693275521117774871320369291811838109564510651740959516058309198784550770072665815564838468625293815741119781043373139000492151804342119369635926738514744987098456852741718310062055043743925017152116874010309086605536173548674667084494999416639252322471945207280782257636644418693043705701209248064095888262816333812364643094413874770741810345969248218274123847492182864090858568342474069675097105001364625170420508565714731741535161407628684249194260122229)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235110406658242114930971442411557563713453208977545625608 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14176
  rw [show get s20 14176 = 32566525340634699967235110406658242114930971442411557563713453208977545625608 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235110406658242114930971442411557563713453208977545625608)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235110406658242114930971442411557563713453208977545625608 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235110406658242114930971442411557563713453208977545625608 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b39,b48,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b39 b48 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127
