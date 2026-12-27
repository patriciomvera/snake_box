import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 13745036271623)) (.fork (leaf 13745036271621) (.fork (leaf 653673446877058986333161201668) (leaf 653673446877058986333161201670))))) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 4227337)) (.fork (leaf 4342025) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 668530540958600917659877982214) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4374799) (.fork (leaf 44532435656719) (leaf 79720028971023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4342037)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4210967)) (.fork (leaf 84114854322197) (leaf 84116465000473))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 85214231765019) (leaf 85216110829595)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870927)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4358443)) (.fork (leaf 95111044505643) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4374829)) (.fork (leaf 61026049810471) (leaf 61026049810447))) (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 4210995)) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 772530199529254877038446444568))))) (.fork (.fork (.fork (leaf 4276537) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 807196751205625974773244248070) (leaf 4276551)))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4391245) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62128917192783) (leaf 62127843434513)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 70926084087889) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 64327403610181) (.fork (leaf 117105840791621) (leaf 841863303177095435342177665044)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 118203473387591) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348761) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 4342105) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 53332555767885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4342109)) (.fork (leaf 53332690034775) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (.fork (leaf 69825498701855) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332555735073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124802288099427) (leaf 124801348558915)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 59930565173323)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 62129856946281) (leaf 70926084202601)) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278652443468940214356) (leaf 4243829))) (.fork (.fork (leaf 65428660084791) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 4301323) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 70927023824959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417992841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417992721) (leaf 114909770817553)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (.fork (leaf 4440469) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 88520954912905) (leaf 88520954912793)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 88521223397525)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 88521357615247)) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4522401)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96218744414255) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 101717107974323) (leaf 134702322327605))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 135801968418983)) (.fork (leaf 135801968320663) (leaf 100616522358839)))) (.fork (.fork (.fork (leaf 135801968320567) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 139100905971885) (leaf 1104319288879598739917588643902))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (leaf 119311307448517)))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4587981) (leaf 113813078204559))) (.fork (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4522453))) (.fork (.fork (leaf 4587989) (leaf 135804653068375)) (.fork (leaf 135804116066455) (.fork (leaf 135804116066391) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 4407767)) (.fork (leaf 119311441764553) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733373595) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 1178595087991454503742496538716)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 133606435217507)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4407791) (leaf 4530727)) (.fork (leaf 133605898215603) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268)) (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 136905775538391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1957999) (leaf 1974385)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 99515533533201) (leaf 118207231483921)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 99516070404121) (leaf 99517546799151))) (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 9663807499)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 548875) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 95667175669776) (leaf 98965710602256)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 117657408552976) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 13422977096))) (.fork (.fork (leaf 15033589856) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 548899) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 123156980039726))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 12080144436)))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16643981379) (leaf 16913031292)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 123158724870216) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 113263388508236)))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 123159127523406))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 138555109113976)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 47 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2482187) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3580043) (.fork (leaf 3743883) (leaf 3776523)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 4137099)) (.fork (leaf 20335165456) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (.fork (leaf 28522446864) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 33891155984))) (.fork (.fork (leaf 2629779) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 2236451)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2482211)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3022883) (leaf 3023011))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481635))) (.fork (.fork (leaf 3481763) (leaf 3579939)) (.fork (leaf 3580067) (.fork (leaf 3743907) (leaf 3776547)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 25 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776675) (leaf 3842211)) (.fork (leaf 4136995) (leaf 4137123))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22348677166) (leaf 23019765806)))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 27448950830))) (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 31072829486)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475482670) (leaf 33891401774)) (.fork (leaf 18322194484) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 22348726324)) (.fork (leaf 23019814964) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25704169524) (leaf 26912129076)) (.fork (leaf 27448999988) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33891450932) (leaf 18322210870)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 41 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22348742710) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (leaf 28522758198)))) (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30670241846) (leaf 30938677302))) (.fork (.fork (leaf 33891467318) (leaf 2236611)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350595))))) (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3579971))) (.fork (.fork (leaf 3580099) (leaf 3743811)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 18322358344)) (.fork (leaf 20335624264) (leaf 21543583816))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25704333384) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28522905672)) (.fork (leaf 28791341128) (leaf 28925558856))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 33891614792) (.fork (leaf 18322391116) (leaf 20335657036)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 21 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 26912325708) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25704382542)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 30938873934) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 24764907604) (leaf 26912391252)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523003988) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 18322473046))) (.fork (.fork (leaf 21543698518) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 30938939478))))) (.fork (.fork (.fork (leaf 18322554976) (leaf 20335820896)) (.fork (leaf 20872691808) (leaf 21543780448))) (.fork (.fork (leaf 24765005920) (leaf 26912489568)) (.fork (leaf 27449360480) (.fork (leaf 28523102304) (leaf 29328408672)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩,⟨(endpointC h 47 0 26 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670585952) (leaf 30939021408)) (.fork (leaf 33891811424) (leaf 18322751608))) (.fork (.fork (leaf 21543977080) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 30939218040))))) (.fork (.fork (.fork (leaf 18322784380) (leaf 20336050300)) (.fork (leaf 21544009852) (leaf 24765235324))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 30670815356) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 37 1 (by decide))⟩,⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 13745036271623)) (.fork (leaf 13745036271621) (.fork (leaf 653673446877058986333161201668) (leaf 653673446877058986333161201670))))) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 4227337)) (.fork (leaf 4342025) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 668530540958600917659877982214) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4374799) (.fork (leaf 44532435656719) (leaf 79720028971023)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4342037)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4210967)) (.fork (leaf 84114854322197) (leaf 84116465000473))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 85214231765019) (leaf 85216110829595)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4358443)) (.fork (leaf 95111044505643) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4374829)) (.fork (leaf 61026049810471) (leaf 61026049810447))) (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 4210995)) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 772530199529254877038446444568))))) (.fork (.fork (.fork (leaf 4276537) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 807196751205625974773244248070) (leaf 4276551)))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4391245) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62128917192783) (leaf 62127843434513)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 70926084087889) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 64327403610181) (.fork (leaf 117105840791621) (leaf 841863303177095435342177665044)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 118203473387591) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348761) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 4342105) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 53332555767885)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4342109)) (.fork (leaf 53332690034775) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (.fork (leaf 69825498701855) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332555735073)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124802288099427) (leaf 124801348558915)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 59930565173323)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 62129856946281) (leaf 70926084202601)) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278652443468940214356) (leaf 4243829))) (.fork (.fork (leaf 65428660084791) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 4301323) (leaf 69827377979507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 70927023824959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 88520417992721) (leaf 114909770817553)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (.fork (leaf 4440469) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 88520954912905) (leaf 88520954912793)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 88521223397525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 88521357615247)) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4522401)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 96218744414255) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 101717107974323) (leaf 134702322327605))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 135801968418983)) (.fork (leaf 135801968320663) (leaf 100616522358839)))) (.fork (.fork (.fork (leaf 135801968320567) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 139100905971885) (leaf 1104319288879598739917588643902))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (leaf 119311307448517)))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4587981) (leaf 113813078204559))) (.fork (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4522453))) (.fork (.fork (leaf 4587989) (leaf 135804653068375)) (.fork (leaf 135804116066455) (.fork (leaf 135804116066391) (leaf 1163737994057491022556762914902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 4407767)) (.fork (leaf 119311441764553) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733373595) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 1178595087991454503742496538716)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 133606435217507)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 130307900154029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4407791) (leaf 4530727)) (.fork (leaf 133605898215603) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268)) (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 136905775538391)))))) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 4489729)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1957999) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 99515533533201) (leaf 118207231483921)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 99516070404121) (leaf 99517546799151))) (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 548875) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 95667175669776) (leaf 98965710602256)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 117657408552976) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 13422977096))) (.fork (.fork (leaf 15033589856) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 548899) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 123156980039726))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 12080144436)))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 138550545711156)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16643981379) (leaf 16913031292)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 123158724870216) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 113263388508236)))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 123159127523406))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 138555109113976)))))) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2482187) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3580043) (.fork (leaf 3743883) (leaf 3776523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 4137099)) (.fork (leaf 20335165456) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (.fork (leaf 28522446864) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 33891155984))) (.fork (.fork (leaf 2629779) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 2236451)))))) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2482211)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3022883) (leaf 3023011))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481635))) (.fork (.fork (leaf 3481763) (leaf 3579939)) (.fork (leaf 3580067) (.fork (leaf 3743907) (leaf 3776547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776675) (leaf 3842211)) (.fork (leaf 4136995) (leaf 4137123))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22348677166) (leaf 23019765806)))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 27448950830))) (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 31072829486)))))) (.fork (.fork (.fork (.fork (leaf 31475482670) (leaf 33891401774)) (.fork (leaf 18322194484) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 22348726324)) (.fork (leaf 23019814964) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25704169524) (leaf 26912129076)) (.fork (leaf 27448999988) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33891450932) (leaf 18322210870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22348742710) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (leaf 28522758198)))) (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30670241846) (leaf 30938677302))) (.fork (.fork (leaf 33891467318) (leaf 2236611)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827)))))) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350595))))) (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3579971))) (.fork (.fork (leaf 3580099) (leaf 3743811)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 18322358344)) (.fork (leaf 20335624264) (leaf 21543583816))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25704333384) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28522905672)) (.fork (leaf 28791341128) (leaf 28925558856))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 33891614792) (.fork (leaf 18322391116) (leaf 20335657036)))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 26912325708) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25704382542)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 30938873934) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 24764907604) (leaf 26912391252))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523003988) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 18322473046))) (.fork (.fork (leaf 21543698518) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 30938939478))))) (.fork (.fork (.fork (leaf 18322554976) (leaf 20335820896)) (.fork (leaf 20872691808) (leaf 21543780448))) (.fork (.fork (leaf 24765005920) (leaf 26912489568)) (.fork (leaf 27449360480) (.fork (leaf 28523102304) (leaf 29328408672)))))) (.fork (.fork (.fork (.fork (leaf 30670585952) (leaf 30939021408)) (.fork (leaf 33891811424) (leaf 18322751608))) (.fork (.fork (leaf 21543977080) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 30939218040))))) (.fork (.fork (.fork (leaf 18322784380) (leaf 20336050300)) (.fork (leaf 21544009852) (leaf 24765235324))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 30670815356) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,37192311238413279203334,29856974738307892275596510602104840,29856945013238511299420266272559117,1644360053834124907879560590187592116539412,3763488851832612090560235606050,180786690887057399296261375476134842404,29856974738307891843248747082846249,25151990491887668129870123727786027,334986226631124635566015799560618381356,1644360053834124851059899494347431228936238,13470597561010530488816491844017154292746227759,22068687851214777970012097658523699,43567269502090665129625028923592758,244597423595527730689204753130610757693,233962301535226727747133575536386150463,233962301555033768375663631139632320577,142012026946,3169205089899514502266808700995,334986226631124635566015735788138664004,145237708870,3644650234838908657026756776007,281815159004971260743622292214492958793,3644650234838908665822849798218,271179793743935201530920368754601496651,24989711405599679413259709092335693,42269670743487100654289191162679375,29856974738307892383682901658996816,139865002069,149533528150,29856826167367962444069992996016216,270831410762619478095171673,146311647322,146312695899,281811264772426257750606996552715341917,16227651028448488187694398508830818,47374517544766668443747,42918648374063510722972253082226789,3288099320137791868688260272230,3288099321908733349556975439975,3268289863133344097525284802664,47868906886961167018766050741913423851651367800943,1045470398483157349914559864279439204421746,2308633109533045617762160417120396808294515,233962301564917945434128989302559871092,3169281252668872079474821173373,212692057335377215059369014069516308613,265862476112590165051119559366939250825,265862232723678548598829126245079847051,3169205088866370713557492830380,34401264525765547754731697400451259,26936109646286007343011323707789503,43162096766047774152942870219264212,24990355211791360284353322327609565,2308641084901010426155525582032168899842270,244597423605431251298635693903765213408,220668398865760987745790957904384790754,43242750948432238402841872903016676,285803329997958015855437189731939979525,265862476172014914599720371986606067979,29856945013239396743135804331036940,212690516010896621932307325074059301136,244597423605431250413191978365706735891,265862395022569459364472591800288678164,265862475835286759219624245176182509846,265862232723678548598829143839681810712,8378060198302467063055217296302615028701285422769645813914144098953006468873814664945383398347034,180786691213871151963536491380830638363,265862476172014914599720371987683741980,25962603507745050016945417319125278,289791500822561956476607493682885169439,311059879228909325849004238567654428960,34887794776707811614253449079099684,244597423605431251003163465779297947942,7405832655303098032860190200639126858159774909499028279592,904032306555553959086944797447808493758212629883982123,42594189297145527381072347183255854,244591987919657472650655796081387278639,2504646385162247045344412018594736892186930,29856974723800339286011030179057971,244588337076025290608459886472533020980,4127983482920310840616755063990423099074073014509272706987160746044995905298796853,44542568424457712653901311507501367,113278777098418822272698911679437475072252835991867,200727545010123037155373195676716568892,2733473160643470340087429075263,30830530399281991810323858977591618,3268289863133308068728265838915,291121134486348403863161126539186868548,200727545010068633427437175704557556039,4068697933230804948559886719665974890253198782360464738198958463032944382923149641,2911758290802529200292499755338,2674044785497858175912212894028,904031575804392245143645056591249485087655456158093646,265862475864968302991017218532130722128,24502874146735860711267074377716049,8378011304463616827847664978076752574478463195546943835733205120420194853180893989356991371481429,1481023850745307100354381416260042962178390,265862475865002157194043504385235358042,380176407275923842260080016913644009504578146004177243,8377986851080082499352015440922411786774419098873853069655186009145181381282882710594797030543711,1644360053834124834132871930343372253204832,4039055158386375543283821241027575973100046244564639818285072014376058690645430626,281815158995077412869076046160164295011,42837340469862738669863241236418920,5268800961895575607762986799466,43486615319706200879726026239840622,4061287239519940252805146870149244051407874081620442806580647870505578011536298355,45110475893359959425771834543509876,45434994447018386152554990564086133,138791063926,138791326071,138792374648,138791195001,138790015354,138790277499,138791981437,138792112510,138792243583,138793685376,41944676733798531495709248820711809,41944914447302065171209562179834242,5120248157181329974775091892611,139867361668,139865526662,139865723271,139865788808,139867099529,42269195287456958222492404841288074,5159862238438462143571863867787,145238495628,145237447053,145239019918,145236660624,145238626705,145238888850,145239806355,4009412383541299056503018375341526681432324550211656769410756180020892860547502484,146310599062,146312630679,4039055158386052002531452547503750785842761666286060753804857321526918621735326104,140938875289,140939334042,140939727259,140939923868,140940448157,42593713841115384949275560861864350,142011306399,142012289440,142014452129,42918707850803954107855503203832226,143087669667,143085048228,143084786085,143085179302,143086752167,143086948776,143087014313,143087407530,143087538603,43242988661935772078342186262139308,144159773101,144158790062,144158724527,144160362929,147384471986,147385389491,147384996276,147386044853,148457951672,148458738105,148459786682,4098340708075557894588320891828198994663635898434868722593059604538970144110973372,149531955645,149531693502,150605697472,150605435329,150606221762,4157626257765063786645189236152647203484510130583676691381261887551021666486620612,42269848960903835281478738002481605,41945587930209488362755018442871238,43567685481380364176538565123379655,44217594224227918884573400583508424,44542112777886345611356556604084681,44866631331544772338139712624660938,45191149885203199064922868645237195,45515668438861625791706024665813452,43893095480028267547037878207058381,44542132587345121000604190248210894,44461379309302662587322272380752335,19148456740462739700920826275926480,156865131292377609901809105535169204689,37191878787283050467794,25963197756440607443559670334099923,2994147345108753306068487876456569362485920274773794163084757738673572244142592468,26936753373896771997326899487871445,37159692081219635016118158491750870,28291976046103176719533213267920116877354226155130238348213493564963117479105861685719,28291976046103176719533212866185605812606657269639715262922842934412369033407652860376,30830976061325863755319075576123865,3644646608061341711345616720346,29857420399139886651724736125899227,32291636424574613711617968346075612,3169281252668908119266956415453,3169281252668872081673844429278,2614616411533125878225601499615,2614616411533125878225601434080,2614616411533125862831633338849,30830500677841897104213320446415330,5070913132336882679712627823075,3763492480381300689683561189860,3644650234838872628229737812453,4417277155518394959670354579942,2674044787859293618926168248807,2674044787859041417347035501032,29856974740725743914825768683082217,3307889435804919377075756274154,3307908778618033211142551572971,4952064842608042356492755145196,216680227991626146631373964474400739821,3446574989898129970780940669422,3347527697054273456135469601263,4714380351965818014969986159088,215350837716757361801984392577199215089,3288099321908733349558586053106,4555885338949590164649665761779,4555904681762703998716461060596,4555904683533645479585176228341,3684259481425906158219733635574,4575714142308998702819847901687,4575714142308980677426222141944,4120135278462438794664872514041,280485769175771770241790212776003834362,4892646137836059539611008307707,3406956072347351475513652417020,3090043417567351111140193866237,3169281252668908119269104423422,3644650234838908665829293298175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2429106848798748154535644290227816273277156609231369630261596155124742154176928078395497684094115887489410779124107549154739210294185956970280006358677234545523067489869712301343391801108167862591634201407794970838583302859893329393616048585995614181889770536900526777937425005373285769405195686319661523663435633498911763506723645532499696664636699315058145019360165039615205177471801048334536988772317869741962208859240635079056806589900702683814172888758177798980165189740267629165001680444789557245572736560287617134993445828528520217161601194694268353788482604022020024715312411663219756975091048897500786084453223926032532402434888247439098617477733726688742357324864989642080677439530129345699715796080884338007782403041152144618507681399545241260677134102405702697604666017837518622189507589894272903502478442380998238476359714843626378078783317265007438653252543382910587546285166308315242057137576901786600674115319372965751003238996038673731215301452256063529802707076944035012129941710485332321038186260094822707262075181700257287928312229389311340119783267912229506516038208646255878559981317770350162140349578182026597528381344351236608452443249960374582409654091232595329852241775241860611033632268254502670159658217836313690069036102655637566386953503472560440328549690869775920765547210585007461091564114140735926644082235802116704091725503320593144660432748674561841422027296370847595056682558836352137149687755042657392761412616802071506158823846399486299433977312109366555369240480439122687906862407695211949163750511100803465526009676635804940729745577057294351978408840188717496879550825678008634708626320658133602855041457673468902963235674951751242981790369459121461548397193728342887464723498472673884199293451371133940476607292306956424456019919245263066492725229166002920537999543468674726707118140454416609770984009750749891743128188719223433028575915557744303321162157666123046351070505491626826790417240875929448389838604899391484970234429372090331832203700253292538535022289328470577703950901423933609303415630808199123604091567591923974260993956306180147463353316428810008470482373368717939444884668049779216189238591394487870617234965188135502258480849595004647110034342076529375889623831339408928359199466613335399209628168492649721466229969689214157818279176257821923279629738388486021871388519213715181710852381129879362722935303077773332200763003394752608033472174323387458294132449974049138583003110027894111720247252915337103024799202783726215012405004851865569334827521772141309646473425279225442477232221149936496027465994475214516871348959173813228483404784194769699969450324417308924703417832077794553994637425061304252278994778753250036909660189795738689789786804932951373187051175408764849525434281829376751200715168937586118665783233268267513364920880679603220166126149825219814571870454317485248473946807522685643656547003759236198783391596118813775148384560856911400218800651225349950535634956937581502989988251400169339550165763592933778151578807304311902297493577979191274034674640479160942497770067546118328829855523003146227857497763902703788448600678883597522633954199862122526833058711128332038392631617679858152279832491716934781278460221212681980315438525093493725790356334842698940174595469480644082633947281675960070262898611434638888738596066741207429758596806678463660634303706326695015423560104956400826483025498624039068135171129546515884922412568903755753616606351624740880353174376527495133854507155456037882808211970329009841170208233749295885412192353786208698715150721477360877179599916280237820018145917902321589953512499012111485410728926299606440693849164393168326039107136896984301198558875720190048900985600301232741824605872671138895999311756868871231981345528750746838583172497423375659436499666897186731158450535116415776107915927419330148423440801859877917087297617484543768556440810760828151249094892054690894864106255867102366620071998291846472459228470819612721429257939550354132534584293049173723855652300795068329391951722956969370107835122213277002887937234351238353193236301462)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3644650234838908665829292249600,3307908780684086572791647113729,3307908780684086572792722690562,2674006099871630507778622296579,4555904683533591429792578015748,4555904683533645479586786841093,4496476307207549781085215986183,29856826167367962444069992995918345,28559851265248772635984480359682570,25962603507745050016945417319617035,26936159182022499016046890506031628,29856974723800339592255804840251917,29856974723799454148540266781774350,29856974740725743464459209144701455,305742966938750860027394045238614331920,34401264525766285732600836907078161,29858083935000943687647064321692178,28559851261624356414445016544875027,244597423605431251003163463579737821716,281815565128545607636982411195938247190,35374939035030261663501614721929754,26936753373896771997313703469290012,233962301564954213651403246153889747486,36997412994932236559161740448928289,2341300877963929563555027906908830953804322,265862394982955378107340423002442961443,281815158995077412869040008558193938981,4009412383541393450872752747008717792249443696841711477563837795050568340433441322,147926982200271610125865502566012272331090393723990068081904558703036700130224464345918015831929000494,265862395022569459364706811967606886961,29856974723800339718400574065513011,2308629782568823610469485178274284269998644,37321812696675042520708286523019830,2814898823222011153470953464510555282018871,37321812696675042628810070742700601,212690516020836410021178806148493480507,4061289051752969887524225371537083345705370343314853194625335600577981910690992700,25962752094399687247816819930993213,2341268975356205881830385713793776831861310,233962301564954213651421258353375973952,33330773469027527417279455980201295880768356690171620612520435350072578202987704783425,4061289051753226069546736480820962284237525966985571936841312630092587202235503171,10544838510015920506478571170457858477467634376103020466759,3644650234838800511252675727946,26773880095735248403402004212552268,30830530399283615249887734573470285,10544838505996790911257796658915108377841251429427411423823,1022704966094734186020644444322264204790755881214947570324766318680186442334017905987383890514,1022706458064406351055623166269134835751765526800164042447901015676293317038683348310179615315,1022705463418066943873445707167128936830368105803108698348956135687441643079832316182711931478,212686865177187307444816908431369081433,8141604095638547892120304075643675190909192072249525736032,3211666673355196804509224523548354820213674594,4157626257765063786645189236152647203796742344757658344886713281602492011436741220,2068999877609126981555367684919829447742053,28559851265248772599960081387229799,4728248030571272513877362856824835262816522858,26286993318060046824709804441834091,265862475865002155865607695309296112236,36997412994932088985341109347816046,3288099320875715681430851162735,43486476661956663344217073532375664,32453885830526723783090145503744626,281816538684205374434173162794622653045,34238985495089327422093531833012854,37159860451945310204367207345001080,4098340708075557894588320891828198994975868112608850376098510998590440489061094010,1022706458064554586643624644620802299092623971715956936624250164495335745455869305028861137534,2308629786381926529147720057935600102412927,281815159004974888111430989679873495680,334985658634516796935778865867843703425,303084186616800300898129499820508058242,372204042546194121397460360335843201668,32453905642403350847595833979310726,253903155390880391863926667978708062855,372203474559489802933572223882201469577,40891843652660117640549271938536078,265862476172013705378482625205320028815,37322139518890485843187749662102161,29856974723799896564089489206973075,281815159173344405303593612030386639508,303082807254484882779267842521732223638,253903155390880393044860577660962050711,29856974740725743986881163159966362,253903155390880392306648525745857991324,7405832655303098032860191661111268814701209764465127920288,353595011675925481313622101479824364193,47489730822237565450709589855320293242477733425583309436134607643176473256,37321971167507623768772758745551529,2482843722555726864727908406820889285628586,562242102431693292999052002039783121255450808101210728987651040952021787320978864136878600838239386768043,82526759821012939494743903564043766982861496854710012782314591952375817623906395665978773385612019634731316679342,233962301564917944548577176378059788977,4555925234239507208155616023219,303082807244587407094082820692123062964,68633069144492815473344858413970067489463497041385480728457243441025602736179871024301946564016247477,134470283546630348015702813886870229444198434116281,29856974723799896564157659196330683,200727545010089187232423986059018801856,25962128096456232452716146101064385,30830530399283615051696364278158019,41964343434077515671559410883274785456876090745899158254309677809013166789,334985658634503496390561780943600489158,156864157617870762744337563727712850633,99064255178,2703965711783543760327469994701,496667228177588494697251796834225450470363173248185838278976962095718734402255,99062616784,446096283949101959950209747,271182714529760371142984030935738749653,353583896776798888393265819896591225559,4575694797429831498292830638808,29937727961940276280232789418513113,52093929536524157817567,244591987919657471765212080543328801504,4009548080377832857433061188358318275304320390893920450090685019794579152581333729,1022708447539699552229748731822559391852946444521946139649517634405421847786547564724488671970,2337505251030925999026462626533,28559851247114885305742838762869480,265862476172049973448723401007897776873,236968727547448260767086522290024252662352056466834517009813836526,28559851264039846780347651235779312,289791500574969112473386983034631885554,289791500535351403996074101564446774004,2308629782487614741473922008970908514128634,25962128096455789640779783964758780,285803329829580036330057194135986017022,150114232925054622475419154825984183732979404770339472017056907527106834056392649792792828877164778244,4157626257765158181014923607819838314301629277213731399534343502580697146372559622,29856945013239396436858044321010439,150114232925054622050289888696248620029683616211822732715271469269169083032983636842225706210235257609,200727545634048443732645679314963469069,82523053144253148560043327358963403252707017850416194205449423423697782814156625363429605949921290255897982309139,993845963730354090201080174089524756296421469681980180,265862394982954168886535065768265519893,25962752096817538850997489246409495,281815159173355285635898075109173498649,281811264772427466086040704641112740635,29856945013238510993142506262532892,134472423808343525672186717381100637300792832267037,1022703473396487055941759956174819461340025361127880175742030806833473033781678031015748473631,1229688495923935229761921347418268794631218491480045402603740466940562441240241595304565678829615909638945,29856964832369726425382651124257571,37322139546697403061859105378800421,16415090826825700055800632573809323406120719142,281816538684202956582497904731738084136,27098388727737259745465289083917098,311059148814575586531792921486783288108,383605470846563097709754645347400129687009879403138168919693033952287806198577,289792230989307687936742755783931466546,1644360053834154618443012178489415758811956,37321961263987309521768161523143478,200727545178490136053102600837240394551,32453885800303577860326058170487611,3453610357190329189396144148704297584546711092485316804556011100392112899661140796,350936555684355638941192705867319153470,697754600885477211883748728502318361967122274891102690549785203520,281815159173344405303521543444453659457,25962742176372263093350481607529282,29856964820279139559226904380085059,40891843652658051298895665718629190,29856974740725743986942745207378759,180789044280397931634582743388680098633,24502874167286566609022247913329483,334985658654325046490110490913550373708,25962742176372263093370273354126157,334986226591504509679515244874985902927,35537247862103076625400500556862289,25962752079892577412450068075025234,25962752096817538760938691644265300,4555904683533627465186666746710,271182714549567412066571908728794911576,507522736543586888018211576678789941831607234310589641157676110596460590306138,303082807254493345260005092149665469275,1022713918095300047217058707902132289065841383369119843943282300290548906959698829918225208158,18724988893094377433691010514367171732958322345979651520808307394058498098140871894011208457786209,2308629782568744379888528690664498496017251,25962742176372263003291684005385060,281816538684202956582497904731738084197,206045106079863439670147300489048036198,265862476172014913714006429475520648040,212686864563100137711684613937781183337,34401264526974473574346300804338538,220660610242190476886619678899851105131,48260394298694124426548188115459849654214199834443477807583356384183751534,2703962104782417766923493151600,384493641728938430380667405107059039715726481050417017914414193194769023669106,162184233775764140360870569237741704052,25962752021862366931282220647486326,29856964820279730161315023364264824,233962301555033768375591571344690516857,2308629783948037364619671061099467362276218,36997412994932088985209150772515707,253903155390880393044860584262595711877,271179956003212031039719917882912281480,2308629782568754283408842757536114598482825,29857420400348812579478538015904650,22068687851210498055109441380160396,303082807254490927555939795688977863565,10397647096151864660438971959723442910596193854089727579024,233962301564954213651331188547771995025,26449272401929003310474641363014546,4061289051753118229760067878261783616177177888462877388263622467802662787794506645,233962301555033768375663628940072194966,289791906470754029510015972627910890391,124841732547880448391318551315701183479643152637368313652417468062836084848228582206903192,271179793743935201530920368754333062042,233962301564954213651349202946281673627,28559851264043978941089957041673116,904040344814216246511890287541567807235314452946588573,124841732547884973728376701509323302182509861729467006217647053566120278262248693862667167,1263263741303194942880280613516098695041954,281811264752620426047860531181550572451,281815158975264327168581900466495165367,46606696358196090884480956723790514685205574202850810574410695,3356895162116820996812569046331425310764125710059236913457481580286956,159158553762932956625523973894840673857471006831952587615713807068576389777834723716404223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18409466633507637545948684717616663043478607860750403389360023793632900348630060641802084963566527403839623362058347661590895505365842593380750529419760795605313581123442829247937656407834098526770768246022166597232879553441440231924295101785741168787265481569038160577050884250429566726571667939398606234132690821451078143755808836953352966540856103598980363587435210741208067567227448706461549667534957189736420820310654888518527388645863190169851961327676538410889303668975146575006584041035834964544081830265679477268532242749561879210780830699675642615901362734004418908888307415421700517353938873910915499010763603509950031375655126191345252152404539696483362684587176528857617337071829786516346825122553136380902769966413708120588570950999892818924018197348324018935381006665423657091785865092829311536538455396278287861265209450938349556521602566810356227458535154620116175187402752365371299239737191837369225198592331970352107103443878025057190196973973718444585270874779795943815424101022297316479554517399048520664921061721475162685104692497811688265257367596437142591915995119073394342523573165830100782588751988315522334195551572002579799334781844055410903546617652292463925360684041351794373794026876199445540017270297311666172128919098732004205529726066662296881507716913079892221660393324151534343192640877977318769753277500370523409255497567452554160330322725787212188828361768062054256446998181247827790273205513932298611342960302054720407808145500071033292551006258045854975168168468107199435996453727767106081455836575335240314096088955910312105250890339935642105071630466534829972245068394295632760759205077314562641251197279695442220121685614409328046409972937849092373418316848750221206212492366006673312159910653109514293632953455444095260631117541094360205535914077631071761325614508606746457504233557150319410507535866385339623497192075552099811351575233326793921421229101995286156831967871821481871433174720668944193122026880974194563713603826229245888953324458579460963805256532567633490852505186443885727105775091930111074020852243246847385754040660045363313605998931707209551442891362704913133708215457187936510117819989157248992828265043107915454699894370289558351237848982329745100360322365637414834296221239822835030998058621562401039450733310424869734995324157556464750649430108617353753944985507211926029851172120319606257590682734567034355340682071304580075750751401846892543820928586683535942993315598978990901379672605403313361914930229983161819330430865368040720118695190546209766442736139174170259748353911367930757956940824369222395441696359730779425264983628908792207310324033810173167156674254826904526184712549040105956124724635377314426529008886759689043382009759712789510628493911161519363919649659814524335461087196404917324934298865019330740917008238885661225357191859129020701166173192354531454886930157438542894409800463945341712339209437598087155259700045763227983341304778500466768941634137258545336887121414485197004745253434536236886320834011063568755967383154670131147200472825357932961297084194700006559847267581335196352714058165770993562316752030293851823740255551059807546463656080662129824154771554417779986494594828761607320609800800053278665075178760976387268445050348986760959909253191834040256648253692135491619861183999830843634301060357276898060878673155014197850288086261823649895667819812650346765268264502029826170745203710105879627893921017077547360230149592734491399281271705022366187770957229724193572612451629950147782082886558716826462817987770828772513505594383822194068302714767792533916680415011162303333461765081742512609255428071847148722460843848817487797985369587017813940677651710901016699993844649081027301007833269815927378487237897083349418525479893691541483324926949562536032731691658906410)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334986226631124635566015729183552705543,289792230989302851790598324310127547400,1287211729547928504647561370817046115738516938911126540,25962603507745050016945417319388173,281811021314183953288591506789509633038,3169243775968373949579543352338,34401264523347253393620483181909012,281816538684202956139703954186714747926,271180036964461581656322212317681587257,3644646608061341673967591003194,3050580465614582504431130121276,2308629783948027463517798767140080752792638,265862394982954168886372903193915429980,30830530399281401352353118770599006,30994037522090575153807239197201504,271182714549567412066698020513477563490,265862394705648344612942549387177366630,281815158995077412426246040418568639627,265862475835275876673440246468148991117,33103002145452433817909320525550735,271180036974392908297564157524103140496,5689293989037608750541672766149012758752517349718042612881,1644360053834293209694398007047724105929874,3169280052597579674625787073689,212690516010915964745421159140854600858,2341300879343272075559443289259857728181403,10544838510016188251533900306310942291436749129148376814753,334985658634503496242735626774791328930,281815159173344404860799685675424421027,25962762000337853134059480454010020,37321971167507623768772767603922085,200727545178482882498184913062997464230,29856974740725743986883362989511847,303084186616802718602122595749840819368,26936109651121710621469832621757611,303082807383240319157074194841276257452,233962301564954213651331199555773404333,4009412383541299056503018448922265461887628376455770830322483062289801540888073390,36997412994931793837440328041501872,22068687892318255800852101250421937,416153884818533006667976510391417028990817581251094522551306048853553630680242,271180037271499726651875011740520158387,271182714549567408672370972777689912500,4536115777825355249546074100917,54455112777958980424886,3453610357190329189396144197744154892255154559952421673365904976191764809536410808,19148456740462739592814643741037753,21905774902143333542426947486848186,21905774902142890622410794853307579,21905774882800077508576728058008764,21905457970150020451226353882207421,203386325559850936588295129537867519166,36835133924361464179372770690438335,3288105366537777359709937374402,3644650234838854561045811729605,3644646608061449760358647895238,3169280050826692261144004302023,3644649025913052998207131882696,29856974723800044120025480812860617,32453915507237153225034192329905354,32453905642403350847595833983243467,5397655544949697129464526443724,5556111869978225804651614344397,5516497788721093635854842369230,5120233650661538181613068162255,5437269626206829298261298418897,5476883707463961467058070394066,5159816296010221388152397010131,124842339787560980496795499490058519513299126528536098974393153002221057834576778171421910,281815159173355285193176217340144260311,32453905642403350847580440816522456,34400779244806634040597222914266329,37322139526144040796913117822325978,29856974740725743968868964479964379,124843007579992681545051077248060163514697814969564467684359857888758040033483968140973276,281816538684205374286563181407927276766,29856964820279730161315023095764191,1022706458246753909464677267707542363281713171841815655804699504473957803834365052136480740576,1022706458246753891369512716780385912593974027914798196880807516330025697164278257577675363553,1022705463600281088081920679766936550954898623314157549067812004021116329488508595067315197154,2003795266946496588842850655980383863051491,265862476172011286936547585587996529892,2003795266946496588841817638312256127669477,16414829489969284127477428128339126327112668391,16414992826172372935346372078371774988754130152,18057492944369093032942566231189186697144977182743197530221634963096994495496077697004665971152105,993848156205877428237179536917616913653569662451258602,18323786499961767731601137071716238796197424046257102994264219926336235828379424586378034854237419,2285679207665641884785925343315648010118619536981550773945102974976414821079726973675665364205,1269244030291975666557491664586777901715683176440403182,1287211731688832716795413882423629771671471279035389167,18724284065217381094433752558478957478207054694806463780631917262212611779179481999751404489020656,904032306555553959089378864881746533872071292051985649,904032306555553959089378686600246694100966922827076850,41964343434077515671559410883274785456875522759202093493273469692433208564,5891161413414810110660062902391212885410464965987088288842530556384502,5729401733411906271892060811869095101368642099451844853955908894889207,27422946905149825990960749471700216,26773830569670458128924066040616185,26773830569670458164952863059580154,41945072953197184699051416328705275,42269591506855611425834572349281532,15239491553526135909024665375127284792554415959025023460614803848988960488154117608702,3169281252668782003083959244031,4728297049178066305686955455784187424462181632,150114232925054622475441414045888663438484032627265259138186708762899263748982129644969633437355087105,1229688496190970283360307844246885023712392487069935013515032675443301526501378524123292727405447587566850,212690516010896621932307325074059072771,117320226053,233962301564937288689874613543615075590,25962752096817538832985289760183560,421583295555460106127360919805724862061158336044917063835984533490372716172553,43893095500582367861899587016168714,43893095500583696027472894103885067,44542469367490657957002076502627600,60668532072385669860291103273537540895378305117200869914416401,3644649025912530536666133599507,26773880087272767395863820668867860,233962301564937288689856594746522211606,388070205934956382462776601,25962128096456084878763556424652058,28559851264042208053654481267594525,318453867704908568392343882665666659721301327002898603685958294189689894081823,147926982200271610125917386469131093029081099071754192504272290428852472032063943198902637656999728419,271180036964489387983281088936362644772,44542201954304300019425623144568101,416359259698674223012291819686494040668557165910198176674267534630,281815159450642974103518793608595772713,18725465645550913121295735014996873465831073159005037268296796653346303326224625973754668510352682,3495972896744041673226151105835,43893184654028370315877685861258560,1211826587187491565645430532082929648544670175397884111563652657526922189065563131813278752253421949457729,180786691213895330479694563797010486594,1481023850745346749501718801246537436632389,99063207238,27988434022646317609152792042210289028664153880093375529961606055311322330164495488378,2308595886605814757216916190020372488525179,303082807244580152652856726250561213833,381802056689043788538808180848003045568352422169136138304017929610,27988434022646317609152792042210250116182881522503383876792516871245092503537395537291,1287211729547928509964635652851246855308149442338887052,82526851560957579097616594189866297712713660177346735116087164960976388665445197474005742090251644431048209864079,381802056787105552991293862712486966377375384394383945626106992019,200727545178486509718365614718744728980,1916619174419807798114132887580367580009877,1644360053834293267727412465343777556862377,229281251513518637830016956930122017177243608687292980910114120360530556600232567417968065,1032590958879323505369279301661212068252866947046293938682673186966985921686329992276066590278333916878308,567672883324026570911991557615230479169245161568531653687993917065628678234487112557740499702023443250892733476345343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 69309800071906003336173678146793612275315081098787575307949734550561641440266359162505038255027321842961872544391087415648833746071623131819790885737065459555489055206016513238882362451399967616151140261535413931822105269473860726262738809435819179001223104351882036809560254489889310009859881228207808370986200075524729835612917579289902727193602623308677590543840231119486285199104630944158335889876397252740774772772146311453229252064172653684442062200136766276556389886644788381037003376712482176203220300320639008363249804282378454680453354601807332599741240954449038216362692989133803657774445035052631033383346866367432909631564713730831094356970664214890138731471360827100679721871795955196987975858056338178770103567023335055536443644383645004948941728711073266566000505354497636665717776479043425870038350915062031931629912157186263385211879570953034679963085132665143209252921825929734583062944518827687082769454779782794924440184145348134997357203908613617524565733663342820393915201355094443091304001993029302512269804419136409163437577534976229178700580797633584946518148151322508722908816296722660561778397299333407642227107596334007565190095623258577152376970901368077635736253320709964536861890296980122182496844222743749745937690636357470155213498780295114699637782265225331304799771944949325008167506408555723694843248810200448280369781039070873161479745103744785847220470285813183636361481040498899424583563941382243816166155053914935686971917117584032778714510240539852207544384524138679818256634944804119542219563668646211159713807756812007961570979374954158664094130874319144612543557092074673448320301398877691168029672147172458341336778734888127466718052878394516146447493178566614662352326320028121635728703186913549531800123725774118412553491126634166289497391100121089085497541687567849661473297773444363806039833284704399839592731708727688188793804458888689552833347124902186404861387186748776700877069543530347423682326096032623444847141328977165552157581534182153444391632664839164462369428222768019690899534162508890518040908865408583838936943034197555424058708232470954294085308086941720216580094983688054130992651822756666813721699910794072821975257388815791369200636913003187946115241443885442360291149727975257963253490932926629589162876705937235300194108826152523388790247860435345046705074439095575435985751429072252916905648465454332570497660434592876362920080990837127203489724399680514174629338387197080305178128818024734824209212443839212735411281222448158907203168849445987788777967554143798355142604297221826485408029208577654607956273759658598851571955295978862353641175976229689879728012654288132527086545836660448521110416627939871835526077295322319268259320683467198352969432154327148477966031096935628957042273986195003106560497512113461632005924074773132980465590881931474987725567626256205391933914905613214972879843025408385444190824339520617748600573182258105961567164952021461768614235463123622191933490974881810295053480474589531745610555388566248713208489555499620515709983836448694915479331652751646252813896220993734481970952867907558112128456992225244035289345598105849113655568724054966357262855484135284438360631267667475067390983323755770329792379050143300987545619570416144825077337496846549245802432043108864070170034686154361537421757727981960697635868591206135134456635883277599331592839474798608376397006549204103073509115750237212216561788211126697391489310728833192848139871937689091512815640345713428309705510832)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [32845106245972420284848174291742603627233490575255050748121593873793268812638999451159,46606696265406812718268294735677092855596635646967618192283162,381802056689043798769498135243514561722664847044813193561377084963,50825227567275424678089929437257779065645274104001394594027044,381802056689025829606688658712944158689128004483390606204929840677,381802056689025838375876975777552756639755596642784641806356452902,386740177666850606424802729424733700018132197271346615096289007145,37190671919344233387562,46606696265406812718246511347282169654271488056863743905371691,381802056492854427754441870078394446653029321952272134804354635310,381803061393102430052612515509863756382456377088153145375943038511,2964487382375605909628607960184535084066619236759627753095426758917122261707658800,361875901168897205765210932639713755379219998955801376807311018787777083348529,361875901168907078591687604343592900751576063610143818303950014038206263334451,412536817593107009002741115738683699304268937038533639806473056890948722890295,44174304341906397114564338304079690076365778888121680022563460661195052600,361875901168907078591687604343592900751570081516185947907229446044108070590009,44174304341907602367149365764286488766639630173323950952742265290937079354,213517286874063603412596582970558147081467910854064814127292665335862063797819,1022705463600281088081147360650152577531309351499794885677846498024337526165093613066631157309,361875901168856067548578008280956069412124912133268077657512258379270347789887,124843007579992680771731960464086739925430019424182414557480731445997929688484083324589635,318453867704857556947205509461153754376151091297092631337432218334424116237893,50358269068633755963583673727203100325255057560487844594063263800627566151,412534940210247731264329804658083859851806888838304769884242694121038619612744,180786691213895330036846605238414874191,1481004571746467187767210688394810408146512,21905774922697433659117078279460434,26936278024267008336379222115620436,36997412991305459100454209546622550,9809162813379557668365207738423880430771185112591521814103,364890367446768142612498218911770252890,66696020751470984332238641286424865389959195665997090630243931,32845106245970874293666493205576838838008013630672315306000804048759200214096226457182,29856974723798420806612965607773794,29856974723800044570458016686970469,50358269068633555243456692742603749049924272961204419788960762730693006951,271180036964486970131641859677476361832,27684803079911513654845145905451257662656672195063778132201222107348147840979616142954,412536817593107009002569392428294613344102461835365420596361321440977960048258,111563271404801332527346795733572201415998740348860449728825890317695318488489317227963849194869626499,43243523518530599723453031593023111,1921986594551649649267268345641602916652682,412534940210247730058954548153452067186166189700655782669943414153208187328141,33103358707245695955364507380619090,2814900152450046574232880324222248418613075,116933601584033243986783606734005638168190645180246,25962742118342052648240021454493528,138253991913213185178547718289151760218,3644646608061215570974169536351,4605873864105065567529170594468901090043892961047254706849002194910856665305875430784150388231005853160937313,4605873864105065567535138837556235822073958345424124086340002664171707160191321233221695128239709729643927394,4605873864105065567535138473305818529749757548025016556930207668720424837915160998506868302195156253667333987,4605873864105065567535138837600699984341087764466775344583338820787362834302927209812846840498748371425662820,4642603438132039378780589070897462701851863519758746215548210801479006495825850010136053462649777565697415013,562239368134639283768841423868246071682825495988581829793848306794960518136479526216353624803454939666278,566724052506352463230052324918351987733327271725555903689573416475330300826240116516040736288688629192551,4642603438132039378780589070897462701851728716731790073384904522895877344157726425219370448655315282591586152,4642603438132039378783573010360385583971790429263322256668843416416317104573975185671881117896429124626519913,4605871624360323389730928280195472884452750825356820825136584051311308265604061010144527886503787301303326570,4605873864105065567535138776847832940019924879190939498105036831596493439811961194102557323898950816981161835,4605873864105065567535138837593289290629899527958260730754056178193654338453527696437114627502681987397818220,16458891953818143569227199245614054489710499699,446097317110909466358945653,4605873864105065567529170594505954558599834143581391351263055708932803843568081893999569887493978110914828151,4605873864105065567528672906811624435671400512584276292480698395943502011783642622859642195697708155384469368,2308629782568823608051042648757317378774906,2308629783948037376709519607059730924836731,68632735367997959444438649468149158622977947724324119374029673861100387919690777046322311597943527293,18824324472458768444223765541558146,281815158995071367797147947480680503171,18724284069197120667711138645320294120648984460244543699211321149810877342765473469257388909664135,44715231907040337172361,1022706458246753909464677267707542363404333767929979403097081495407894508719529805666416236426,332327446041756057327644805706848245645,31074691792740350234696184156952465,334985658654310536576153805993287620498,8624598585805826561456113536643932300195668304906579646888339628299118392269336457462938952977425031279056787,18824324433768419273541641257097108,303081509101040876746742897576557942677,134831242885678234715287371766528706132179909973915,18057492944369093032948899715470090964887342914617775002287238369818123393506032676817687117305756,4098323520187567849958900685622030274409743911142567663171931476822971361512396701,45191149905757299415808976963671966,503902135624042852718770996602762941157557002569030496830236634619717635807136,27098557114181036642074975015212962,495762823700313704361799607863046073484540961140204024033463222826346397210531,18324491323859206793241943944473860684803890567935112633997635943670120502599100064560271454377893,3379486230202349406288460828804480191077391706533436293679011991964894754306791334,50358269068633756110712225116388191794521201608637277127883082049657247657,36997412994932088985068412476889002,3468433552759780126904382731476477399857507416581214885094602233285132361678460844,6147249642167132996697464354862654242360729212974046938189004264445869,18323786499961767731601136740391967646825115509843540874656627346728053768944406332668347109611441,4721249387824422005551320184501863781607510182692386080892346808185265024029020409217392649928360712250507842492971620274,153396177005747100392001011715457541212150435219339830503773914904948794186362774223747491899903317939,47371563053654512605108,2341300877963998888197227455792690379528117,285800165773683075890510620397005117368,114098476986,1731605422102661689226097070399333031164122658752200179372081644039942719990301810051041728445,1731605422102661689226097164805221297608662832438455868301989330216302952037772715982440372160,50358269068633756306871654347221965664389621083876852631081689689158326209,370019630574273905952721011028154158617222090221390097100942304445657800677315,1229744545124946597377038423761199758576238363224442593035699348088920672307927552359629736678852234844101,169926752834047646088161989201610698777929542210165146904817187463354637590455655477877327540485213495913962518581261859171702727,33103031854804450847416890883315656,1229744545124946597377038423767532911829440769969394000139510360876185900767574743697682709924831772809161,18323786499961950027262072075373061533655694054465499028084200565399450569270537621463288526411727,1747827161026359502094195381435814470260692,18418567331989838239479334831396823,1023631979910612286041708256605969034704818150834500186873480744410914579697401412997965628431179619506139,124842218348507754740726944530755009905559174543877306474203856949212904890002216930514914,25802931518892372984071435864782443953888866937878651797472107771153977083216684029925,14117933828226495931652254580348903,1121691655237300150834832274096994375997419,8367245190499915513638054174577289395815473278277256181037652041689338712342325083625902262054276096823924717,14767376979867085314798589668497392,211377614943473529256398793441524401296199206034963832435953870215628475389719904439244787,4642603438132039378784070333552331208346816392467411748476881099460359561349011155780415637514843072489428980,4605864902938345415858646524254053478713379599547874743888118965104900760067569510660921745157383627262400501,15253305135825641783819228372794771934419589611414982948047378537099770288371932575470075518392310,34059274303611402675003706982910024503521952764435737713061118849948453744341721454583,33103031852386599208192030580414457,217632771237051438644795386,281815158995067740428888890052562917371,201349228215771127674622842216627686062268336547902843937154863542871684684064065357364516777413791608388850515833133667481424860717292558335]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26735737015047637636527995552671504604483118003195741846369178446631189798934444879147834559579508712983622335276638730505216652991055040366702840554695526559899052891130145519611659064660267874862607652380278182827834153255227092470158240848178671470641914872327498338490195418066340320293902821060045088196702640349855485989973199079702667691083094523857207581395129900308799863171783351053562522958440368111990638233870081044197190556181189460084640445893951304667330688011627962848950717999433419781848055031042518605075606877388437397660824976561600187819987310190106528764361626769893164393933134052325379176664956597261817794989515503532789571748448114436148693318990460684676071279606523249111779111084848956408454548817857123248744092582396652979022960616173318739866374658990102774013499872820590860978490898500102354393109001809024938280056403252057348027404881046729521180048317428902255202312784357020044490025542761429936617312004429105195491732156294111439403301129665417079107470838534106936284263890811393034293047448369204460976554403340145350074319336637616531195614999783778273019566961145544482642087589505738202930588363167100069775377284595304817743199025066203719520695194033913530766912117522309037030844909755907805986301245715208632814134835585600675445130045836357224041343549498500510207992027908799119248947307540546085975407465802965985754975758737639343000437368219480024019099080651366692551600930033354149272501053784884102802458827264575829674789878034641111523085506839788304193029492463007697205304422837590477565488381610926874129644907917246103443018146592355033270555013671296765998669801038907401004701252897984213532222441354189573815908079367840125811175759562928722403054642773936853402411664957543913717512282183691347671276424681384096792925847984480553378279975724525661068755538760980362228241231250738208621818309861672895301243680042100892002822119197081530816243080840774216523772789568278121913460680161663058580112493887596530133441959578644299438466954727387101899272472891103983988722070559932909519974789238662793832197721980841553641762513139222668382431483073161722762791565023049477766685402692449090826237564653650299537840405744469368883595933681673532254105792727457564037635209715545413331643696231986087124780584144291506295868052228366347232021700728041010836192168097495135225489789117520061402726065097827508178196090766566957922209111785687123921376152661754614379443538880359106607618983484280746974226908689705488585150389120829277790269937442540646780842377774479803837051116182127251930950943189985695857800264634205154316971984202141543438751772583707731917724609552803154341252148163093808414334420463459662308966448549669253894045991739176638785882753989801516856314189486551282644802746011749768010900387858106415856760671728559268395352215762148118331594022577575493454175336447877373688802317612293538783268796374167812274563348778744856262099994684365139508812763288955870112298922306020073155027466785383946620314495148637144967562603550636513120262493190791226289600079402089021743002279720044707818337466635879671318121425442291074119414384771534571425168578379814426354926347218458556388633422272440302552656729360306279216139905314536418365398276188378043726460430499870123376563485781499137999412880240545347264494352117597438169103910964947672908430146738034033148039740922153053432806257309565553578795147573060984815616979496000413943798750233084161616735917612)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1022714912741772875837593909205760859358615475684542958008277983295501692430979018733800298496,3386914111801487189905900759934820488813145112649173097134632208394351875603208195,947461099413453892906527931056601310959627,18725465559512839703435197330658259527448008389583769349912734322406587085026672489676088538306574,122688935972,388068877769407265973049382,164843095365997562055793276340720113704,10348547683050981102456519965861136751056394283,281816538684227135836759960266030192685,253903155390880391863800549596955646010,1287211732179677796200997457330072331385400454232152123,245271125073683781519796893602741753917,180786690877116401986188172019386980415,281815159173340778526134768148231231552,152301517024635070238986184391242118469567989262846140976566309425293411618114820193993490480386807876,426754503997075399563647045,2901987845311006421903693513874058344994886,6147249642167182036554772063306121709465598022867922737840914139715655,153399414361098418021344641670230954439574129943381527305628365889885649738134660507081120451816331337,211377615002766318601995254448187446334672920517630461125825294214922825869295021148346443,38032207365177666590970585171468859572271038847336683656394954770171803643288242001077190257108974964467419945073,18912295172821465680104449812030700557232773241,3268295909090913988742438033530,2416733410593332912086616512637,18824324472457735318339504377698430,25963197755236404044468907309570175,2009142084206316353665429595411869469874305,6147249642167182018585609253829584492922585561445996796218256290748549,124841914806492439623885230809513171150438960904197951588920220688965660311268727849392262,213357807742475525157982834647926577287,16458891953818143886143477998843851591206934664,14318200103127936892524263376819500503204468873,14318020414761881342623731065165554527955425418,1372134160297542515095617588001449681361036,18323786499961950027262072075413503099160977362302671304846250848344211144181603366128083518363789,2285679207179856090629120185361200864038947106299617149829310451654773473320299336125022476430,1022707452893226730846660482611470466149147797031006073251819155817906197430775066207961225360,147926982200271610308213047404134695940152544935355285655777548588183834950261962473060251241620445330,147926982200280065106774028187321491278044495654376219120381853318606126980655918665400199461073066131,150108459007688294623442067514092235827215837254131970178781243098450733634886090635466213422821283989,150108459007688294623442067514092235827215837254131972005747492742873503882058274403910581438760884374,134472423808343525672186717381100619281996276275352,37731428787162574489585532934361955581859801041374970321889985908907494418823570113579222078681563987777982732443,3268293491239238730687069657246,5513722160074701153534724691172938055979544944071520274107080012896415,2060145019191591904061881325728,15253305135825459451104823598354593435085640035356995111702354348868664163642520603815082202503329,1731605422102683928544346829159890977541334269271027837675196843962480024004551251703274674338,2236790344233636477936491527239511371978449460161218992091663102599524533862493683232458152099,15253305135825459577088428258989647765778739839762162669417429783662821748905872665578655108569252,9927283449540129013925380333669091705737907028267035713012886772297036982191584901479986459210783618019629221,3000337305900024290004712972292716319871530318692217688571844940058210456307663852740240186597774658770069914267184174384218216962214,124842218370755215836615815936102276025016755896229880505868747468755741116802019708115124,562239368134639283768780715450889564729008650445663546288220527195913172474986828823796410679795592042678,167497494330895010509609956180260985016,271844407573464186166708255270979115194,154207648707907483289269317788803274946,136925250427841938644420574668698065092,26936109643867417779956117622102214,303747420925522479700060763953562917067,8141604095638547892118309990171948469500227379693858658508,282480259840127418054408643319870986448,18824324424095979590810715439765713,8378019454101313379102178145577476224678084323631243333431691424945588646206939081698468363507937,1861975724588091038063870650975925714545189297013524361484028168447390930156709365077960300773,20445936680997507036857542363846886,36541956938209240966662420811063165305217582471399,1069699889406013868998261840106,343615579006593158382684746884321712363,200727545178449032575235703445299697900,1263269723478252736305736093455941511682285,233962301564951795799691959301502408942,128626952999588363535025632936630347485101756389616,26936278010966315509361283783071985,370205900027974678770231356408006351090,27098339224645602340967028900698356,1644360053834075383029894745736218262575350,220660366912704817580584099726724831480,579284300198148244279009890291325492694439033891186931847733025018,22392612131991309025996220290668795,36997412993723163165631924589041916,13470597561010530459162751004985725625084090621,50358269068633153533465556648889085293134740104958736176112142987421817086,2204197768126469242819149315453080970529403599374531800285634065562062822575261245980097812735,253903155390880392306702568941386438912,2253086631558400553586096178145239800450574181600170087926860979555210135287567478283312568578,10348765459113187840815953713333147592050350339,25962752021862662169265993107380487,2351395859536136583422674713750931461575042084738671206971045354175306791611304959637725457712115304706409960795431504261951482239248,215531302575405601540784089257597281338668368332429587,4040897443360881755720910543125,271182714549587963953205421798855547158,25962722369331634527283676212893977,2221506862812938601570791544826171772115226,37731318694748697129247859844605574240991688021671814731239643105644159929060363464983240289424037239822233999643,233962301564954213651331181950702229789,562239368134639260889847554803126931842208363742970280646642418730623791938400761462403071810643079305667,50358269068633755963577687416496592952883621248445160126881884872193087941,562239368134639260889847554803126931842231401610339888357367455015260071654961344469140065836935107680750,37731557218604760096664697008151047596137709786873945028606096313939169499500565052556876565806098738179855194617,4660715610766132586961034736059053129703102372576983547798178182898512973444405799894727451221276066651150288848482245119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 489300964631701381507346799673703721025112213721459143890833440638741568236918590620725189189208155342095598321082040557167695197488341983711505396974838592078442612117324468205437100308806188736991901456622509575507647310799040720180599684497565462464536037066314455973315490772256735124365972362653494998665509574314416268293821940136927975238053325009532290085356432520763072490564211863844644646123567098572333215973542456040905842149439133468464770082990072111332367441821342761276129918209154472712866931478122376401190191278304558460885619375258350606164835828396722687781328247616412083312368501744121111130955824649546070994275692701344232361777517553926219315859754871569560883067154478415447101696714951346145773972455504814202726254680830725118320981735957897662362640945963781542728333679556869945361843398994931048104978241751259538406710053797768837231827854609330063817515589969133697154075048200356698538163482187767818561425313301210908147078087021601694820893017706215674223395192190229824628779478833959654906146567029239340293475868768274804279364457974611257055236636607574277672951373254164923305220150650705602228495462617179451543159646042350988246597798506766190096191332394877474293806846559217774304483953025213410936096478373717071028101092930043931803423869866227611711690769940377454393865588001277609256062532872669803211098856584726126394411842943540525562845671455448725923891513319954025895685645427977623634693002692799170332046095930870706499817708585579765798513260024603998545906033639449031789111663733796861583006293100746665974119085203511576984307107709465285231968716156430187234371550709057720973157872292958804434053320485282137466996638044678070165233402228902257308467130336280554553345057703439437241400744320732183247654043782796532434710860333611151053157363905934432622387636796181436309290941529071872383740350588783982222892778391799627066932843402287130140105706260578161541762347543412647599913377727466525244803248619644878257495060954409134550844369001301961062661769079476038896482754367916952124498857974769690386770443423843745130214448629242135316998627684900319088539403844724415769611556639892448523777717928796416247524590410521952572690097711646592186215856041083186916444901233673384292716522743187037544810955472851230110803565851088049263883119104486282658378711520550174194818475951363846712734767715610867894849447549493786918283608932438451558638039575305141079794599907361796238376048652612261150729899448793871802115432258655781512734841435787658775239139312800475285297827633652728089866102206064036691827766615777503145050653686186296663231879254161020043136322423031221757049434219712806655265162908403628304081560880534388053798213286600752146839789335912373284921768571600902581836544807199164338931808881015453679107397239341713387502158565376514565371330948904421634734348169385426556978013568552999575627623396045179765596332501597906210475640588406124813561521798032680314094984174220296449114671436916825356559128045772075137755568619054229630290390430688381594989445189756078953314054377787084140364586023025766005084193811421203841006213411485926137477857940107771783034357892357243842327724430312018143403127808020200867522168801927552630838419150540368598134307246640527234241116106956865144399486506)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962742118342347886217193354467885,212690516020836410021160787351937489454,8378019454101313067821376842306955633196359332546148905853069105662448222823172660761248705649199,546329209269126762632302446688593689638892361587204096438724303411,7185372117009398029274453119819309335642628121213823821926423788100149,212686783750385253642010752775200610872,3169243775968500065764688534074,289791906777763158809924318839562705468,37731318694748697129247859844544865838109633988205581546651408139811584715339984104944121151619696480909571234365,33103031856012343595293780866767422,2177945404801116462586411520497713007827520,2373975297808347677849115158994580443404866,27423036036831769076487460338375236,447606166437974528901801482594923707482724822594568421091072645705,2341300876746955265890076960502016124557899,33103358709663842742498945082858060,27098388734991847698855394204129869,25962742157029449979516414812232270,29856964820279729855037263354239567,233962301555033768375573552548136000080,28559851264042208053669874430384724,25963197756447100751516811624716914,281811183622982011441178835392545430132,287048352691984286750027431625254744387227693520208335514305481067244883356500878233321919963883367025034492083026991879897750143,25962603507745049944881226211433175,32453915510861569230414072198470394,206045106079863439670147307086117804795,244591987919674398055284683396248673021,29858074032689555026017121912396542,233962301564937288689856581540302854911,4599941689703734658793138552216490200714851724172853603391093429394815912217748680813797140066985760285719859627910667012,265862394982954168886102676221156924165,121319354978374359577964099074269142554329829448455,233962301555033768375591555938642795272,29856964820278106541585164924263178,180786691055414826935007816193742936845,1026790974290951742690715599317659497270803614197463919856572782609947784642296862262142540579,22068687892321207279888501615794981,109644320599202574022550776312416240568182202782607540104904486879866603149697636055831219647894788903,44284988402942759684964815919895666147959615244623026612118994309193571113,1328608593064991692509823165238138918017840,30830530399281401442425111318010673,44284988402942759684964815920207898362133596898128478006170464654143691571,252563705030939839641123597313348868917,37765354318151775399729259010839441971028567974918134499507491573908892021910002111931453970606634615800621278318212379941686,90988825629423440748023746096770632027795907943225,30830530399283615249898735058950970,29856974723799896870402433857526587,13350941681958398997911843274380624251418529041595177766010013035338814307471147661845202616195903,25802931511653600438297034970711865985710290907023479665587671027468635808056807529282,149024512413969126880633053137719831891564548962027127302685901456747304384090935460839742392570911556,180786690887019920381739585985157634885,194755084692287407417797688561423658488594925230921,3268310416200443119517873314635,206045106198705684326987529014492207948,2177973983284185192088931761632634967268173,80356661767205336419247791762621884832238187176470805066390351,28559851261621995051022207056124753,123225021266,1022715907691809950947986433482638424646912565069747765431342288491939898486156593654120586067,1256606171275974164794462074135897091425110428342715906796133526123227673469237672472352534195385871637335,55317480774393079148237159378199015170410551705686610713506342174735359052410281906038076130014116178230494993244,8141604117560938647612656664960098464539896412902682368862,233962301564954213651331188545892686687,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370071400,22343152767422380854646899666514049498257025717359516687165796194266629293966035622764,281816538684260986054893112661829229423,2341300879343272075559443289185064362351472,29856964834787577866451322819484529,30994037522089836995798518816283506,993848156205877428237341806108847068824440280237316981,29856945013239396743133605307784054,29856974740725743986936139547646841,233962301564951798161055375507745414015,21419521989665897448954030291262337,233962301564954216012694591572492163971,1227448751448804705342069224414991309396257013058332520097755959543763964704146491113839557580317253540740,65538338094624801356012170481416887825673857140237723459009277054860125241146281793985043056103563504051996957573,29856974723795764439373782738967526,8141586158628819130934744450660123121291832237798641998823,3169277632975053031883506981865,25962603507745049926866827702442987,3169263123504034410500541160428,2285765245739059745323609668451258564165390266958116605458247411319128205284533267200346430449,8478221256264005116197186617928065107835130134444210504929580149092703079315515249806600342445042,334985658624599975928146333195814312947,271180036964486971459933571157525797876,2003666992550641086477705107862196843879414,212686865177187307444816906229660818423,4642603438132039378780589010189059819797695250498605485149938690320663623778366386100232644314556369928821752,2482854357028789677329333220856673905941498,21696115886713367581569410883856090192613504910596813965335551]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2800109044763791080314050892918909710857029037562229768869031762913746390801740863953419344981395906405391215429511854077751605021973075208528391185871626162277576561777358757962286669033279549223823055722521908293800916994039659150029443376180614058290487721040703319103570466742354774244095295417956490318116173133177696015091095788613287686744288606409990221680381837964509545429808272959298414031157968194272205633539313114647876789910197227326505792243153778909427425222365376312051287817786121695096202289644010009839436394783708426584892712781835546473013410536280619082806285400096448921729523306569506388675393623562974783831689358104316571246358851328004835146846532517786186430144147243735238908020291716524064085311016635400166411660657315277446876910484593356116543152730694799677155446674313086816914206519116730768668701770670418274260816559528489605697094145834937601489144565782880402789534297162051573211771006226786368922704855409749105690358956258338523955713777299133238974790355035040864899168954552071216993433970996748549964629537049980591510843139416207203989201208654373956167722102808639963210478164951486145083295257876429357834288043840613041699568118747345483200929668600694688069406160144319314380418915996953113739710124934861914457822522173553402726511167579650044616700189368573459129067639037983554322339900366022481749063742559960889631994270672718163883917839591156600048056216236005212948343200323840408508531900440160030404800514054362153376212281491992013640773705817710637804635444165530292080612855861032175814596839407426147048282906461623935880073146044160207675723012565101712501417233364853950447008724473775502893086672117750923093279096788360623197057839261240861316905738254459487330490045201976964305399186217513145000654373685958036072266096768252458322417893846534957603216745791078015041882099068220904737009935183414724203532995547637913020698213021980070708108803675202891003412764267614283470250984856622093576648322560842131703713391073129503466079077684292448824536917210453764947186633768421361830956345216045921917437226394734149234121883489186248313894836387680461535037477845670715917293740348868496115094806260482848092584393191404081127281750394510572332684911499610189064731482290357574965094097389764715620002057536828136824765776783730106657696286651223223296019848226770858183956763616115066253157861791459373679456361762401807650372906695838090571894729022233175627741558788943551610374030009811700161137212219351762420426923774863356989763947874978460699166878760098455955744062940581554914402542408669727158734386545473964308383185805639540471831340464746281776663865422964656096947575640990417030868777286542511372165688986927475357852742707992980212968856289838172983352529940587848830309404166104956737389603771063742363759426796244118225185634884294054861026645930860002090228045170252927486022015160029991576354996316307867971815284023960426837793350037072551621069227535493699390105604263333484855374608722210839303340655289091732865763913927662158875957225578840344783354975541864813737674481112003322247151223224555818568286145463243552776431165980337532682953160790449033625442428348725874517808956686116617203606262122760)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [877076629774086410166747934271788569830662515753605264844727098368,454392566466264313608510073684931527508211417345815853780435359698747357384874545479937539837297466757076514446089220,2308629783948027461099356543830505127418888,281811183622982011441178769421579328521,562239368134639280287153639715515339169471899152968583099868638542281835201135893043916345826981001141258,8378039826947875090474504458972091887263246508228779085719603898410476048377861217970647824702475,68633302812891650095189441653588633467268331785503708467039349829065079379408264427829127714885966863,2221504870350317173363283424782690040945680,5405882373406098594356056630824859533284996366381357984182665571900433,5405882373406098594356056630884752552933070998240594174608307477978130,60127351070437190593921574264703874476449311300167348953614292836318118837722792661035126981274688789924754332691,40888090232353948791050931809249413838081476767848812081081188393204042146609329079570352068911407697343927131156,7339764534965477367422067170984359677300941320819401661152836014616276060179403894680698696632290286200003605,60127351070437190593921573767502084523343805405848180058811718266452408705841470982177479323030392930895631850518,7339764534965477367422067110290781802165924467668980498380115519073991126021077108111270339857489359955663895,4991221952191644139532584449371266337656430269512794443491356005029773967546159411112244000805880345944759320,40888090232353948791050931809249413838081476767848812081081188393203997572346175292646501932387978135061991103513,7339764534965477367422066746025539502922707057186707710905322105752478165867734387939231046067019267872758810,3644649025912854795834472438811,4991221952191644139532584449371266337656430269512794443491356005029882857903574111420551542774466765566090268,826535263452141068425608088882530005336250573865647045350552361376223891527200149191232624525579361819677,29857420399139886651762124353084446,334955235183443548496289233381371198161563457682217468568217095317127513265023625814088045252177566220881424424213535,492563259969021465345405536377946352320614413063755064920037756352846092053106314451490052442448783834283012650015776,492563259969021465345405536377946352320609889714265069452186653394461334005862373645573559454139649608560858525441057,334955235183443548496289233381371198161563457682217468568217095317127513265023625814088045252177566220885823544466466,492563259969021465345405406006151654303963236990446871010828643275315205709211897095414287479778200512380449337744419,7339764534965477367422067170984359677300941320820807731941562631107375277010202411957905624251850229930892324,492563259969021465345405532316307602008343587717009310676217522529713585432401425066460538334170664503863342622940197,492563259969021465345405536393363494095774479554666291902383270862999425657209583571065301210672502790590690196823078,60127351070437190593921573769080517823284129359986488119532847675825608305880289912922274455021361357338469047335,60127351070437190593921574266767989825355624465460809444524380837695360681154434859497133139781500611697066482728,7339764534965477367422067110275956795246907854587623143706596798532161556630842372838767819911091317268126761,492563259969021465345405507859442683637809205305515420605720837978114209919491987875344572666718278310622495686892586,60127351070437190593921570783623374467506006507020924362474912629548079135475545699432737101877751614608041417771,4991221952191644139532584449371266337656430269512794443491356005475908667525846097138900227540660182159825964,334955235183443548496289233381371198161563457682217468568217095317127147889614293088358494330969387276240493341678638,33184131783868959159153752777825327,227291958567882206794906068868963069835242752358579360914010473197558557851767006230223920,25962742157029449907472015451135025,60127351070437190593921574266767989825356176632149890916023191091379372529583507178416826759499722632962112592946,289791906470745566143690815281185594419,492563259969021465345405532316307602008343587164842621594746023719459901420552995994141618640550946281842077576830004,29856964820279729855037263085739061,60127351070437190593921574264886029336011949428010872735740016970838761207914097112521031915955075359376740031542,30994037522090575153813840025558071,334955235183443548496289233381371198161563457682217468568217095317127513265023625814088045252177566220881424155778104,4660951431708034627252243286892734693960079443563371296707910532274806703618282341830769252596034356899847225,334955235183443548496289233381371198161563457682217468568217095317133724870027857060573190050284146837712074715536442,63885019202875323758544743221630929069156716543714120635054279795025541793102023741103075591371007868000849206331,25962742176372263093368073793346620,60127351070437190593921570783623374467505454340335133900090744787948377225411588081523008953890796753069692525629,28559851261624356414445013590613054,40891804031323239249034695851908159,28559851264042208053661078337363008,453163959348768864890000012083460808172255083087120487139794555261297706845742812383283232282941397931088929980783682,4660951427059959950874967182602785539516422357487489386739410980170395766815154699674585728646977807708167236,200727545178449032575217684648743705670,993848158881901505218739533760214541955515054213405767,33103031852387927499872723498966088,522136709453297286753291202901169286738235859505809262490671597606281466678398667707647177610304769672801829517368393,296348689945574140288227841186072373810432578909477962,492563259969021465345405536393364040471400418593134177082516063787945602845981496057624572976532460079442169207823435,44045416305795588688521115592223855045343114890676267163179806886657699880658224265850831710371002693308999066292825771580492,204452714701770812456829620057459573121551056887184115220379056858884866201516081070158303883598596204120991746652669195761851470,204452714701770812456829620057459573121551056887184115220379056858884866201516078146842802445490346590532608040142422205792361551,270801414913318286274285717724562645631459572428144661531358777881914402120210156482170062014376202504927941764628493752284060752,35039012928741466577871919539174365612626333094048601309425598337269416876324688537340841051866688091259548701201567706094673,66690577303360200516638482261790904947753847081882024176360530,561516319543912922215959295924864526454449673360944031863767831078497972270862903310382467254301340983410666803469395,160040076275618918963952430662034799764676412888909756044972324796647851633271181388475977961954923749301739116933213250854855423832208022612,35040082115720738128665457962067229539456505556666056581336118294341416419366338859698074299967098362641693903987394418056277,287035627384782297781088221893424250680547129484701075069707630912668335503102085794715999383155181923260981308502263036537740374,5516497791230301218431796681815,1508504272357953216397969703284140452599824777188531490794137577759889076398436999330543894025943065210518762484968151435623169891416,23238318483541280446175275881047904752504314972,303082807254484882779267769953964792925,2308641084901485804802017724974763561196638,25962752094399687247799226938989665,2308641084900911383697794528023898035068002,37731245291593440982974487373452417399125566702283440896997468324021930362339737840750702104719303352373481675876,5890273409659752172084026240329684418448683745266760643996490830069556625330260156183998815593636034963938407,68633302812891650095189470601610942796317187678249960639016313146561245789549274292225129693168376936,233962301564917945138836957927129783401,26527433132854000816295371687129897174208725281780054994272465865371401878183329184106831841718425896859853376651830298254444,124842218348513182494775124245815067524569594596050562957090362279310005629297705971096689,117290546968631103260647884819991598511076786936950,26527433132854000816295371687296771161390046381967166617233661079828015275832581814052556324528655286420224245749996350184581,30830530399283614961624373072927878,199441857269635937844826166268036538125654638364023562627973625857859984316930795091958920,523346077309954652229998536471602270858757129002900265380800749943416099053853162844923926678419307919051943479188647,562758154112030588940153753790545385755609970629832840570212191730472721207716478234201398647633323482650276276575406,395289557171672594790091652069078419692295280636265149695988526293425170939900559082097119806013976503464894853651634,25802931518892372970579937169034495913984877391481931261893468676890082415329181703349,35039204557935526398275043075697553692266643013868918825014631228294045905518749686223905947604932108216718461053212649692345,2534437413158649142562425036514580836557907848119386253023059367748699174936898469896359955398816103122872342839658031269201982889263,48253119771932689793712363850299506266158344385043870950294673095483448463344643995671246557433987306517965151620,213357807752414106682488303641185754501,217312732224339974687091684860694511049517146281806246180865645466053720747671516816736900334057326546988856012323907935381069203,5890273409659752172084028790319763948505657273567737892781284278101621680646646485639544674682102548634115571,6275015070586963003126861578716955583437991401422169343169848003127231727771311955897247081129922522121131509396634983248344089436713598552522558142194798140927]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2200430596694500664619274344567895223895350652668134945668438713652177274911458072796772968532951040319446094301428695573620135558244907642492266099847697326109437820805851773099705196199116265640522548755664447399203878281048314352852122176311079862973217241472804974669423059051938063509755927082206071019509765518276245473302145850233026558566292192403262634664616448611695688868596950057268472264586700803225656429650521237958786404006214183024234464759567184959211865477952183481679092273676107744044617696612880728518837722727275314903167482556276047675735545603010809108311309083342236693655129806863217082199972946013404231838567106274348651262049250001444635591825529728013910660972796563377641147249840424716594427721481138153985833634525632541407600289859112879476238710799190766173904346249471039848643038356985883494490119459597003344796008378929229574558746902995285639992434086983883129687365723803583617245965349555099911122169224357801023452396965827246515517882284588635608940852829510995159143031691666341012558523115847912261184880397000300439746575373986063406888638281848097682843134310276530924779102832041441247448630468246610101658061662614230970925701046923262994524925817866342957856434429299097380736418882278895428974470690182770604721932338869085903262980373938118376036189062482208423201471729187386627295672925962299753253734739155664583669792110769640503973601870797879968896775482209121910988764765162681515040975143215664711647677295854000866092001206353821607596010175326620009308804949272809986111129783925649929587527475749625730186547010937957235754684670082371294900477669050718015891293120812300936482031414032269539090102499575559066706613122552354761038496168221859255578361832109050176892917331323835692956869817576534944937158819966619876634145473099224053480898398285119338585492648894051457795306640006315759795480522402964998530647688745181250621564039777094809314801652404469874360510170344065519963189965344042887949261566906009386226610184583156411654648664029321713189385872540356433392336729972034782694087909362950287150473664757970355793533539923770306864500552809530455867540241486551377224255386118590780855678541336198423132553420547750236446603090801116673531037504485262270244577833010238203426322387941975660856239575009823321848362524187080014134152036178053996299186651081096874474379831615598111673133106226809475141179476586339549745128062216179420525720766384845256524851657673750423168445202451350222270269265227959761251496386571876344146886504496115260253949906558736690309111515481972992798177756227867625120909378752624920438116885666670863658065379794125796897193421803469269056995148926868051677192665842943783007647345955008652362466045741103460212506713932424105163870578508872357533042979837399345670292174978375897573600763869032398569624246377028308456414510057697841757841316492038571441199486133143100483850945737795382406547990494917052122397244407404150819285843400865620125562824388315859794908919953842173929495331480886875860965331831253789696770334092937028756239696055544018926668849765290185596075607801734877483661063256169042140532300225508328674390023649456233418262770044326942763222)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37766060429195301868951693721332803486803178874982168426310884471835562392869954544774855943059723394700815390442088277581323,1128899983360373248348863028257893003041772516394598557356573577341860079321495816028933867835000208072312,719027515827606466318850859415244679986411589998383867675352884529975174396227813866167428940594946350756,13470597561010692718386384825900863915272117927,87771913553174617470562887047525703139687437915279353456380109665557844686398458835640425128417926824,29856964820279730287382827313307308,2552298231689506363091609047567551510720753238067388417281609047468413055960966958265800256337280268060834688322303532723,3238208355556341457216501519974185327593903133438751261963800146426380764101794327546700946535574517799078089509455372068,26936278010966315509361283783237489,719027515827606466318851066918288642131259519535199467859273188386223499209080553237767638493591626686322,251167723644561413041971616852101682833857327659469179462577113917190503132397002558808021,719027515827606466318851066918288642131259519535199467859638697638148348004055511995099511164656114835432,7153657202120629348515689951055465611193405845541146829709054824580535808981986426062666192968020898969227630090118041999693720497020463874417755273867573698559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 103812455698109621950071580354535955872150590239472811449910907180344882766370663187947894371485763976781694849725989093547991467541009410639946308088804495780539318414504285880764378867281742832245034607527043759988861356538048619609584114366057487091691712002349769360753783746495321768741086483159927524088576282463728863643262357242769333715993625706003507781545110392636706064052416793378725029773249468560875591012335039800114418700377499651632379981205154871919078803990824177649478949672376770271322165797449861847726321699741395775971512766954234058491557445550207583437068641085727567947703681569917500296170356952339423918177737337375840734914479994392697744054335436524366756730946159911410568416082197347078368436685500123495064623235479306959769179101638133091681577592032457196064547552632369091307321055355699691599909497131388923006605549606077662140261712751824778733813091943476929500454912032352104250990271911502468201205257777419476705040330581805103556824009983084008899076646239245353006371616694034512163881219699293680816798330439530532466376832368276518440916504731471978287741957110518969128905798924050901134399815292969217236835265906853760441448303112901643271047726311661986318508009268225854904855889171944602710101839471864347535954602830980343113407861251862295828898394216393254369484818237656514756093248597370816312850480621168890266652243824878824007845789694780650580832393043266528318764337196297396580735816610361634407175910413800728566825058664847785995906527369713203305740154049588498449799184407224584471744320510378360291206391687429750778561744723544715095276984317428231747902819443477708555525673250747654364128727060956277508333826310108594636890452045205218034422195878539744939287961873344526128773038235174359184481166181582722122006523974154109182004152311168543377145184071321231216038307361825280584664285186420261881852367046308883047496162727236300493509892263259578603462130744068152966557482129710835194045481506957750141777092285788347573962601630064356380216966971180229621899115007624212778188132637630141969500062710802883043304765708961550115486845853556750606526210570388337757183444066475704522185288250850566676733089755124036803919397273037627898946680588148455953760284918960434303811562547184106815203327840244358093775430379540004909463967835173398127751179192091517948861747598038372483712449894779646485800383533758389925395947603705505232760707524726305225080823005702076262441642609897120292158467111187787348677955753417331031770306527419506426518806528702764711646550153952225345362941966801987681067565490184729480586615397881679041798052883438480165847915851669200857112132132885132634594084916916019371456622166569000445407667843424671882199419541727551744910899888833112964167845375194670244770709249884)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [87771913553174617470562874379673906510163515568261653791415184129177673243295965971407182433299308630,10714332692948506419721446715206601080354609187850186170577634664544523709226146290513486055481440,4600027884899477635996423865701749458640336652866423937213707298428776606931666627995181776002520468830424252954993336473,68696063734378734001483612522834723997239750301772073081917882357272539282358322665981879905999287266833762197667,238302829241356244544237473084123552979179652448364204849694040615833125431639446772419855337971189638586936506331614108461408513,719027515827606466318851066924621463844511203570686281002312561968169821658383188695364724547393113137423,18458467180022725943135819617387065513122670324289187753669354121428809619304092420923218277441808,239279863565641244105747685278932541822,719027515827606466318851066924621463844511203570686281002312561968166496803541681284335467722384299106708,5890273409659752172084027940246499031814235779653673386384553700109391990683117786674789264426278620324012511,395289557171672594790091627616192147936267982973058628749151523568702926547694594451389226958322154369926657858445823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12661076948402936042250213896019183764168587259706872570409011497739341469237740124343525353216401085319339566442068012415832068232096559571244265242977464816980306061653495232712025897337635404578838757705874050594148178108871440268034385649223462496795110739809868069188834135420322279921763833035574075826373194286313594071581932216293002327537190431345755742777723452326737952272609280174293451099596854446286904863231486005883677637040626787872539885258588660923892066817471883195477498732234414564625076313877816410310613879770332446564528102513771944262218625505626642923838223904739065124087217145814251054433029752141962141061920369469572271828077449353538780413664364491576841547464749860810237514484382783787688610163934069649475723818748299082530634781793530220083777759088196564437381647327800348171019735037956147930913581417809164735872053865614747060995556278456560329777263384347068552209388158580267156723242905041597512741232443607384910102931844470181302440151918305240477110190702064357751726898688852599303961175177347393727423930051813076079921700488708600246454549588296896675797647007643743229072973960327090725854700391359517350644361546148790203359591914581624151759412358800059139638003207721024774263327833895638194587527507840403254452990966530691022965272960570109553158446166039210373306280129847279117305102624069672785809318536464730797416779037582072734759754028064808425071318140427287696774628430442230601748622291940594499549166795924683416439000768722099948166813480966816132659674288594673577935044493003810864068118878797357465669673239419205286139861072550268414314829358113334608479468051925177777604214492995048006723751017983981604920930600302155560376027299131403864042669225324617552872226079069065512448698045339372198012136507153374593815429701364394538696395245396749553126621931967234862863393977830804243311526330372853100981547494515190749136348067975198244269026870252018904315211892142213458343936478559237031762738966801693980423796576221242635933563743284332121669738127868215634441662751422991209475237489458978749448728744697865978399513522732975489355150667311011558285832565016087841046116947932056374587499139577491083556495744973399939700960690280958337703089790384390782815777936795625152176082937402595940208031769609278585664402305003880338170031930284189951149993310890957415566984815778240168297262328378247893551007847117361414202746580564770097805396918437781300136331741799729692039872527729410387075310362370552655377990631256757709407377950110595466060287651167760640999693300078707014290839945992185137469457947033287930479275123061793807891689673972328560566426044269688843524489337575783210698947875109981295817455802456423027612528808027829189971759536923828546668846161707991098523004391185711741)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [87771913553174617470562874380446956035706934029624790161415107662129699267312517137432566123722810005,26527433132854000816295367584866515458179713286432481600341810049115149287061010600070687584774517282652777742036232757682972,5890273409659752172084027940261320419236612252665279100052056559848438496528177429504891021906890497974182769,395289557171672594790091627610720924409921665397862372573418955362414110249619878566874683551490333681729530019029890,48253119771932689793712356886620736874386327573833966387626447338278408163558829502504067251461246961604259587071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10702731365736453911977341669756881452858230560439400771395287333449717845982886329499688768785979335163200012308100839526227271359897849646717002732482830824491342467486637752440499558255969602093342325080458034462922037176939637399025534753282552149094627357898218209970014198679682929947391618478751891819704581456756132085263019081073007332508057055614106357229896088470125682441931364539707039855368129360091987138287046740808522384440713239710399340904115788536004355949313800540486988758916172455456152295055817749493410878228930961904176127984093883292688046917724280457310181831436158947568137216435803075673928616821960097027889042120540543368692198245044923314193628327454704204349809993712110125876211238809857084984452927061351531012870171247037663634406634713334256818068487869864913634148034625237184179837928881888044390487709393475355678805567168358025218965127013306476670213415901141063741683756359201253830480689072277415712067852223304333229181126147235561596151179919994600342867443515952314954165830832992874735832308832412897893182201630313657301222650037774336057754537799952024991507373567562958734111684317511327824473939092529622578758330469610194424192872091014717158404184407605593188041326442759132007059570870950187944553154748500411958234017020780387544896667622134067345637614656933536111728697221114888274025292459791684622899510616654980316613387150891343612468199392898945021274898901619217927094686269094395087219377373115959886194249636242451292624383093737381028980126836705285534350694532787634238492576633124897268428675676194489065805344303389087989494232820490020952241684179833135145921681648359951892825478492389543982281567632169957556719264648032667116953324003717472289002899206204239588728278959403998470574315704027978114200961388756387554049659605892376178654200097608079806834179584693692078802705464257314005654016377199548113756923056466576157434202773390688149305961733774230967863023683529578021924686098355385498729080351651327063932904890514855421410962915266960271346242654230743360023337774015656635544976396802058803662304548826402027549712951871610935428976754698661246761989975144128713957974955938363730080669341043470707168140765953981601475187760080536193505382046401028564302044427737128803445335109472172268997030316482751731736699248073945732163461240368203289444365194514304958304967612298535782637714813795072524223398450997550701170051609537739865701022032661867167727709960875818791768133047295451959894946211417201826193663476981522889685469575313828513816024438207136173375745525272731835925623391557216743166749065007553026453731971179537333461256491010161842020097336790171264487424359823567074545130641379290977137511672913377028314985449033823469783352204982353260659077361012843524247976542974)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [233962301564917944105729211209777718639,61069779398852107673271010601848814995549387768822671483568454038887605617,24345929849723075735990056450573589868277135062612602717865751263340424422897128580468,1731605422102661689225876308932002651292668682491628774265017003283688794399640391167749039484,303082807254484882779267789745174095229,8632002709272927259836944890077361244167900002815660107135,16855295412766324345615494652421947539506219112902281146775554245663376244606788266295456827712898,334985658634503496242735624572009981315,1307903432148316762902779117967374404518323349540099263632637308689300930013554044952018789764,251163474004480290152448015211574699405243179340495238751438705060953723598552258493982089,282481152800946121508953380008020813194,281815159004974888111431009471082800524,1287211732179710479923571814734013226645302157484762509,2285829400436556607800447712761269504053763225801569463313797231172147422859647884005790197134,211377614943473532458822594781528836914337569289839788565641754051348479710201822004913554,24345929865102596564043928658620655413105988173523693376799721133902977062916876150166,522136709453297291401365879282424341088359349091199462302488254742182767940100087912611444000628707262700448284517786,1731605422102661689225324155734412241801404638941071406413382938758453283880040053932867986843,289791906777763158809924283651164087708,15239528606992924881814431392545422898799890998023025893317012342483420216424123344285,568963797248530267438181193925154482929606846456467192000525672639183795225602640822897849244082967258527,4287251065323148511068148010775353369308331282152796794291666043221562398784241537568488237954045486258943334395773298083,402582038136814802204468646,4337681937362465103609609184499425923581618551259785502188197778837169400754558596709117082316497635933204976465554285995,281811183622982011441178789212788630956,8378019454101313178989019957527441483303163082452992194562716087079489990097489176770827325121965,4035078225666223844109562120735196351561478358657519671514617811401234800549175003007017650020161380514088380941830563246,1257883703143131689168459113907,7339764534965477367422067170984359676748774631737528329739829249767125776791911644964390017874240490401015220,4660951427059959950853580340634865524159339286171379236868315445849781554862680319121827369298912795070408179,2218307714218337470162760471104725387615360617638094656621350692397995740930205800771940962289564299655910537506277004739735579633151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 72375589487990020533675941525543775035194015749724342177121556655238474753705125748254686326446727541079560789964377054827413140984451891284987730598730380764246305953086469533660281546892930729440165131015005176279632630223824993751986103500991612627128436529993300409481384828295877063099491966633321492585911030477851982442170593637662802305562225655665277510142147424929336985527487201391493206630715164981510111905093271070205082654634874969019548654561234663452489808961555818178644055623989696090255936165361919863119235608509827503629250277842859597919835606515235194179049497904879677313471134525054031328320200075324174996363663688940111694795827398851624249955454576831500748195774643581066113715620848109486325877393515819217597369506865421176473713356726603693961146354379117284454382783295747147160846127221475151637582066793136241313617949777912949243564958684115844742015081718764458000262621409665307920814597097749216723106548436379652358069597992481948408292583232798438528646464573498427801091433671351482701219163833816331892997343540219926019424131817952874961213315079213527897267595830683825279352968937508517820106982788787026971665921760837350077566773476253299137652657494389402508437795480437790205421573490427878485949659130963397442906341260509871568060041788962502882636109696636563886951569461719318291166322720704750133693143904781531813940896636456960409883544131546317590703440450513357385848905438929528440354993246574501098132966821362178258319572918911751418672075878765555525142491890180748450280463924042308882423294662305905437414330395000231963466188277596806445561178834798169693258395798359834348194781730026308878478696984771287028424923662805694313389503094523993019833873052637821892305316112518794034240429627114527019323198837550287717103437794311483248739336679412869911351952413763251843710113093861490501164231109295332583810264502807477823285592381883316032590711294138158617104226600169186310376467803523309234463044431166308109658779059650869542031192937959925872557645042990154351748947797178946532776700913580390942309645708158227589891505529094262552771192738961683637526864172906934400960871678462669524911886891528622823088662358823734719300406894982847504379772580934605266129888030128503206058522662633053988104898462109220700613919801298128359505309918299354451698649283264771759928963370856950442230142513612615213280681573732953053663153037826523739180006784753089189371904809908155463197326192048200187854588457301669108805553100479923160675788171126596369864237455716830232472287994293322757551306908424271887153461724319250516922041055034229843942079431897313348728795004173080163316883705447374081149987291639875906254515514293045253564171370057064511260559654180279583950954638721280304467916819996221090639742001862759691529452037358511088819638623672577321394792184948347521691357912514720661032206749778)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [184143587934320460986080286045427301342752047996654324809876602395283498489512821312587444921098189978209523349743732564632380977,44174304341907602367149365764598742767525644716331292469144219487806170727,60127351070437190593921574266403739408063852431352492812830058958252843460987538731408738509050549193731658065512,492563259969021465345405536377946352320614413063755058337015092698671721242599497445924861520514411449239911589324394,29856974723799454148540271345182316,371894615992563372757800837551317931650906910163911229704554267052460697672018077244689392701175098255226560021898862,63885019202875323758544742722243577305940411773466408699540538186932237545234074541857086002704816275933278348912,4660951427059959950853580340634865524159352772727333814921039551114335553875244547122077184205849980286641777,4660951427059959950853580340634865524159352772727333814921039551114335552545692032783502884575259763985720946,70273807622376534883222394475159462967884372828697268116323535051176714997227135369947248941089269364,1022712923752391492225041464882855566381979873760925668573560977999423876766794088582771484277,1022708945166500213931904221824870391815259070111719289791821454287608731490817988315767219830,75759287197362328474574524147368995207665108362984984110688557628829790667566331463149876894080937767762170848887,568963797248530267438181193925154482929606846456467192000526787714558670246492069627332688332916571350648,568963797248530267438181193925154482929606846456467192000525672639180471912214359769081261596866057971321,4660951427059959950853580340634865524159352772727333814921039551114335552545610903145088277893563974980576890,568963797248530267438181193925154482929606846456467192000526787714558669921963612448591678507561357780603,568963797248530267438181193925154482929606846456467192000526787714558670246492069627332598241132546205308,78314464831437755110697694599684288706338918250085189148125340306333452090720857613636314601250974173739975026301,79967838809710533703131888939823981973611398764516646337103273150292127244401541957834758696113851340674457249407,9633263150955548879032885941462690305828502561353237186889873651097715253396353615262349755487112353129014912,9247948663688644918009845906243462396807430396478324653326072906014726520637184941301104273309284933310719618,2703812178204452702422282315395,568963797248530267438181193925154482929608492764567116079228460829386664129023661660298421851939137496708,824295518709963264215050646601961561058107536005600109310969713978157366979548488764134102506544904119941,69453588531314729911887352774066709341993023249080467773501669023337865628124113440256771986095711878,69453588531314729911887352774066709341993023249080467773501669023337865538990012022056284798551434887,568963797248530267438181193925154482929608492764567116079228460829386663723434894336666184348213251778184,3712296990905360270402571089361322308213071175911561781248140962461915488202647623076183154960744420338668768989492127369,4660951427059959950853580340634865524159352772727333814921039551114335547892744980712373723329471889505625738,8478221256264005116197186617928065105223757720835018038757527956950373529079475204376949128537739,568963797248530267438181193925154482929606846456467192000526787714558670246492069627332598256525977429644,568963797248530267438181193925154482929606846456467192000526787714558669840814169411946083834768773981837,824295518709963264215050646601961561058107536005600109310969490959816345931847042576123298493329236403854,69453588531314729911887352774066709341993023298129307105522306759608591630679066872170279067300505231,69453588531314729911887352774066709341993023249080467773501669023337541099664516109593839236074808976,9247959862959268612618960467208100348573611544201144946126574842042424947759130157504601451241286726485911185,1022708945166500213931904221824870391815259070111719289791821454287608731490817988315767219858,69453588531314729911887352774066709341993023249080467773501805140937337627042838474645322364792972947,568963797248530267438181193925154482929606846456467192000525672639179142278550569693736603456208487163540,37731245291593441149872932912450969632661630264674794721274752923929481685815746065652935908614787573821881820821,44045416305795588688521115592223855045342325651791501714375561776707577583933201925630914916243842732495268216240150822364822,38182514090475191917392530150480818373913307432315938708425165293650837275321269034107748006112067929812244735640,157799504936670152450386814359137409934165577282645230302696166022518456469522139831719848723294151419478125231076445511952598608403023111834,568963797248530267438181193925154482929606846456467192000525672639180471912194546682642915726820362004123,568963797248530267438181193925154482929608492764567116079228460829386663723434890709150711626189269739164,568963797248530267438181193925154482929606846456467192000526787714558669921943805407963022331378946647709,568963797248530267438181193925154482929608492764567116079228906991297269955054479552258824413141868324510,568963797248530267438181193925154482929606846456467192000526787714558670246402937944504140953123834406559,568963797248530267438181193925154482929608492764567116079228460829386664047903926766006023198349325346464,9191500956760398419556129279422054631688934475211318487658170173879034212145042348819180554001525490406092737705701001835673094688015836599027869345,69453588531314729911887352774066709341993023249080467773501669023337865618218174536230546001501464226,568963797248530267438181193925154482929606846456467192000526787714558669840814166993356430727373966648995,69453588531314729911887352774066709341993023298129307105522306759608591709907229386524693051438376612,69453588531314729911887352774066709341993023249080467773501805140937337607235797846079237966406985381,4660951427059959950853580340634865524159352772727735623012847464178671082334321927351323396322199445207885478,91052789640349135357121602390388917397930901318650802684261459019771243866152180444170191206881535655,45397291991279708588598735052651114703479847432118070032294222052302331258791269194908373132467663361233710589632,976597340324890633762064114048503066864858252736396291308434910919687715657487918587921713170100393191106,4660951427059959950853580340634865525594956452779771808667160772105662750975499249896222379991580192565995395,134473851578719253198229512413651670271303238035399,1633829188361834536705730428112874910286558292526649063734419780586001937975687917941362370504,107067740045937040942628783519070908589411129642474086894512077,74648409204476545924327835687006757157782130586951709411068195823862159193323300397665969446391490511,80569065710900635009471595972602052252619573497037176224004339640831249801494510367116071680595705903220548282320,336186547877080875971672953384500686092960439069072524204545711260980619569537681421972822330147281329237074951382994,50358269068633756110712225116388191793191973612852361254979274989376907219,38182514090475191917535138584867781042075805350334010695148448240763653383066207858131159343702498079508204201944,74648409204476545924327835687006757157782130586951709411068179471696596451391070081979808156204771289,90989360950767338280537178980429892985019667064796,5009569941120132103553742337486611858015624365781826977732858765062044567933592939099883404758667540285204467,1514049611746366329805108564569527562681561308385616864364721771703001390620951917725521181451770565788553243313892861210317893511167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 149462213457697657695023887694863784022740885697400579163964148890051380196740343162734652578638530326418574113734799062325469003563664883145085125722500854060394270813605763642175614313730710103010514059341571372452588101515449226339287626293783113111875234525021444675617125229066219547839685463865518276617816462973973324682950305060968047698485590526187551500613581071048629917031065455940576907490898298762271855019057814438708642474643533320548778019620527492679615654946665642005938016361010454684466854970310958871853507317912034310701783921920822147608215483603835986533114113052601024618451631808661284729294226990721538074948299588049911037532704512233263105570207799494901530976033066465601820463240706839502850991413320306727312735105202657283006603972824506989792734190193998848904487427330708746883798971958710899456316801482683810498122571216725878652422794151551978480578217652069413423077282201625276682448238589450313451227316022778416478097010628221119868348873461707858834539225685748906809547583488258655329301621066928006975422203788251730873913415278763082274806393276777956383352026122629582668597491022843686792767305854720181168110043314865584707332328619058075298824821540907752142634813165784305874364655641298326883237992124312570402145205413960220571465358909428952766642494837675250620827225465344191115415132790579763138026073263157753469190900039790868786999941675585200851601764582400311473847130375635234505690098740033609157877849210494358107587108938192635555040851128217999995454409449531627040052587666713849920334810974277164385390182773687604295386032007277556136892764124424888051773428975259491050140096748240646744873365631808051448214550647691270312395044846653739549948295941682067580670760833304624709039758206110309027956151966688788100307985484960669099112715381376993537919524957941246812152290600428784338318612117619446358673192626030524495836430705741747012428228671464669130107696124393540289756584204323948689079842850219267457963168463545545369343934866153879409896554534867217368085000132916240240779846339166595573758378676099431221280224207288005639246465491697420152405711751636219188190596915657440475090726968862618508230087410748861532179457470890180207237631275073517863800251358716784274256820077032617701010878064614173750111848081114396388411245871972954742831915894852746660747013052043730774053359667818054138095904201519245474846696795645459200483804270840743902521383497501980772297067827058991837274428981024647794671973106957867975700842145004389922214575304519237442077894911206999993230791986701823189197754881709940465345923892348278944943490966265497517195923320631022547597175397123052796257670122872390297136638639490626832556589784545666953916161463869159370364130175656029367824938742268783415603731626082376364337968270398787645112295266601375826782415763152310957170919305024315100435828021154309281824343624896378652070387393623898570032581514169613010136723446343996803373664514654699809888896435107864571814690736371649011990699358220309187240224010303422257021465780099403425758395139228924451625479544437333134531366477)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9112354639218328359903300254761567035862076487665003590218283626916088424335554323745113471297694,40291724530759156410606,233962301564954213651421260540050712836,9112354639218328359903300254761567035862076487665734474879541201440614304301065267155698511358254,568963797248530267438181193925154482929606846456467192000526787714558669840814166993356340635589941504303,1128905998466817798666875237267512884351619147180528991444578189940968642772758412297012207759606694390203,5084257611593256780052154271154338509900013893971763829051437260764576841132840335928510967565849960410637492999816325631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 487725682749829208736356399458713935882401289373228560661582298481392730086747932384510775031472878516444820417808430839358657451700284187551897848394383229534000148667240821780145020695202781547787319419850345786156028588443574158270067057257822052490435761929669216508843575691247294939627178434977523659440943284381887229604629663624876598153994509998737707865092427242710979788761275690364865740302577905961097842029340246273618493938715693712562470696049386689460592650801556297707655322873329468410078627638452793168095454453679063180929862162357671054697862410366749008404890770485997367123257083582946107508691883355112509021585553278776259906361947492530178682575846046156890682531872988458765118600912701814121555104442800577551266954519050489610960958083307419330684922967039450071702008114785603699891313259341856833672401684243737338673414969235327930980464126936131754345424600582937248266787282746589948825320709384356730821567446207590534492147860456177762312867008054442322172879124392268833073589919618161452680229600353243720461314953235043491806066644380501414220563233473039165932062680358024666062767874476534227777197841304721167929389173274749095567169431213730081906543022191707561925499973885644915348300648745917317738011867042686450563359111761939991429711592260100392334878117370317887731396075550114973908237684535778347188594755914835977660827159317618661530680929379661201736611954392048799166176992331587975146186307099071999021059227928941511789719114576633023785965807965955795620062365022733534192795388499506437219739191193275001743850585360257633597353643174045460753210673378349675755756357922721890402648177995006309329578092216316360480477386140106825861567372055293027330208759825677744545433311473810927343459533901013942298049772989270014727616327884841239627128613013712622213316499768136802795487211080360904168642174827735956498387705503362805190010526845785422263518718962501895112655172060393337563546121636920239420654932965240931002921571023308671447904085182301268041046647581971175106968227310315207282383503572436502786683650536461053618697139127706730459062626893341470440604395178126827892282507748299607408633516547858156493817516263907595137038772903496921484776073260304824039576247590293814890070915987691251336136209997126418807773655852654209476798728424551986564590796595278515894751846960638993693217163575462136124685808373790176312408084177707963652727769848438902717058430513528479760711663892874655768115187987397723389950321996571761455745499045690621249908248847194894053015495583112678366499898703745090489759054040373522749420860939125310131985047107151777360258748992359661626373070171501998027329050968157024686530991971428444935333474024335695697130351827570006341575678654217091596893647012328)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29856964820275597730321556617734728,69453588531314729911887352774066709341993023249080467773501669023337297611708022599032752484418431562,620619329150431652353491550333920193666316330282871795982285605863972846451371089266699375149570529292267350082562635,8478221256264005116227039707835049803550826345607255517434840157672412839712765648850917305461418,4277353773891691666096857661385159855890679299147224985564728277136420024087585207853315873780544329034829462084833258155,38182514090475191917392530150480818385673883261171890656601381038878207297335617066782085655783274025086506609324,4660951427059959950870986896846575631838048114360263507643965093567794788816508364432622624609992307218950829,38182514090475191917535126151179757113148833446986102832985841389811862147241002895231268078204098478008646609582,312791155429172772188447753430464570307970522619820436785558694283096667848098441752074464279172219922940342019664559,38182514090475191917392530150480818385673883261171890656601381038878207297335617066782085655783274029485626862257,38182514090475191917404754356481740466496109628787661474975722243683565496764452735959293716755002297599458912946,568963797248530267440306017681466751933355480902065192551728578122856696252508856639326679888089225210547,55317535860916380143203900595923100534277670348343175674806708201000365775194506295811318410944080724136300751540,19536142111303805924974425677591462576559380176940551920286955688791208803414686113192962608974272439779387650181999091288440760160070326,24957425206977160393784561346317488095922007407192773612303650847703094986403240641533954968423114302899370873092534511446712,4660951427059959950870491273489922466656107933499429426198804601057262946313760251580096371282559720933665465,568963797248530267440245324103591616916502330480902419831233035837922537925722287210969905087162980870842,568963797248530267438181193925154483104853082614718238362690523829789177616468751883629238246852001901243,4277223255197434914990373929508280951883089620847430230901800027036409662918770266263537126325173977116549736936719362748,4660951427059959950870988960961924538151213407820754417731966470809638220458706826438781131421814079531100861,63734712477577798431959816463072242603363220537217319678116398957926679123203144977309974741156436841865697929918,4660951427059959950853580340634865525594956452779771808667160771302863151071508830429768505924552682067045056,568963797248530267439881058861292373699091848208114945037819714324962384583002115171676114617070897965761,4660951427059959950867505816346566688533254967935672368263758323528092541569546762042743227672816990506035906,568963797248530267438181193925154483104853082614718238362690969964489157303154778539855973026688216967875,38182514090475191917392530150480818385673883261171890656601381038512831888002891337231164447604329384155424074436,4660951427059959950870988960961924538703380096902225916542220154821486649531025746132400849643835344577211077,312791155429172772188447753430464570270915243928993979053767074462207056099495534051305831617630020939647738670328518,38182514090475191917392530150480818385673883261171890656601381038878207297335617066782085655783274025086238173895,568963797248530267438181193925154483104853082614718238362690523938679535031169060191171206833271623232200,32890096832460143581207554339627717745014285975074112366631337517790029817029232172561418268821831354581319178926190860806857,38182514090475191917392530150480818385673883261171890656601381045089812301566863551926883762363890855736797932234,312791155429172772188414480490297921313057361857932716712566806472891147860636398196785519946018895489674734412606155,4660951427059959950870988596711507246379179299504122723410087028292418053562578738044150400470396114122681036,20991059110099217201219129675649161426148459979005364961942745093802268045494782589144515745171120179638246838026622864566989,568963797248530267440306017681466199766666399028733779544963728972573308760259140330647921838293426219728,38182514090475191917392530150480818373913417914182318611833156011863334317430480177663299752788200836131283118803,6073753298938957893012891911953851373712233698164064882849135772369210949707025193137680961060197287596239572,312791155429172772188447753430464570270915243929020939000434225102001723114582539725085513020435895914048526533896917,2297891170954205177217217211094,8000285416589578748157597296284515638127042042528693448114821503613027655311553750458528495252834181940619992,312791155429172772187279606992738864215440451786001994638781921437260685687697308458921930190788237059804192833645276,670513571998710102039916191917481210613860794812705501,568963797248530267438302640386358416662265893592739023991974485377647408675022210907499364148446601784030,312791155429172772188447753430464570345028514525211179805867192959252429919551286400122287642312117821658330468297441,7780116269236138489579613979263500088727149161061661436808980164675994896793609636268355277029023705307654886,4660951427059959950853580340634865524159352772727333814921039552229410927420712833080624490776877020827724519,3742627410822350478773627562916279514810986231534371073449807977215704063341243116,2057617216389597303661543764827736039145624498158884319714257667305026975115692216796262443761,30660885816657503003782620490926470369196398053224682143297724235795814810427923376883,16855295412766141998070657302966962787806529581542101033393598717029905396857475487694930176125688,678712110468405990528816898365012682980200578685347889542470199261052274833127756462427936746095507516153,9247948663688644918009845906236051703096242159971216110285516879912117241618583945202578987932778493013764858,15700944332681375481074267654834738302412663549,63885019202875323758544726310576775782981220632370600212753062942368732004002500813657705590863466246856580901637,38182514090475191917392530150480818385673883274658446611179433769196102815080219936988434011627703896397358148359,116206072773551609795646019247202202330662125809843939461937090594135541082751736772821762137565276938,5729401733411906271892060811928988121016716731311081044381550800972556,523346077309954652229998532385592860591724769977512483768443664023263993411348584284368957342252566420464846185278233,63885019202875323758544743221630951304857898982655954275901094656991855033964677266454524348498088875214439033627,568963797248530267438302640386358416662288933870613789779518203495020507718123577613241690683146722454300,38182514090475191917392530150480818385673883261171890656601381038878519545891320028615346848656855608501450418974,18912387767510537823785691003083041282062560032,38182514090475191917531064014984761980379057774786933969819095928738780870865058295860667387595285414878719879973,4660951427059959950870489695056622525779987099527878976974317375225937748193108567160401199557792559655922474,69453588600576439905945110712105348424497127673864412677009094866893876978288392240476739440832785290,69453588531314729912087445124317598571648329537384910234676726945746718652346066281040231461239761842,69453588531314729912087445124317598571645718164971301042210554910169033943110248976963271422254361541,522114764616355401782363731706893047618373662807830257669005888972170186501247503052174268874598477948100983134464968,69453588531314729912087445124317598571645718164971301042210554910168465966292525275713843000621771760,171958756401416475294420063237042016159088773185067487061387550490225335580016778044985416585356622893302280504696321243462347775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5820040855333112736106989698327784261279349428300377246813648384546958230312384223971367645881899540493913781266718284107002798352375770833894365577334174192542887482241433541658730093909845485999359704168467858664632864915586233747862138066435570336138667191832690183410398591848896349811403682285221189052486221833081259399690435305204186933822597381230020238228227097416161731026484521743359668343914950148916648689707026505436018202864795902641558368631312654899645103198162836707283682922537619340347801211230518786875320287744866808156058204786437100619773671244724277762806249644152338546325326585738717960485390507006212507931759318067741176478694315073057292921753985134852815349272063339483696800962744972608435657054074586678767813482032810724489270672789204282512432714694658569106511669081981289882299627743983679469249470004708284030930177709168406263569073850492965223537424593343521044593901775266987771352602960758620936485799095205888647079146701240654744650863559211516298364387277086631740429123817525973117790371791566677115916378176165636596043630818965836768394196389552723819586535483723908527133018867136988350137501178512416838755669642783287027428055175606593470003758799779271005016781689669330168373879640646899688070352212408460198860329513583390149149566800230394432262390807864095031034860689159677273542463960808102732080236012476173140101571904618669366870580287780925640720671877627447082626102112982365544075615601194130832398114346163708979029477337906505888859930255752835923418257547616332048350425291681395827439893719756756671543045754568844560558303729922000114221553513392614506243100864702663906255458983936669532926234787625362579580080927634090052569954750063005796930018498593114493286180047629762796334356886523393078553201070030257236153298810177384099294127092478542452685142148708849457881957325812361058055251120157733238709845392679529343341172263125631577806340431547598733483911682097656354014912765416558096049596252519236682341872056882636488164669808580930083403288237420174506293498185531930457788637596448940721908333818958759219107314583874960176762084864669271382791616133291086898550884291191298995655047672618014599357640941168503063005996741855458398159352134547549858150029502802901652962128557769213315123258500090007335149105181720589358433810219730019748769952986219449923183065690293015310562992303955363397960390093506213523511025677452803898048942914559448606684072638685882999135890367387774203427090292128028052888689273498839024529424862296275568791785629211474584485091680300299680859597076509746060963531716761791269928040623536180023737219025987467312500822627822378022939613196191306305249113251062988470438185926127196885284472097279295216629992644363401488135892293339621636900709806495493777343380377186271001055568130397273864036841080801189348763433399345606512082178752115971601271369076173247584836290990647557446119013438126756860081451271993904330589088354949665566642609226694248819052528552069890171506076358478314843847248172906864764735117268211677541936936089793978922478620811615500014642938782941565)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4277223255197434914990373929508280454316915848010369885290280069330328306997426679308854092972849211389496602460256578607,568963797248530267440609559695876469934005792474461563398589171655449321072429692240694313386191349722242,8478221256264005116197186617928065108036144521522590463197407543858168706306077604942385170721946,8478221256264005116197186617928065108036144521522590463197407543858168706306077604942385170721951,29089811794872737742634255760897724151213191603068900723287877512305676233295710039118352576264901412632200579839871961640123,69453588531314729912154141367718292700212507292005446843384653202174128799428231597850792281919040701,8478221256264005116203519439708719951355413489277365786152144691550357429296375100639002298002772,4660951427059959950858056492699916655792369876048946771259233716281558289226899028005394211528444621053078871,217345493839683758859622103332831724891051872194790183194774152939569134249694849741892956,309094361483786399490745605317012681013973769306745193271222048565073128977379140602410303369749263535539101246795103,4660951427059959950853580340634865525594956452779771808667160771347437414225539192722422565403231692246855011,1034939118196289687035789382071297010062141033412792238016401772252708227796458450957843410276,949721224271989561716261472054543707548362745204779710506392302720331514407502132846392525823695187455338,3031200814548279787255243889571596527218429079770611173436816093358365541330595182,34401264526974030852446775298764146,568963797248530267440306017681466199766666399028733779544963728972589924678311997133253875988510237896051,976598161178053950532957018111984268306683674923531698740028584264095378630275037262476506234399399980404,8000292136371185354694252784960533228814345114949078220313996404424734907042940885453287164114330046781566325,456863697610150204928421333361245934522233541550538835168097286142451204238710,3644650234838350151290476473719,536890516939992132763257482713945641951234007636747727475256086482168947409050831636575460680094430151104800393112952,568963797248530267440609559695876469934005792474461563398589171655449320747841798224031950317461707009401,75909557226680630928312275748276404929367688822487732206860277584964442072159787557284119217190405883131328572795,28559851264042208053658880926199164,3742783913166199097141433165396297652177573347794525876127749997181956553878809981,2562385145275783349758194540484516775652888181030928340080901500708284673522312327776430144664303067399470687090678803840,16719242843022486193088925690695703592021724577318611679322957521504880696949427243846692884983121477180649335271534737905071344484199812,38182514090475191917535126151179757113148833446979519810322187215441051640423332716042453685895261531378251050374,6160760880086316508606733053261409192146836410212494013653566658882951,251163473915549248428205509528025430238253023162606117356753571130794231212813150491782538,136964037370091653161587257376641849155559159445931292886408719031200322689787184429454513698839031016917418505336359170610801796436277177740,568963797248530267438181193925154482929608492764567116079228460829386663561096379671613304126763836747149,8478221264718803699456192149640957370634074685590364654954882380852364749726488062467609641201038,8367251914929029404623715418006318198682628236085726874317423220486402094103631502878748396252176551684189583,8367251914929029404623715418006316389431233903020173381020782459737841886760121102244935279727426428041538960,69453588531314729912154141367718292700209695052336305277134038408708533559125031932720574945248259474,4892646137836059539611004153236,36835133924361464053129043805449621,69453588531315724740863351704291159896915507002171464283567507972925384436123502907424280453297843606,8478221256264005116236990590503881664095039477131439634515980548439949817147826805500799432633751,124841732458934031232634509613544968311670087446602976460766026374390380172633952012905880,5648984399470725219412915666793133103825239905444721786922278823296854331322661352401868251404040849193808333961666080153,949721224271920300006267495837759631502353937833685952194436954827426254904728457095528894991899849502106,8367251914929029404623715417917367258064039745565315574150274562641681004754843588330667824494650937361673628,1022706458246753909463903921630811722707484105360437905395103324840034577970413617829205421469,568963797248530267438302640386358968828969785408820835926172758768233850449980802504636158692401946406303,82523053139768464255075654273829526950811082799637436802942630275293175400740566906620477142462663852540030987680,1128901350559027643222063066824723684127825775293284794001843899978239937538396002311041408465216332737953,4660951427059959950870986896846571108488531147426208918427993171230049464366915526322206916977909889323085218,115932766634755895996858825175176429767901394641917553696964034019630082732496934686251017716600253859,7780116269235571097651344782963881620253592540388661587640247088632264108786868236101919773331914638737124772,949721224271920300006267495835045312631688278239781251066099359200742008713273285778017944173864288365989,69453588531314729912065213043184033862124794368452386044740028910812242843065315655478649231092329894,69453588531315724740863351704291159896915506953119632892810569825726695941344095253247012391941680551,8367251914929029404623715235881109552520527837386173109612525722760760932965551385521334983229899813695892904,69453588531314729911887352774618876045884839330892401971775092282869364622630564008065291244147944873,69453588531314729912154141367718292700212507292005446843384653202173966540151402384487400703908752810,8367251914929029404623715417932188645486416218579532660231386614846899562791883321250889181884272239945297323,31073919316944844212317998237134252,69453588531314729912206047888467380330524414246456587661211054744114101306510765609459306424057310637,5659320038672202238354633516911379965346418494373057980485441286110194035024113949627102487826667008016513104302072507823,8367251914929029404623715417746917682657903468522872192447965499639331079516257307821763130689966798499065265,991017909346101326233750582412714952928690,7798464258163491669744231835971378021280750466336080902927895348567264498661940727810345546344525654241947060,124841914806486104483293039807092456156151022081366125783411490683581166572201690550152629,37682752606189445923608942510182806606086388752983399605006968139420606074541924277648033083842939684164983822394364017094070,4660951427059959950858554301648029946163642031718117792381777693560039523759153675198963600284450684064083384,949721224271920300006267495844092011382519667270961530294407283231619424295999485335312531269242474048953,38182514090475191917555500490014690130800912932083527192871069976305870011370690614015257930414434073017019641275,115932766634755895996858822461630676017778859437012668297725572517265869151447446244157395491144969660,115932766634755895996858824270771642409295763909710352964677700317370161808526533175799545227206831549,7798464258163491669744231350044777064908087622989166325202522849024633631085695250589695452041392431401381310,38182514090475191917567734641630370882198487502091833613834493362701842387267526437589007889035625501250266705343,1021393056021610034744105878544740576245589601897550436697395030348365378992929410476990246762776545570241,568963797248530267440609819073776410329104464170352167975089873226452427918828264253283854854752080866754,1023632800763787838954663091102851003898301545427046408068829457479939064981629447534069096741549438512579,4660951427059959950870986896846575631838048102840727172026172596292380424803505656454938591776113147057909188,8367251914929029404623715417917367258064039745567123379450065926701665712108565136981676089499265001291099589,75759250501384473100697874334152472211464980510770706178853636396416339575268736713080898039401388585480330784199,32890096832460143581207554338626465673284887884465441088545210388263654492721697296395251842316032937273481722734104729988552,115932766634755895996858824270771642409295763909710352964677700317370161808526533175799545227206831561,115932766634755895996858824270550732583267665588866186335940216210100442867430258173073951270857977290,8367251914929029404623715417746917682657903484978721332773843749595210245939931144699168698413754277611810252,9247955383469784305901889582717779169568172045264082525062991122137791747157309664559874919341511178927058381,7798464258163491669744231836008431489836691648874234892452596338278066582155000097532070553091954894084091343,4660951427059959950859051139172740752426318930530708029184967690828213262142285025992238629481392209393724881,568963797248530267440306017681466751933355482308135981278345069222073527051026133846254299448032956100050,1021393056021610034744105878544740576245589599085310767555828779733571913397689107277325116545439874788820,4660951427059959950870987503960255369406576907305594931647507799231914615164842161947778270091398591566425557,8367251914929029404623715417746917682657903465231863077805553415329392714401556297856291399422807071801847255,523346077309954652229998434602892521234931712031546465214381949352403550123304300643660247626707561251775201354558936,7780116269236138489579613979085643439658712364731058199045994776266232211240848936878266839889833024236400089,502413761518120085148475316777321212180992410457746197028338929149216846606109153918637739219435118481709311199391194,502413761518120085148475329014954151165726026843124611284527413427772607365771845366706395700184485804921737716018651,68544527687103256957353853980715664754109916216796587444689879911200612527225835533969346467378452567970367516124,1390305496554697531077920523145997596538779418416792550481748008705152329763438607540095142555426242271822684884087676964665649791711060567371230,69453588531314729911887352774066709341993023249080467773501805143596361625116775610163319789423013343,4277353773891691666093576451545935411014553500770119816338970272139883513213878737141087002724672762282183148475303865824,69453588531314729912146750576214342616540369487400614656712628645911954355816926306558603344977440225,949721224271989561716261472054544038886130321951875954342576294419508687819842734378201135758489740750306,69453588531314729911887352774066709351866854160118530161298336306789608185881194629484525703489760739,69453588531314729911946641943805022078013468086869878112511593389654761242160986527579136155696868841,1408686131035609393668336181557813517346263090721903254972465472364329760181044300071852058920984968828457051067554132699402882625002,3742627410822350508394919232609511088118964474613227025099129972705666620265344493,169708030595529375910421018437170644387504736097026150956453281311226545402535269123780677200799568472996930335008549659018267374169582841327,38182514126312474924272563346526348541882976121731229525423592944070837662951545177809718692118727096805504429567]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1258373252229550210975331156634703136244713741959150558733993553522201737322340475609510044850938658879184958449571149429382933133467598055996206780213332214923179471000000356356179088627931862947387008544961776827334916160410845820235136259250346535125172622565866458298437407202842913686616888587981535494307717279064359232536490072816461770726202047732852026003711855747747551627830915325114269535540850791965878113535538674955005024688354625189353383846856927689998784325318720207889553147096949438575453756203445827830537952056875165352967789865099968349488628352610213130144004785147556793743530447718879660976035772920331749497482870029901676724043810752283469220084709469157952321165393234910215400245750815120512986541410925057221059364627797771511886221391116076603730797228361478456989598716787803423165305141017710686264729379152044090278943792363689051191367413782547148333038849757206160643753315921319831177265623384266413317348187065548076983185699396311677739798701070453737603521691798362765459028095148191241550743340048733644079855298201515801591889722678483272320067125046889706436835566689966376462253863729996190938055666011595479427085508848315597037053341869016465543447777086001324141410512201880328198619796058702169906376155298558247204802625439437938899379638218572700252972765297919936626746693441463189002511364524622603193082360117104489431707753980699100626262606414770188377537857122338535333016043815856057052202720762153340688880862122614548290400151226531065286377879388879737819485119879465801819296215587873174275769140054572898560035591221779067273512535555441376524934732819684943970758959594774192702759853336953126685877823658189882183414158974115703828361458254124635793505077797065958069232894735114654620295087105428631620204172985013224997655853683245618664789765608537116697171176646126540852544337466908630579850640140647613692332307789545836160811685917700331176569075775401487288396215316097151709690331033463295990171280305287463289250280265126102000271206283639468730895435122353455583645352275647987683466457476722048305334214540094972666329545492824408682920356991663083134027888454088576957866647473394361500413058382747430478801448220743127528382089276103743483758038773185973526111787763359767348824476689889383578333679530461607450916418626294682654968585266572872037332716607703757841832844733560360391415195632702859864385433604218676550309300266042514899266250592201943871546706168367602032335297159589571634290838469876849434117656481024124574110728244760134321018652664953073779839932707281112638119709161707643934022121582793820918441944928741608695966617772730835891496217599487742009605373456407283719387523487628736508536185138328727255804880981214897754514457910359109263220930765765303674011218100599783940655759126074948890256005195522474801743164890572007977563425043450942357726153731515595559937045880831930034145753788183658130205248367711472315746804837774169891760466504016384913793573716245138622322276007275752316956802434930096933880627025241070580733857612861630758846545870599431103121453044995512079028569064979977810841872425486655436948732716473381184934293018325213556337416004168317225664689508313932671325473948009212509401640729229308984659420560850782950793717717206293540599667596824780891165695803786700558793348096649724320)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [227291958567879489604747148452941571364735609265008157395607298308505790136119335840919062,4660951431708034627252241587027798556069498684771111499850043414758243819510021068716009909444853074894106143,148890736269138178853043160490936643233,8478221256264005116205328691103053016909250076893363542311304036703053595897062963637376191147727,44866987882458292791203556962348752,4660951427059959950853580340634865524159352772727333814921039552229410927420712912308787005041214614371675857,456863697610150206535359377620236210064195633891701437690300279907651853496018,4600154710106922280726388388862072292067107797474554580121778109055831099862717498348942781262378829541670447212597980888,75909557226677349885338887853714110580516286666215726190163651435053707918665703808618506212258106526174506233565,68547665199929712414396345968535983184953200257806742986659160387837502594338329213921327813322169034639918870239,456863697610150206535408429455280676575840813194072041912101298584211443429092,69453588531314729911954052637516210314517764390241292572363587887169034038638702198784939757634957100,2040923198611143334117300499352502879885464425942213339760198145624942088234187450897853390071536355403229096756354709719382686281636,6770976878199939632542582010538381495786351458018523530778491646423081964248530901645025341090815145322590179,38182514090475191917429198788197717244252529641757934235396672242651295686580110443965435527894691349827613208575]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 98163322916926926527320947640314690727917948171781899786882778283899006262012229156955249299995617530080996328494559879828655219644880225244952881226558420170631165342619522120261838237009869090437055633385628942891886322125704102259981638194441321211982654044370628532298842005960603903300281406655444600579690561448936218083403258084880691623661279678206924117271753391114002348303258754502366902760916671587130391555537685175635396711510629665804166374275751884157115826886555813919362989923209563732537350889534574955843534713037070708920922798129338170826754020023593753343548371411236491047252652282143371912494224137264123241668916867417987228716787219906406261472003927817578098877238548376176564703393372870057922043583098361714541629655966681390250291508921041963401344614996083171198869370630536147074319381161765662309498960787812999560368810394558232811015815055646173200262973948596398604060680320880288729614200798299750092036075422321061173134702226733789642556525369317141617253962566090904895332301111229297157814414470331314743199264066174040462378332849715925277879104058732164782243560325771746699584400905329816161187609953720022332472222846661226898046321831184732758776243299333174206705681737057026653932899642486118606003678475806296458013077126026265150333160210767234326931480766787324767785056097653032249970544357080378460473095597416251502591386596151314357262802102981363930629715534237656434715024390023551898150923372569520794525558937121840563355729243819437188570503649632166582007652702221826335742803991966187539443995704067581493051405643798383939668644730037462677021252028326901322596567820247884648249325744232295390739566887147656761287388757884866783414497876149644316928312914951453443360221232050540171547300193902154460107017644933426955499714717004607725161474865793537234794587687680482397926194200692655017342501993718137557871703792799623657720732408455500571452414098952542153981572789792443412726622401537038697577920431882377028802039261391127322121055881440040350186600306216665574743310860621578544181666236565097222809613661750014298822985596388272684557163195027929731553748794183521493305404103721459904719982988365850400725457355091882834278787305768581121977522520039504935528096367697389232057980058873412512188690171909746160201544217633802213209764233261034882601650441317999180610516424378243275154998254878086959065398175601064591930748518106947112498946055425775299646337168790911732768304860956896430013105287640746750183818478847361050118564586831054952709927046776355925009478927819620285809837039244839208056243555920690253363521400408827527612632581240280763784268484165258041131606870013282744865523513768530726221665774699422942046114388537921069768300617966370925867812793811908110028817127598146031260505760165801487034188644344326787675338446063558061924521531189697572160111572235980808662401565358016506266102944844)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [299846662153929443692818446,11062432868255598317423540472862642655735328856,1131140548388322441061420557703288057061786735558351635321954348290076733686513092126273490222188920418404,2356941198758922563428964627120776151781361306217847805373072145625849671291580489889746234980643597559308358913395046852957661409382,522114764616355401782363731694957289944538783396222411701810720405691586091564726142916419805705977767395830779719786,7780116269236138489579613979085645249351858903911208500698151912723152576987240767447618506803706353617580139,30412125566767801852782078077681405542574292807910045083764167809858055237445048256186446399319164130601837406250898494173295,10348711020580945146616920035638465188976668786,14185323849530489805591477800819670176685062856810037696735080055854957744204283715091949991080053,12316335193099693483495833807921312076407696399747966523031418649010515484146223233821858165010550,8478221256264005116205328691103053016908906785918126534712352035060758054646272784116799624032375,8478221256264005116205328691103053016908906785918126534712352035060758054646272928251780788236408,11114842485394181562148634098200939011943675105922349339936207744610516888394612924433941991108729,11782338434119465962897078381378924047757020269158803330544658247054960552701063096316117643276410,15253317367490944846788988653904446233986415117988364081708600859766067607094603990103431034548347,8478221256264005116205328691103053016909102957321440416980901635388447166215435564681646565339261,69453588531314729911954053542583807970167235566119812637865301865921798864704712478102057168148738177,8478221256264005116205328691103053016908906785918126534712352037007938725418287622373635686248578,8478221264221480463046401642507620919771532882026625629023281290790876357416857674441510938062979,204454532605684985640476737824556663241910584999965924356542101684714621263791483119232534132597615987686252932062243640683114628,69453588531314729911887352774066709350221349602797324119143367136859923640856369220270605678437052550,568963797248530267438727599206532794896529525884881197663480678257026158352892945335679976088999987097737,568963797248530267438181193925154482929606846456467192000526787714558669678495469042257278990816773255308,568963797815922195709502206144958747533987638181499608163280309892671258203191406586228559883403725484181,522114764616317324754614714599763033303522970510628244651955626980389152751843724926849207925225055412958798205268125,454392566466264313608510073684931527508199656769986997828487183557836495993986897349591594390737653404346809416003752,1128947556130386873730746333104931782728544779475781992848273365697974681721885190612902963204438337106089,312791155741099783507561537328834422457124824638006602330743702551368420947254827413549423132379840434932971393364147,3742627410822350491939672792141918292784906129687150160004791483686734879878557878,69453588531314729912183784142563045646238129224498529381544475524782937543519133074226600706436083904,6106156713723072953532010820412330196103888070507152060629,951960969014098104216825175257812514812055095779579672529955220212973383992100216495803290760460351156449,69453588531314729911887352774066709341993023273609378451668085028534063273576219583944681947733799173,568963797782547398273237926816557101767553224377681310602964011479322080954850366152334229853419279069451,75909557226681997960015265129818400523338129465921696200124989664337593499960966390943319577241657518218604032381,38182514128552219666450363080931725771319787180538434271569090785386920579011975399570328119369912057675796033976,4660951431708034627252241647765856877949009182640961488765639790281879647217723328542167509552047849857987020,312791155741099783507561415101702367086494206906441022493438382862073026536726209577287959639274989488836982993957368,4600066055592980355071133012122891903831495781167863298628725309146991421141906095356062359717050976120137017560760693247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2711882668233922978973500505587499401833695981383176539329427676283378393161514412007519658300198583276741693552739977355199077403837574509645603809136428913661349013710750292961808928737834080654918381044596370679142775650296341015138438690299911236629379320457672866217775544320817871228765067384387945671304890036106542549643210090657136593848017573053148983634462736223425815061825747311143411879626975906183528948545893514629775421064506461460747431052219867788093781045219846431979831949399210938298065617330081539795983588236269265024733871505444079223539111971384987681126068802546954238221332821867851513481384080299507103946690546538616566011533797222059694582178821588584230754213015268400149088021210550552855931008513838069409594444194423918092419240233679993202909744126531347382698547879449429657743704103493319878600382999761526288786525316695693892252218905311319220683185327496519644803991881558799070715292892227400733861137332116640500910267196019239842985438682320172873121561939341452297504384219598447655831239062195631593563509658362180280843779762890070720010918664091282038693575250493043937094348893533154434585680890425178901403614158390588414546367338330733574240890603244721792851439518401250490305289975794069118561079177968047704840784983690175290116709293957558369187573993745354911673850549044440075502765264446337237143045477129869407345861811303490024564078667182513749629478555352242898125558530584100025754550143782123522601147470963467000045121230319130108244764310619216396036601715768349604275355426493556690387341644439120367700947086466886110293171797800870504052255918608945888908111592109464343252002413731886490170853973889843651329007165201210649442298922830804198931092255331913700886550292483323192702441893071671840791626797008970990011337286665097765164193596779837374398904463842824043736660033123527214345925901681291879473511708879394448316860118741163956210128337891411973360047521361794927661834767201943427623339525948214246145290011010238756576057198809905843030692587590301411396849232768508720342526514324443881786554688023533736955959512199880526692325309771826775847758844257411469931077499765915086033129473892354585271595887625287499609734212602792803288607884973321132228385480475091543253482048514944529652090072081826398052966766894466950563878053849378721896445752320139716245528545543076885859190781576432122497785039386495051410730224908300702585769304844108620447196419552879275361340028678339791584964903688243838097271146566060823550393159355212638560905061885271597101928225975051261802612521094473161240243172063390310870998593891804595217908073012768564286755802764119695549417371442919312673353900345557394443663948646741745854256607819972948051584778085995033234959434654048440351104405190641600903206124495571457504913118993244040680551270721946840581793129063455595585900728972835419833956698947808237641384087761645260841379698942999376622008705337052158943234644563033981736739113402896)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341576695518436986008553625123280640806568190724235140203788135565491879582277678018]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 451 s17 12800 (Replay.Compact.unpack 451 12800 11389399199920579095215160138900314830824945369300410944822867317346043227374064098952238981851523054386873101442852736880533392902319892206671659281041190961852246800917871558590097014917690747401660300387374986807265376625871810487144935621732260684690582094631055580090524272651766450014828699622462704372295452812773455801191505166066428330945620841968727819735054444088530350305943510712025079312745330887259062492726363363282696405561444794703021103672600046748769869158911390906122004350651218907022850582779573456566510868868976387501860040410299218610224261940518180638997405387229584248176926382571793624761552691494960045477146813827218486588560063906583373100090758954032737852600728084101357423714743187048659497963853133410401499209780596668160409049526156954839663302642555733916724009240748257737554324165669243359175537057252736569534275791549711012636976180276962973609667152563139130604933370257357772836732986912354722501466882888936985636738367026912320122854623368551220711311465047384530090080572622815977016172805849383172033511764948791134493991332659554028232552601880704108178122263276818509315612050158945101285298765352034839683039985509429191951869984649079346442674881977355380292229669752752854864963605357838866143678096495566109859716464716829723914548893233584945186113757134691349514803991515704507106161161673349319274342448409778769887349677291713832642141353971006166360890364100439584039003968770526458380182491466540604116749924055815167514048374571390617587414565406691991799204568102417625453255008088995379694136541913589569989445405925091012475529579291688412061664736968674040453969288782587542942446908220599641313170458414625974336766315875332086854813044471963338925385311056219299043500299642756907855987132551371736108606643739155311953482684575775244294516611874714883888629655726239391131082126652493170716234504342904907685505714368687116435941110925451700018237154171947679912368295600871558869762245550941755940172299894494067740284322515997519003732866385329812253880914081746014870092897088530927539693630147165755558359448951608196607209773752079289974632353200258890621594730026867472695670390322713881285777024856667134719104092787854579728448169805285028698007795683438897471496920881872033547190536255853390942388132833111168234341413602001379224496128088656191753045232083496834651794619299067885943181501350388642059285686191455592188886438879175450014808299539253718225356636681)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566532242381046757798897841419813382725923697187379567477986081129093136392 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13250
  rw [show get s18 13250 = 32566532242381046757798897841419813382725923697187379567477986081129093136392 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566532242381046757798897841419813382725923697187379567477986081129093136392)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566532242381046757798897841419813382725923697187379567477986081129093136392 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566532242381046757798897841419813382725923697187379567477986081129093136392 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=232 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b116 : total t p u 116 = false := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b112 b113 b116 b125 b127
