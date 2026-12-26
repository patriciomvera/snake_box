import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 12644987756547))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133315338245))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 48933166587913))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260111) (leaf 79715733987337)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46730922074117) (leaf 683387635040142859982180859908)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 48933971894293) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238650343447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 688339998553290462583100424198) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (leaf 65426780774423) (.fork (leaf 4210967) (leaf 4260119))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143619768341) (leaf 18143619751945)) (.fork (leaf 31337759285257) (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 85214231765019)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 51129237069845)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 35736342749209))) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53330676293663))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203226734181090525200) (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775696))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 723006552590849304252500951044))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227365) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 34638307647527) (leaf 4210983))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4309293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 61027123585063)))) (.fork (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 65425170161703))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65425170161687) (leaf 100609542250519)) (.fork (leaf 65424633159703) (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)))) (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 35737953558553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221912093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723839311917) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300254) (leaf 4292927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4309317) (leaf 4342085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 44535523123271) (leaf 4211015))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292939) (leaf 51132727140365)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211023) (leaf 4391247)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 44535388905489) (leaf 831958574674898568059919335440))) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4391249))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4391251) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 68727329235029)) (.fork (leaf 4227413) (.fork (leaf 4342101) (leaf 65426781003847)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 68725718605901))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 52232909938767) (leaf 52232641437727)))) (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4325727) (.fork (leaf 4366867) (leaf 124801751228515))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 61029942616163))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 4276585)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 59930564993069)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 61029808201775))) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358511) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 68727597867109) (leaf 68727597867093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306045013) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (leaf 4358519) (.fork (leaf 66528440393833) (leaf 70926621139049))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621139001) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 70926621024345)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 128106594902153)))) (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 88520417992845) (leaf 88520417992841)))) (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 4571543)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4522397) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454609) (leaf 141302345244833)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875364007)))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571565) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 131404458745903)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213631667)))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 101717107728439) (.fork (leaf 105015642841255) (leaf 135801968418983))) (.fork (leaf 100617327796279) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 4407735)))) (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 106115288703145) (leaf 1089462195056333739222426124344))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (.fork (leaf 4522425) (leaf 4555193)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915996946589) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551768223) (leaf 1104300550529394713165380698174))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4456895)) (.fork (leaf 4555199) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 117111478853765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 1124119076506712518494186946630))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 128107668906183) (.fork (leaf 128107668971721) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4506059) (leaf 4587979))) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 141303419248849)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 134705007206597))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 123710025179351) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493385) (leaf 1168690358493065901385463300184)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 123710025195735)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 141304358772959) (.fork (leaf 123710025179297) (leaf 141302345474209)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 131407277777123) (leaf 135805324288227))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 140203907735787) (leaf 132507192090831))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419347177) (leaf 132507057856721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))) (.fork (.fork (leaf 138005018599603) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304359002337) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686305) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 16 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 137998441078801))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000991215671)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335307)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) :=
  ⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 32 1 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 13422977096) (leaf 13825630286))))) :=
  ⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) :=
  ⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩,⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) :=
  ⟨⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) :=
  ⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))))) :=
  ⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) :=
  ⟨⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166))))) :=
  ⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 113263120072776) (leaf 116561655005256))))) :=
  ⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661166649416) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 3088395) (leaf 3121163)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3793035)))) (.fork (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4071435))) (.fork (leaf 4071563) (.fork (leaf 4186123) (leaf 2302099))))) :=
  ⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 47 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 0 62 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2728083)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3530899))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20201013272))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22482714648)))) (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28790947864))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 34293874712))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 26 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3088419) (leaf 3121187))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3186723) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4071459))))) :=
  ⟨⟨⟨(endpointC h 16 0 1 1 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071587) (leaf 18322096168)) (.fork (leaf 19932708904) (.fork (leaf 20335362088) (leaf 21543321640)))) (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22885498920) (.fork (leaf 25301418024) (leaf 25569853480))))) :=
  ⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912030760) (leaf 28925296680)) (.fork (leaf 30133256232) (.fork (leaf 31072780328) (leaf 31609651240)))) (.fork (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800))) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) :=
  ⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22482894894) (leaf 23019765806)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29327999022))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133305390) (leaf 31609700398)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 34294054958)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31609749556))))) :=
  ⟨⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 28925411382))))) :=
  ⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34294120502)))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 21543518272))))) :=
  ⟨⟨⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22885695552) (.fork (leaf 23959437376) (leaf 25301614656)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))) (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))))) :=
  ⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088451) (leaf 3121219)) (.fork (leaf 3121347) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 1 61 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4186307))) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 32281002056))))) :=
  ⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 26 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133567566) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 19933069396)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 22348988500))) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 28523003988))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩⟩,⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133616724) (leaf 31073140820)) (.fork (leaf 32281100372) (.fork (leaf 34294366292) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 62 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 12644987756547)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 48933166587913))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4260111) (leaf 79715733987337)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 683387635040142859982180859908)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 48933971894293) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 688339998553290462583100424198) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (leaf 65426780774423) (.fork (leaf 4210967) (leaf 4260119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 18143619751945)) (.fork (leaf 31337759285257) (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 85214231765019)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 51129237069845)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 35736342749209))) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203226734181090525200) (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775696))))) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 723006552590849304252500951044)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 34638307647527) (leaf 4210983))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 61027123585063)))) (.fork (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 65425170161703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 100609542250519)) (.fork (leaf 65424633159703) (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)))) (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300254) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4309317) (leaf 4342085)))))) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 44535523123271) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4292939) (leaf 51132727140365)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4391247)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 44535388905489) (leaf 831958574674898568059919335440))) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4391249)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4391251) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 68727329235029)) (.fork (leaf 4227413) (.fork (leaf 4342101) (leaf 65426781003847)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))))) (.fork (.fork (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 68725718605901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 52232909938767) (leaf 52232641437727)))) (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4325727) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 4276585)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 59930564993069)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 61029808201775))) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358511) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (leaf 4358519) (.fork (leaf 66528440393833) (leaf 70926621139049)))))) (.fork (.fork (.fork (.fork (leaf 70926621139001) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 70926621024345)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 128106594902153)))) (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))))) (.fork (.fork (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 88520417992845) (leaf 88520417992841)))) (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 4571543)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4522397) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454609) (leaf 141302345244833)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875364007)))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571565) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 131404458745903)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213631667)))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 101717107728439) (.fork (leaf 105015642841255) (leaf 135801968418983))) (.fork (leaf 100617327796279) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 4407735)))) (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 106115288703145) (leaf 1089462195056333739222426124344))))) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (.fork (leaf 4522425) (leaf 4555193)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551768223) (leaf 1104300550529394713165380698174))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4456895)) (.fork (leaf 4555199) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 1124119076506712518494186946630)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 128107668906183) (.fork (leaf 128107668971721) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4506059) (leaf 4587979))) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 141303419248849)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 134705007206597))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 123710025179351) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 1168690358493065901385463300184)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 123710025195735)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 141304358772959) (.fork (leaf 123710025179297) (leaf 141302345474209)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 131407277777123) (leaf 135805324288227))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 140203907735787) (leaf 132507192090831)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419347177) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))) (.fork (.fork (leaf 138005018599603) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304359002337) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686305) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 137998441078801))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000991215671)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335307)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 13422977096) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 3088395) (leaf 3121163)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3793035)))) (.fork (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4071435))) (.fork (leaf 4071563) (.fork (leaf 4186123) (leaf 2302099)))))) (.fork (.fork (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2728083)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3530899))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20201013272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22482714648)))) (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28790947864))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 34293874712))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3088419) (leaf 3121187))))) (.fork (.fork (.fork (leaf 3186723) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4071459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 18322096168)) (.fork (leaf 19932708904) (.fork (leaf 20335362088) (leaf 21543321640)))) (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22885498920) (.fork (leaf 25301418024) (leaf 25569853480))))) (.fork (.fork (.fork (leaf 26912030760) (leaf 28925296680)) (.fork (leaf 30133256232) (.fork (leaf 31072780328) (leaf 31609651240)))) (.fork (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800))) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062)))))) (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22482894894) (leaf 23019765806)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29327999022))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 31609700398)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 34294054958)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31609749556))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 28925411382)))))) (.fork (.fork (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34294120502)))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22885695552) (.fork (leaf 23959437376) (leaf 25301614656)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))) (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923)))))) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3121219)) (.fork (leaf 3121347) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4186307))) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198)))))) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 19933069396)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 22348988500))) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 31073140820)) (.fork (leaf 32281100372) (.fork (leaf 34294366292) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,2416720113589386319141960028170,186104251986542214890497126556064026639,15659842670925289361162544214577170,26611551472501694385986224773140501,20690494333762205640413192758431770,297767842154853557047076814216054706204,1911588589766211018007340781603,20771574467875787060727238515757092,186104251986542214890497141950568992805,43974660955555465882030788471492647,2228539930171862519384753442863,2795589178279578608743152335584827031729545696354209435699,43567507215594198805125342282715189,42512821916204311943080085215842358,38944762048520955777485351886524473,32886730854116157514563312765433374896712696565823,4496476306026850073976747790400,2177945403340812686520137377560824216293441,227315350190570389196951915106518372419,200728924847805014869292762748299022404,43567269502090665129625028923592774,196739373710084838569004015051107209288,4753999269073820604872522731593,281811994949073091083036218040371122250,281811264752620426047860531181550571595,34400878286054996355003299541553229,140940972110,145237708879,110339657809,297766625527204496884829708158133866578,252573765135816230549585931148931764307,26449559607646075569163022626820182,149531234391,129667010648,149533528153,133428187227,3347527697054309484932488564828,129667797086,281811264772426257750606996552715341920,139864215649,285803329829589708031888176537700601957,319035409552038214789150206248841384038,15578396065443909484708332898619496,42918648374063510722972253082226794,101030090274871637800221066389944143979,3288099320137791868688260272236,3288099321908733349556975439981,30507200271690417960916900147597423,3268289863133344097525284802672,2341300881777161219535163002824500014649515,187405197771446109934424269,35537218121318102752085457021636814,25963385999498202670148237195743439,212692057929625910616795628322530791633,212692057483891333409445156183183167698,162180745131974368052331511499049046231,39674790119581311752153971198857485,93547479481514711389391188293249220623517651210531,212692057483959033993285395959386706215,51227060158055153039271688951133194420255515895832748970381626,419653483106255908064207228656622074365055479609432702354120413504,3169281252668872079474821173569,220668398984603230484223859161219600707,170160738040838446568459869802175402308,25962752021863400093072131648688458,25962752021863400093065534578921804,25962752094399687139706233443357005,19797345269583599251689457998795099,249914984595977343288003923809345999237,19229546761166655046053559698624903,225985960004859882678661500509356691848,265862476112590165051119559366939251085,200727545010068634460472869235045372302,51428270719529638151041183442543408423900579098122907793789369,3437801323963545001230495349055374207587605070587088775092516444967357,1644360053834124851057981014944967000494567,28162508976345772399903960210682557570772555357791142646228217505150046711,157528771586030896563997687145511162364,35537218124943994551041024373494271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 24010282483998357361981677014685864722139099147300208576323867694615806272776172562492433405433488747163583414768164655883348514301888992506088268441219499262975873442981583171920097665625652381814437889167071889107024972797439179564174171494722840429035198050864067084090754845328453250627030091862007153624226655911861849245385453296076149142646363745738461924711146190235941407244611933498019604599731591433171609851202226026227418597045154191344697182065962694616846431420323347007529079003949511988779885772094702686609410946663943251071189600316559635693609150360044974764152360720363630409387603781277016090986632303139013069457555776719828133466367034464118542900825587635002351422889815337752713882110981435973283628100559850931021919626960728157283032351928823223992991945103419202622713177565534609496602651586857435535129418155247793722361907396047213123479906854748513006906900574522475963730450399514181301418794630774888660821998353706883299102069728641094565443359104994860711710268140376422881923247786048761901559665256791207080324291831067420122428536109710240790390428847393317091071599173271600227321748728887601149549297838190377144061479236858135975523863010073402593128756566356317652802480140588734238100934807794881729499802536665990899390692257311741412993092980556499723342884750736504464915251928015526226025236025210066002213547972363996892844255295581819301477117683266359263430811378160898745883832400239865363029400517580187763856493030007514148190869144537949891875954786457032836274892253980713694805074360836531383383344950563385801467813420836956807401237363334505092414779930213202795343692663392650681841658549567830108869913700824398148447514794383160300576039859665312697032727660449256320286465764937371561547814366437624559683693236001568534837012019712809325665411149753850384689506672027510788308034927072814129949850024870498592548187220717716589299269196383447393653452475636771029241381384437702916562230143194365804822342862948285414637979496374375081142211735051657434579241865121237142286155733704457946237845795068506103188058128505447113891647973734370335043308269465216607367524869396820530104998352561484187267562859835942727464712446414814739067672903444037106535926398983732320832808736842452862538297002936940578045515050667985309965733875840505275652090109233970566306483452253518353968520167321469138296637777551710051098619300483578314807192120230757177073665982260434386473649434303970738011448742464232890371589031786272607530282143179863088676114131970163572780868887985324583688408655470109353904651331971995153744322461496992080784114044100821662711964482269908697311574610359069765787561178347694138786231481061156356412992940088169778176125344674913575228488111939874110721376171102450091685032569925513849125426794146883258036465957655407896058608495192898029302049750308804442101078179055985212421263698491501652596055745866834955484016041884017026209674116801308244772330605853512411372935021963041702269764909832797338272670056537228895082369893831327440854671331246433436814920563028132029067115112073472747314830474982152704808108796724521000321838307960575970195974805811364577904204085229391590)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [196739374185455023761037313553412002311,297767842154864438560189097180766671368,25962722379003041012121119165551115,281815159004983351034998308820271501836,2177964678688214697677821434983189379027469,30831758551861236223853474155991566,230707273534224567498934311307249218050730817204131398429169614462088868434449,34401264525765547754731697400451678,265862476172014914599720371987679810216,26936109646286007343011323707790001,2341300876828104719811334990829858818790066,43162096766047774152942870219264691,2177966007916359039027399922791764577489591,2341300877964058310528334680080217579885240,43242750948432238402841872903017146,14036962675154090117518991650591424,28162508976345772399805186084025185827948677522056845374627790960165557006,2525669721363228862542961742752,28162508976345772399772254798248195562833351709488695063662516899864286191,28162508976345772399772254798248195562833351709488695064166975034784912376,28162508976345772399772254798248195562833351709488695063662545488240350203,4679299420362849223764596916061157922121540092475184282216525669665675313495207888058866550055275478754137087]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 559647283779166715362601425832689899695651670358530981160916897949078067359182286789228756651243579181385261398485224829788918887756772125699221924701937511785613318764747020308781382616159933069487637758871628683188294355283191043219066451502371812078865525512203171168247468703463445184761236364606993761584079492526795447172690012680679699159623676452018714662229910723750041680187375989849908335745372172672038365877539143643631929748192944490944319993271997667729426206735810118532150958452669927180703784729847111060002954399737875241888224059649530341463338214874403712240631703579928882505656792946554917861599655020361483527995237830194861989279953436305193025719001476686016583155602769270467881777380998912422067185741130368912874811461546191134809068391285015164185238119176408881245566994487061666299896102143100148441464391674354892950826270693130037462101321499419207052239168424288400623706830230786280788428441877496571028008754271555933749872863439546521186477505952349831385711568051212118155330226529016657861011654152235815459032454007235853856973554034930542599868493742687312721990480051493237747549831185086163325342610776570385184176431494208690762038479340789564606677083167249411976933442657403949929205555226610606663500592907003317547739988440926271674470100456222530475867163649331630056872817846839392263925724243404012396428834273039745951745874885323027715560564258854329662958567966055305827874842191642087728071346746074786630827703354422961224192076561592783345914561868156252351457918904833232352851086102705062522625010184549503276079944027125293395879225467796516868492171375609094010330959034781070054072467487704627138572651535881034312167471674178046674909901011398712698187098589394523667889620965194494675531028139999656695135222936304447272063264045211773839994885074022860598798461639019900984897645102163521136128740328370866553019611906500047876547382039650708504115971210884487888535239873683935270229739116853243316790133499932582238153158860078469124446455350471640024578108292353794884750710360252654436667873899219505398595072520654130041426204322778873643340897572903683226277652738117294923735541583515182643133157159890555313522978858167209589315607367226430125459740320716373033593216566626132368668867902205191753922272258476762876145973173665181722281540287015717038938120148001925648492156140326849609484044999959887496404788896042988844710393147514583029942335545434154947700996428982029111037678028568877572347066293464718263128951912427645557532247255723153443970099087462797929778024172892476910198929486015223390701005707042964407532351732944262673619818651337066450798554910815503817223752651876409693050524791550540611569001001771156213425902686011408045560915935722183993997859687416263957970504961200364648223954652670776967926597432675379329572459016738408510058743279350754041810047567778850866857722)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [66265298808847388578870,285803329997958015855437189731939980344,30830530399284353119650688324736057,3149471794041146863022618121276,34400789148326948323602013210514493,4199373111202938668743448073278,203918009431055942359552540596971475618381238982295680046616424323703650580171971263632448,191982251757221062947823327146726855696908300042214661018096850617995489101040689964553282,38944762048520955705410162441327686,38332820851612734781551397571706841696893305465101076482047521244081193762783834813105857610349648569676342924360,2911758290802637286683556648012,2341300877963929563555027474510490168104013,22717804197572706780649241734026318,571203542524765950166454875047606851114193423262014585364459182649117009610298172705506852559235564606544,148459852881,36348465030176330186136438178845780,297767761025218770251015761027040023639,69726994937104720231489114044160318504100473880725407566233879941654246302248458171525716087330477145,2341300881777161219535163002771723456517210,36348603640774365979220955191317596,30507200415553623602824284795049053,4536095224758220198756466627678,281815158995077412869076037362729096287,41657524977320113908159717963498964063937754141795,2795589178279578608735842149644263346977369473755260228708,3961659608259324773984574608487,285803329997958016003047179914728379496,42594189297145527381072347183256682,34401314102605517420796239815283824,4679299420362849260445668989117295276629834334771625883510307649957102583077780352284443166663610867498357902,231612340997070606188693601596851355389316742432151243320063648751927792768146,35374632025900666463176820036080788,157530799935957794319305609294675448984,24528084718334621888015165677789491635846355786026107842657547711491767679641181394075,127618220568187833417452039377167062174,38944762012252738377101318684677279,329669314529129430118844100839923422369,2177964678688214697677821434996383518561442,277024525183294578756393691579833219354086301828561120700416190666725763090183897180705955,329669314529127012267078770800868201636,44542568424457712653901311507502246,233350577779488087194997927,1285034502275586757944407777213740097475754,19310735824332138836455026089268396,38944613459447729001544549563110575,329669314667782341886975683652945974449,329669314529127007691781828566540883122,212692057454248473050364196373801211060,3451269787805103840993756657491359459421105951160358864206541374624955,127620898083944847390648480722466903231,51428270719527079497341581212689990483756110330644094094415057,45676208416060176035548359264218801572232045073624,41945152189828673927506035142104281,23071653673477428657185445275283096862716728458637465647161574676902203919153733178596,160190229542621812932054165234733815015,38332820851612461141583142574706889822669213544579616511239715080588368446535422018502305043162404428028717044968,8163031092798012209123097386789317247320724719,121639047822101588094547220024341042418,220668399459952862018772237913366631668,38133366589275718217158620500137206,220668399459952862018772237907192354045,11419370015343358621570780423694010106967233792,10544766670265815057580245487241964792448763014180277589250,24649501524098729954947626020948301582608679449376409149398408994775821852087663629571,24016036850396227171037260188620037,30830976061325863755319075577107726,67602167612050730417753110650781903677671542101285,1137509385371621685994188157317080332076561649256305959,40242826342711010456606833787802921,111667484549423649446197269157554427180,4199313873395037688543783949615,200727545010060170946699873308924908848,5689198197835837794447486268517382009913249001548968039742,273045939292016285619150633594658652633282652622182338960892478851580487114083630176441664,170155869668251019964563625116552664386,1393946127743897531169916802525623562802502,38944762048520955687408959950427501,2612824641314027518568175070758196158687245960460162805007996800521809196212179109879999073282695889789725934627599226308,1225123536102180358422953056656133020456390,38944613459448024221507322953864650,187428449716935442372303115347059611087,2612824641314027518568175070758196158687245960460162805007996800521809194750186834362699779945634395619226789911177205227,78766008847915319948914359483032743907366772977221825443903894586612422517037406192930871541834472526617468212735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 496538345990801953946995747360635370235735253738433718892891293153059429963091346949300381772963389918419898955791064813622434571070605804253414646247615128451335939541277124586801260107139221669482798447446011454815022952554916843245331738415983517201727994807592220551107045339354873695602100604774310131987711855598379664008462516942209926398079348667797418329079389497904978336639944569145034078456893118253850339421603340009030764404729098128078405878238084771116185859450717125933874769880033136390537268761578419775730941505604537255420423883365219820232895915949644281574376415423689389990961707642685532101557076884873644544594745981837604105410060209267371130605230916175829492976554400133213891107316205952231227439312929260024114318791359774867177116928344098990981449360854176263579424982696990020611495779019052283589318779912609685358797641729655385873391281305543770864141571431602692880540536052173683311145720196249239992422690053757530872076716243621493278450652481527328897955144309791136300248594362239910131217946493802594069854836223933227073711296356071049343334563725017240593752211220366620974460697001738015163803938317502855849931040678097595394001591766491877259321018996411420751786222689132550286112518223514781150000502672161918630236017116608248686347235473082443687393254511716008672397313318548088151530401747885276528334644466362368900589582761595685044633254230392557023674845710618480147326572302441071541676361565342607533648399996603496983569204253726621233851805799493858481242787194928627942824271624954944478515676495305883552533712137904378107786222267813834517202761921582412487439143085224808900984636629335056783061084063141054307471235853363148183766300900287970692419332344656113857667326760342361908539648826142733400686495594199435259875051456975590826537417010205476065682152955460247313030980231701561271760214233411154237541527904055974822715033893806241333632989191879706623197810326999710208240487314947155179066977487757282812362072071831449526854671650650921220974357757513740422302346510769375389362695832659746835565365243519501961914224775345537754119267059430234750563641841124593940376599879980302358578435361239773898990930439231977200981414692019717906408070502033776331093035469639729690885573791884799333164251836160593487870014151679211910255572375408023963124633072260091211434470391034501879757770219515567821261981701129313161984613968313961491337340567858825777416144412243798371295766175553539717754949084788571791376210301346743128615531125932435835874487611967859750837995722653598587146397608521389124680656368202849870864786682588623081848544808798644091295923203297554110339913843348958499557166238696032612669967130638964240328280440405306285498866507294531300518225275369842545588999201277946996634145438964206176813150642349233559454226951055518560396411493210319550449131253381749409186863333717554911400998688492858051704126837124975742275407787494481199804185327806517192524083575824738091581695854959606715805322292504019396570630026668007743684453369312919842019288603055687255639407479552)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26611551472501694331934218119288437,3941850149484205748954369037942,291121621541477460303176515840265361026,3704068939758483449699226031850,24502874109260193320881697697502965,394394582597117796935420805375591564184302853205115320607477707812367523725916043595256462819553928854191712817116024987357984224848819984239495529234411931135560390419,231610794803681094160853157800014382094007985624322565865769696510707335894916,38944762012252738341072510657763206,952905618907029292435490987557516206675852,148460836749,24502874146735860711267074377717646,308309292158608258978551695,571203542524761870623399963115250525984335890014706332639559708634527934742976465709934465864541660190620,170156843223911995244743974581393168286,5811917573165334802979642405809210453676759273488624916391,1644360053834124834132871930343378427254696,220668398984582678007402633110841857963,220668398984575424452448907742681634732,3451292822257803718320902713871024681034615072385372723975091919787981,580163615218988395254730508442890751546805684948582235102234362848553383613221244018210356743374696421344,329669314667782341886543331485206190050,267575383691508632555441468359764543151239626284356187878995813366028066197776243331864547,26936099741556029352577140663916518,1393966065758156376879506628822094289049576,421300393734398762874914147136340022220025510116990327321124411384,789932182322522481757086156417322719587444244658278661678852478975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3376524325789305056002711321532093579363872436572241390457294418324871888383040852217285802509890192748142077927631384184798393855208558417767436961155243045092128161384395121563876274493587042386456900665067297763177458500230248919820995180051558048955440427917759880504676138741054129945255602204926740214162990984152830779066140293548439183254527850423115881715455650586970266679260136644555257224409186202966737256726290367701180657817924645884318394200015390768543331393634393202340100667761395168888160572174912390047625859174244275836123654407717058903101267714903016073364371646247922236116497049388041682844630817924820988752991641066942806196002822802923297040929481001052564952719899867648206206955274560029731685825369823842034900058249511661290293008460671993016967021761202223708914797196357582449630455884217186516268322458565135379216461230206146373933067103218197053850698318568099115374319875300756779823280968542210038633017127078556321494161033557862126429065284031973365921197112108481735794771356649593768629922050774667640954216775787337790910325838593695957895237126775211614435124023019727941540699042223545071486239882809425796468536482507300050548709237097982577878353071720377349607929234908773957069926830092891772765866511456832752152746502342093859718930989697240228117107209256209896146357058044198407797849286712668015197057162911629532867568799201206427937115959308487800596360013043750193434206390576890111329746209103735227616452667626470803976175807945441309049611027725048897995704436287253710094563373872214964745907394565858046172685059622737233545735173706826355806969778854138911295761055721414810862502444917643932520451103812412289061329746807897092057681490236886648992665297681469821504031005621412815397586619804823502107697835472401758472338152618012234187240086423138377723433915071735029471656726490198535056108719534843926322496772970252866535133689944698314579040588402627034761378066378146149067503649050030577823622622715995893282804896056835159096309800448128731139704597720848722889568676650827232918649037689650060204065470388732481846821834483485544964968645873205656248471167571599184404741979430956295573351397358821901608184279782655338267886201777370881155096909530485882509585363147321198106460314802789551260311415676854770865208412853874091983822883325984566174137947031356887635157813644845367452261399541866684907009203689157467534592801137721208406420120074852750022330111066301754092581016821379632837011955302904869459982967080556613377107419167928230269340447428659821164995499917111121432623817333428064322748360546738176740730938433158344330060133231202961190034126918184441983628069110791682786661493062185341524309516595097599018655969819592251753148285275461118852420680424260512930053457163988739367148102857163754043890600059801312621240881969380600326778407130845777683805994008963002346566963809488224)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24503042583951422942627205405415538,265862475865002157194043504385235359860,25962752089563983933327306921515149,571203542524761868135630321404321172417997890293943103076878979853706823298069992415706843581726597781657,289791419692923541869961864077247125702,271056646346377139050529144096792289031942819339937621901079061204280182676863976960596425,69726994937104720352957775663683513299501164808005563137185698931288977559559164562851792249149299152,281815158995077412869076046160164297169,69726994937104720352957775663683513299501164808005563137185731613018034649819361304524725846928366040,32453915510862602248077773164026330,4199373112531194322840518400477,42350324925871564904188193846434270,42674843479529991630971349867010527,42025806372213138177405037825858017,42837340469862738669863241236421091,42999599746691952033254819246709220,43486615319706200879726026239842789,267575383691508632555441428865043623392177634963411514069047375105755732646945763045579238,277521848419704365398549073827980040194186757979358468417856654643618922587196430556240359,273543262528426072261306015842805473473383108772979686678332942828473646611096163551975912,272548616055606498976995290841232751552244187792329665053400453134959661167901577087195625,274537909001245645545616819833820034912646012395519055923162309042532299155951710589327850,277521848419704365398549113322700959953248749300303142227805092903891256138026910842526187,275532555474065218829927584330113676592846924697113751358043236996318618149976777340393964,44461359499843887198057040104987117,44623698062872319335597100512647662,45434994447018386152554990564088303,138791066096,138791328241,138792376818,138790279667,138790803956,138791852533,138792114678,138792245751,138792638968,138793163257,41944676733798531495709248820713978,41944914447302065171209562179836411,139867363836,139863431677,139863955966,139865528831]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2545225431508479297683267069901718389228173426612889019187143318181892852047034742269081965266628443022942300932148018093429387674690088169403097628180437993210356577762289545404301955820996998270631537251956475189652154050442962023643977114630809178186257027525422926082165709083734373704280913595898478312600477019810740882357453456822961033338880788529238782891997176005086799548230204125876663459779041989180434785517714951231238964519683554032929519188230609293430071217295126368967543156256706067576209335420808700749720231226730980068490704396430570920448359510820281905023426307395768376556540062662952914488211019693304801376268300221035675408207476204868816936614224466109453371383854035702876156616927468835410138975113352323001452062687670880921220986353746114352617043893953377802573554735758012413982058354994659557758322930940306888073004784905230116221355463169736148407070911394748237233445226658815591957605519356920453123227997684056541504570516913070848591131840188181495348821850062301005181899267869476951412293317036199322186596892698604137190058382292439663944395667799789965943760381652603805442086941221734012587107796667755819862366033309022614366333770451400110790469859688424409071930393508633847713166484315383642823201582041222672563972637603119055294976527749721916094201284081916585054669247775349340059658042103198700736205548578300744275190312011783989041877522002277474264481084186383316889378750633975095229936632884597564993171365155223179343411231861836214380524469752721601775921973380823680953674105111119091879196424644447455844274858986267346974198974676516387590638456007988387160218010821869046135493919862091279386786097561963506275247430634674307040231438654729247435089830086607140691343564265187800124039009470030722242729858895804351957008429874365319874373159994774123636196702226265503373020868567455265114892838773810774855298987357378439073894276268610994253935210594085515571291735122362458943294910262177598500754177711119616370901735822139867660307186655494248095526514889773696302296524270082349175288957292284611817526301684360213566501190972247200606361038012699122846164393458576658176730228191866891208256683262861739530346409407237174795070036803546425263362623188001008390951787608258666696851790389986464966640588437821868960690833857092536538706596612080179165391276945179787825703226294593061194183666060010137116070151133027371534030361667988350045451588146684931676827279218386511910867787188727253264957701794511663464473158928920537586358491875147207862045847998356036548427429978571018138051402279290853309941560316051263934740462095251806243538260223145141814594749771219080189132243886546247705073190273960520870210769815348349201451805333781701316713759534039617910726543473826595694358951159020053485090271825678898799672831765921426460823362951813521287654788685803998904528931028108976429915750770641224061492764534748743640891441013950193639467385701361943697508392753562637)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [139865790976,42269195287456958222492404841290241,145237449218,145239022083,145240332804,145236662790,145236924935,145237973512,145238759945,269067353400737992481907575609484085912479003415803557221368767036435211137983363172178442,269067353400737992481907615104205005671540994736748231031317205296707544688813843458464267,44218049870799285927118155486927373,140937828878,140938353167,140939401744,140940450321,42593713841115384949275560861866514,142012094995,142013143573,42918232394773811676058716882442774,143085312535,143087147544,143086885401,143085050394,143085181467,143085574684,143086754333,143087016478,143087278623,43242988661935772078342186262141472,144158792225,144159578658,144160365091,147385391652,147384998437,147386047014,147386571303,147385915944,147384343082,147385522731,147387095597,148457953838,148461099567,148458740272,148459985457,148457888306,275035232237655432187772162587245935993684477225371729830654334759153125102133763678575155,44867086978116139380684467528079924,149531695669,149534317110,149531630136,149533727289,277024525183294578756393731074554139113148293149505794510364628926998096641014377466993210,150607010363,150605437500,150606223933,150605371967,150605634112,279013818128933725325015220572420502714488126431750511570178046574298401078234030682839618,279013818128933725325015260067141422473550117752695185380126484834570734629064510969125443,42269848960903835281478738002483780,42270086674409139736314939791776325,42838013952770161861408697499458118,43162037289307330768059620097661511,43163225779453746131677400647473736,151547569558994949788781544544769546825,15903033485536136137873661991459402,44542112777886345611356556604086859,45191149885203199064922868645239372,45515668438861625791706024665815629,43893095480028267547037878207060558,44785739406633699313910045381368399,45516064608692549449367529447627344,44218069680258061298283212308617809,44542588233916488025066368329194066,25963197756440607443559670334102099,26936753373896771997326899487873620,37159692081219339868212979138927189,32291636424574613711617968346077783,3169281252668908119266956417624,3169281252668872081673844431449,2733434475017242671953838479962,4437086614293784211702045219419,4437010451524426632295009491548,4437086614293820249297304689245,4417202202117578852661522799198,4952064843050818288247934425695,3763492480381300689683561192032,3466384448821147227396076673633,3624840776211147409582806473314,3624840776211147409582807521891,216680227991626147812073671582868937316,4753961791930654664802058639973,4753999269073784576075503770214,4516285764802221305012859181671,4516285765982939033117443496552,4516285765982939033116906625641,3307908780684068547398021356138,3307889435804919377075756276331,3307908778618033211142551575148,3307908780684086572792720857709,4674761433972263605541853207150,2753282622960706511864854682223,216680227991626147811965585191812045424,2852329916837526664636671728241,2733473164185317259833700915826,4357848779192263241168394656371,4357848780225334956892925729396,4357848780225334956889704503925,2931567749578026538715247286902,2931509719957967308410813946487,3248480404358026903089242708600,3248480404358026903088705837689,2753243933792595895187973282426,3347527697054273456135469603451,3327718239459457803827758504572,5051104882929962842485103204989,4516285765982939033117445462654,4575714142308998702820923480703,4516266421989107470946063882880,215350837716757361801984392577199217281,3565402728330794740662689602178,3288099321908733349558586055299,3288099321908679299764377229956,4753999269073820613670764812933,4753999269073820613670763240070,4575714142308998702820921645703,4575714142308998702819847903880,4753999269073820613668615756425,4199315081582879438439014734474,4199373110022220940639400630923,4199373111202938668743985863308,280485769175771770241790212776003836557,3882421773158037992859834129038,4714380351523042100809141459599,4833217761362263787724288039568,4437086614293820240499064183441,4437086614293820249297305213586,4437086614293820249295157205651,3169281252668908119269104425620,3307908780684086572791647115925,3307908780684086572792722692758,3149471793893482829642153794199,2674006099871630507778622298776,2931567749577900431328611146393,2931567749578026538715785075354,2931567749578026538715784157851,2931567748397308810611199842972,3248480404358026903089244674717,3248461060364195340917863094942,3248480403177309174984658393759,3248480404357900795702069697184,4476666848432160529054062221985,34400878289681773813847194585012898,24014927634359034497631122274654883,34400789156790314666822143133883044,36348603640773628055414814773615269,4437085405367964597072870513318,25962722379003041012127721604520615,170161873261493698349549149026134563496,4199373111055364716153771661993,2931530272877618485211369183914,24015403004544226530929624579447467,34401264525766285732600836907080364,4753981135186490356633856154285,26936277996459205673996728802876078,4753981135186526394226968140463,26936278003712760627722096963099312,329669314667782341886975677055876209329,30507200268063640538086415674383026,69726994937104720231400185718300924367431383092522351449814306816022404078466733567724741877721143988,5575692690974617825417313494770812951499971253,1287202962678927056298359362745851655836206944544627382,265862475865004575045682733644121643705,34888101768912445249870628528560826,26611551472501989533895802172480187,2816363965088748691798481551622166021014898579942096134384049611777855218741484227,35374939035030261663501614721931973,517877265961872205978778364523262695491492451891845837,34401274451047560024702330778983118,619321109678213459414463727151246053021072015536313846519350143576661509378866867883332442845,12163153856342387330883731875086823016473211623996599573214,11585384216544085454476835700188604972753743958312741922632585319609844649861781359092297824947595994980063624383753987534054580843289352,265862476172014914599450145013847563017,249914984625692740376979467482219420426,353584789282056866021444330250694630158,69726994937104720535105265248497347513857785425375748722549168034417242733757636695749405989372599056,10544766670267242386942714080437423178983288814222006819602,10544766670267242479508822560052658957732427532658234891027,2236792334680197411792082084801814822814295437213333159114838354364833870118171252948653742868,2204199759058845634411786953787264772409132396675568983608277074409697781981472191419457641238,33270094733350402707152736424304562023351779946906808376492571233953587504038823762713,37484250257423127868046414793087770,372203474579307724337596985681841822492,329669314667782341886561352488838503256,571203542524761869131430357651885708031892080438365109060979865935783004912366316806491901751206101490587,86601778214678107621374095028208234529612834282399,212690516020761455292052988652118088608,93546855044296986888230158123121833838913463786405,38944762012252295673273344550509479,38332820851612460907926957995492534107022248938150770586819273017961674749915282892157806405701005447635084090306,69726994937104720231489114043387322913259930736532714909658853090979722097365374877347513374264957897,22533420232682881167619000280321361512927911869354556287088282820152149365050305098502485634517953264176285293361686663819769521023065087]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1196781441589601200084671044372692184004377207836303111893313682744216163734948875558619414234175021058206872793051411876729060632537727082387920979217098205014049910418209856334464339905711003835858047698365036409934038712290950676763771928478371652287696069002635482646745272179508222315549093243225959321744938056674739691619405540046812267961902509444366544636567295522208883518849093570832019815875960439051111480192327299426908314349141742962054733973009457366543054095668754882044167703871138266116440884555862683179115916028189068988781523227624404752075907973351172690899503950692596078642271819974936240858488429755767990128751787255098928262744525213180720085695826488374546908826415084876315812807367606685482675247682891779179062267359039310790812264050389229780732254691513991064944821270155242036649510371163962487618416255783699994215674827167291168329474837771827107646799821190477918143611131586567435217229746495381314452328720234412797322390774529935540823617289951303839106437227394372827561758119823569413481522807166643538188429097767243106812478560395735652459857608811144624595531802235374648763771043134630271977189852270293113664454699494553961781887976801072749353725862612008364678230191718078366741901511664233371040755674385873208160161042001031368495521882297559582343895366567635631067159607931053140816733180226180436619550276692439493457150655493608243071983763022576129551993984772334072120412957532065442260400550620041403075815494392527458884077631116941368342852294959092946399727008471532985782068279820569397793983862218549235089554549127893641275354122530004245590130326078685846595239870409235044970365130583960571822796242631597188668061076966019892766520093633695326353553068789680865814592613777072833438144015873279067527411360874805917003757005812108333154123102160877465680766517142137658155973241225075478025263780112163283064765171840100046666211400443658164291371859233833313938165797910581444007037871379256680167605906499967525056018896094283804865717288655521051426152439851666364463499339524701245131583960998534879750693858011226218394999027949710291119337163981479428974772950778188655249847910450961842198016943853086870828993509005927110494892205772595745707180475757161414738443424317513012300445174755110266661959249465223125416949229166027889354953813653677114458425526030713832127999168074906044384580870442216265261784998453142762458353934631029852052545835212991889973063926678626792075943590502999449749542212578639275146172995318483964597433397653121838057573141852789471670326215772520295675699290777139806119130490834227317667578163369170641421410182806645119540943853566230772445331205684530454993432750938222479846095706191486284553482235066075489823560055777093724746763852434059382530052985174770056163064366495114564149462740939232671426188501611773086817870636037075492343959150894347360602621398676522709229886981385570108029205861308607180936269624630309439951072486837891651456514680281345459493504714668946044260802092463147929048913197925452369073152077817197836255296463397490723236425661726380513292231448781870147076658638838449273855425301954208420796278153796962615350320232402422205159397180822290303414953519562401806836344911770276199662134455746085095916070265805278016178268368425218051458386607772716913842566509251897059599103323551574253923814532545102244119625320858737978018389350383005858351347650897333079139479733672042193871011245866788979649720192362073819878554701019752929647882090035928561114546959904118086624000436892965023294364807035573239340316921605735454085182599172919532207699042824321262964860011433231138553501719564506703900213251954)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [249914984625687902164655582358061947921,1341079759840499971006083916684386130050996685400185912,26611719851689850257485671195483209,2874788520043643710325391624171279861750858,8511596061658291058710668956367807641016011261499337108056738153671238723453512133986187451931725,25962752094399687247816819930995790,8511596061658291058710665974759465934158153810095470574207703433444888457001439158813515550137491,297767842768886324380384625457659944084,25962752094407951443202838046874773,2700651025758472939899007879572004011416726,2700651025758472939898860197533023278111895,3961659608259324773984574414072,273045939292016285619150645117409035988073173487955707899760531393526549877162684718685449,38944762048520955687397962955103606,36348613544293942338457013966609854,51428270575839545621745894412189096512128865554538175803432394,36348613619248818930129712503496163,110356576607101797108096338201424233487612941475300,8511596061658291058710665974570741369568013291207438493726461716701874939163157160816837830745573,279013818128933725325015232095170886069278647297523880509046099116244463841313085225082343,1484768754816580946555054341115162873462477759572254187,30113265197795033894300522195012706361632351183096410295819171329769104709812826676735]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 142135027961576652808914067221545257389613986888331621071455163389685142397947897593776777862567988336324217353965724244260371616927001751789739919808851572774198289086289884064824434770297024881105880021493236422908151694719852755615204045984962205213655375317389309491588394837994120323757684870255516358780389257754525257835443599894880053390542586461075932784998346516394209342448394586985135437814034268253431333151587719858055850097312098807670642889029035326169405084509211703055358501531961258600539097603012392422577691048801663706089252216291401810703630161121826041983787025790672103306719970310359674952526913185194861563516901971123221588239077508391606205313689021838397589232691463272401199225331593245912673185581146092695467222461690855379797608335836375050606591628338447045218191889141126267281371494441530309271016518320734553341627848464906617383722971121464620351129288944973204062495476037703112917270608363576328478035410800133349138359361279538269064182268461300700683769320283495390099732818180832086516571164157403144035125357941824944236469540129721841582337722954343978171160096678113586954003153206016019754155106148765133910646754015865844834291431220031323287966744961488287866510596004228286081237039587377896253628985990428018400427325347696684327452952537502762399137996730610973264351037906545472830813042290348457966796594523059062380428116933378354290507993573452167486103967471021752774301725404618499192226433896743336659758011293397982044320223327891461333954659220026041267863838233609466329994208437711690230049687581057769300581650442146156549548230240712155883232245700692799211653392512781057962298590024701758754756731445923000925743980325653638310424564799394938059981432594017762072802952528921047717636588131687148223327588597880142253763109635661749332724628958425011250838575849809961757944121020630849130858325633910180578265658172801258759772576948357578618222822864600153388994263371902025980572916883552038973673765987233148884018168520158556546432427485855319839703991300958950712010807026462713501146655859139924377060355059223935462644004393611982544841050872715534069347967516651280411682252200799549725061908035635057438216853849286899071639995860018927253092632361387568353549770013763890358410280596392733304322009244437490584217505340054156190557920048354984230960555797077673262469349329754568200461442471565174383015706403960039521045982349838710201470581012314026727475636483107741030286339309578267741496568435932916242874775917918307388034945683730200148547261765196940542851913085294307876547792767173709988414947301149283993756488184894674710806710282277929817604775327617577787889671680500995496593994068788395703588615653334995412683228682552076109609784339155232078371331794623856572492154662599370760007005410078097846305703313615392635134778628956674853740)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1039013191120396857752766842598967452339845371365630077379728837777484562513286382063439683098,25962752094399687139712835882327580,30830530399283615249887734573473309,41378651200962255605644569186606631,26611383109028836191610010159291946,279013818128933725325015220572420674374941887322555017180987274785684869948270390841613868,1229744545258523204934016140423160892734538232306573372885081068543072765197264624088541200825975087472173,228286848015135487825166270756165696783303590371365718201199159191468465933786106664754735,26286993318060046824709804441837104,34888101768912445249923409650327089,265862475865002155865607695309296115250,2918337352985941592883281858904180409835059,43486476661956663344217073532378683,34238985495089327422093531833015868,275035232237655432187772162587246107654138238116176235441463562970539593972170123837349438,265862476172013705378482625205320031812,27748455804794756830026510030839366,751327671079381300143742187551609514912241527158021703,34401264547527393225536329593560648,36348613619248819020188510105640522,38944762048520955777469957113126480,24015571422418008684149211246239313,2236792334680197411792082165681654824266214821214378447396984342949236672746309194331081580114,45191318289781158529746954191281748,265862475864986437616253205729169940060,3248480404210543035688134418013,34319877384939780754012693474680415,329669314667782341886561350289278377568,200732819238771281090624943554426347117,285803573386856334713953582893481008751,26611393006504373730557868005105264,26449272401930183902095358774320753,3248480404358008888690196356723,1030085803425866628615685381753,26530045435023261973509337843342970,269076216857204261865849412705720006593113104430051826695383020278650914580962864342146683,138253991962742876746046859520825106045,571203542524761868136358822249761550189760468016501540389612963231415648348887030369180174059751387602559,41378651200962255605637963526413952,354245183993966258135752028319805185666,26449272401930184010181749831212675,289791500574969112473386972039515610756,289791500535351403996074101564446776966,3307889435804919377075757358728,285803329829580036330057194135986019978,36997502145959058812132676432305803,269415772397458143863466829732639541073837354066747023,121319087369427989526499044688662689905019254316689,35374384433056663332731542563364498,200727545634048443732645679314963472022,2373936748168258671530386697252357323497114,206045106109543777319787973784808136348,42090562382727454293011416969829676177205289691374034114522471018269956584078227771786748417305759500949595987615,2700651025758472939898859693068292361461413,4199335634355046747838459715239,42090562382727454293011416969829676177205289691374034114522471018270001185568624833033031488742340826469626912424,186104251986525289928608190581900353195,24016086405474498940258565040119469,8511596061658291058710665974570741369568013282227241593894738639073203062175550831788282081287854,24015403015424706445376282910924465,42090562382727454293011416969829676177205289691374034114522471018270001185574606359014057564803404093349613903538,30830530399283615249872344632401587,1287202962679106736687261877917840783126101621098421944,42090562382727454293011416969829676177205289691374034114522471018269956584078228015245004020099436737628181995194,11240925983341441521007394059237973753093758652,24014927625896258540359344638303937,4437085412451604391172205092546,206045106139284562441307294615890337478,252563705030939839788697532302248222407,25962752089563983933305310782463688,329669314667782341887047811617607130825,269408099157033899893044085076450046244453651451059915,42090562382727454293011416969829676177205289691374034114522471018270001185567960219035139030805852894142467776206,26611551472501694331934220267069135,3288119872614595078127415238356,26936099727048771907200412662767318,354245183993957794326849152608494526170,41378651200962255605622568215617244,24014917721167018437698118224191197,27098200556015585089220392424808159,181245382982185712283525437601411127642498677513952,348267877318712142683245419468543041254,3307908780684068547398826663656,249914984625687904231195321767769710314,69726994937104720535105265248497347513857785425375748722549168034417242733757636695749405989372600043,279013818128933725325015260068145807835966624682157716802161778332085201663660914086682352,41468604950067456089849,24015403004542750683273349849849598,26611551472500956462171267321208575,389921837987751972550205198338739562909349013428788291927070242331629167484678,389921837987751972550205198338739562909351007189592904927355143546468690206475,162184233775764140360870569237741707023,196739779833645886687998519554443845393,163706025371166080703984609698564168187927975173908,30507200268063640538101809642479382,329669314529127012267511177946068426519,36997412994932974555168432090947352,200391847895579231304909474337131758104516308003753034838511847632829750431465503896113176123508680566765825291208119519702785818,38944762012252443247195142530572066,181245383063859461870531700954049100557894309814051,36348603698803543262561294213357351,40242836246231619959596413208764201,2700651024622568841394661654154507363721002,22124778550444591446594293426587290517248581421,36348613544294975410161736666750767,8511596061658291043872092983191030806571213756411419854713660500002734872859708687466399155003184,571203542524761868136358963060180283158801288856029280441543657409238706299042807770825106273587812540210,41378651200961074599653096927502131,2700651024622628290324645054591385770303292,24014927624687332720740317417152321,24015571418791378817263514471898946,281815158925738261787795402014312210247,9926833213547554268201799046894046066133489719153217464024140599030717931272787132385402858147806193357594441,3169277634155644630609611988811,40242836246230291289558373325348684,249914984556359634810817154145587044173,329669314529127012267511116365095771983,2896650335486922270927977336381814061735760,2700651025758472944737219338763801766403924,2700651024622628283070057119235482987175765,5051103672675887553964964519768,329669233399483760924209034749625671514,4753998062509238274873430646619,265865153450081387399248813215248293730,265862475835275876673440246468148993892,372204529363633854591404245344308797285,26611551471292030678585444024491878,249914984595977341221788436966342926183,30507200268063640285858442892844908,354244615838900884223001227105633673069,2341300881452504015382672551962631566991214,38944752128075679929761952311549807,4753998060147964961446329065329,5620277838513471104152997434859958932336877431,285803573386873259675482277098955415416,35537218121317955232211248051068795,3383679019506195164679838232448158383390542095068301686511282872754046,4753999269073820598275452968832,351586728002387962581041538487933837186,297767842768886324823232579614715322245,249914984556357215335576213817837461383,365738202831137872649872767870046002077614344639170856008515613452673389760212328480563314538126292655245357477896082,42269383506330724898931301593292691,18457473108456721297118797215423510933965782034593828063528687222198834338391441163278973728726941,200727545010051708318298544116743774113,4098382324281662225011490455834705130934620630416625316906193375016213380410548132,359057019408000589192339377,186104251986504738041974677508349730738,275035232237655432187772162587245935993684477225388066042884790652060326254296187123703731,133426356148,27422946905149826026989546490666934,23853123972658047252902510973788087,21905457970150020451226353882210232,36835133924360283479665662222245817,36672854840491327065958419338993594,4199373111055454801342875606972,4437010451524300507314308259773,3169277634155644652601455583166,4437086614293658086721343987647,24016086405474351366305971874013120,42090562382727454293011416969829676177205289691374034114522471018270001185568624833033031488742340830870357778369,42090562382727454293011416969829676177205289691374034114522471018270001185568624833033031488742304797672607948738,42090562382727454293011416969829676177205289691374034114522471018270001185568624833033025443375336961578352353219,42090562382727454293011416969829676177205289691374034114522471018269510454836722849860803435801211567317996117956,32453915507237153225034192329908165,5268813058533514346204580945862,1941288267277360368392781012935,5437327665273008792122359422920,5159845313771883211573554454473,5467009204911340248280034844618,5556111869978225804651614347211,5516497788721093635854842372044,5229172374118651645804191096781,5358043881839388128300522250190,5437269626206829298261298421711,5397713584015876623325587447760,36348613619248818894087720539561938,25962752094399687139728229582413779,24015403025097441167866622859059157,24015571384942783979584009139953622,4437085410090421160731156127703,40242826342711010330503845198176216,4575714142308980675212971581401,197398795728060430382278419822793564122,265862475855098636879760462186579238875,15578039514540277747539672810266588,69726994937104720535097852742111336998244715164440570812598176555475062506269664814503050197733908445,69726994937104720413681046979991269610913971711577685873242672191110971263183298700078838570905149406,22124778550444591377269651226605962137548791775,265862476172011286936547585587996532704,22124647882680307497095562130999490022926098401,41657524977319446616675792362226858838780171886562,88431287059663199561875624992787363496953995436003,2986071227425027360095224892156299324400965988691941422797916049082720450603071311302927060289174383573214739123604135908,1676260544721728072397509576487847205041532556463742949,1484759992229295328476936901707767183290977016246444006,163706025371154781616953599482190788302644208738279,110356576607101797108096330946540970069349691236328,41657524977319448158416254658033963592196535984106,1229689590450551616316692311847483689011207525883472213367501990028588401882544726698125269645311478243307,153389468671470369487665592578857797089236464672799328926176397398363702023388479865827643308800221164,1287202963437332084736957993318950218541094544068845549,14898705445667842835254130821634550266201415662,48552154674371923910641,395349592170751169210685088261021808589971043959990193366419816582000095436786,384494083804752775889725308416457317228726982897586390487720668081258239533043,43829788191502278696948,55635704398676391731189,330041766593454182076882934,27422946905149825990960749471703031,37159692092101738298115086899847160,26773830569670458164952863059582969,1039013191120396857752767193122707168112122744261459312203620988399103115456035357672762417146,4199335635830786269336103493627,993845969037969559076463646693601009167681156938833916,1604372926958157698836743419768482128931013011853156349,1676260545301552901382665167231589933876855180138913790,38944762012252738467190905565126655]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1195336654273634090453432045822055496371217438447703566119229920814383268735852750806735392478271919928481333314519251051120210029891838248637839487215701145859145215144916427389968333262390354154477956523191673166151682813126223190685329449643485153029192867160734533060328636212262979563799403554646058869127964134266706203613237024082281038678169237668350803912933303195255053189026671787167494103048065120694652787150935005098693232526030054793236203006763321533622173336973518627486453569592304413442220800711651402939143023267671082509156320788319935621958640743743809833556453806695587908216899112043565459848673739021700768711829119488113743628682431842239484699404004764824531249902738940586923703827048980052191142467803825863364502307764133265729497973917202002358927466042426237873999448312117650070213614551145923218224378650059508241785161303495736659750140806783536756408118024925345759284048358972761038730032524627648838526844867434001040419256995512056212658340710874359729239724462484714393172644208178924290378857268079313082048132974428769318932752403287985333791312112599665725220817026835744599322537023193592611487851638748129271643160844669657177368571676588499588172048002727188222759999820252805625113463792562431583525946870168276677114348394782899505433142352373446381984479706093130344550679322347739152759526867790350230568491598378150050754760721248402159996811407433180991314942833554784720136549348260380721257684482393399553323608968197893805999996384135359068231565743279883060103200019783933180721826665282070680794289062870106100600523740595195925360781458335289245060949814529398915196484285500721062313818227040517151737633312603440743943940684067000144039118581240713366854214608997321401200724945074966067715689007006599446392363015813496775435182888066146950974866295843237712280201167437437435544244597168650915843836955810427673980372518523010973656348110042253320287473561109106535293610816959305824354409529035368394855578544966676823274798708622147774883978715456170676323445123599238778668596400354774557243034238697740628222382877265412583083989561548410454289709571705324617386791552317707109001938486784212914795948224650327501679430290225439327184254029569810867356507247570703538037514786601447446625973244177163362091772158984761763831726235255368237935072694626495480582104200336967175120001449526909065712644860967458259793334930025768713890593497433338046033139520212148663567674020983606513388337440465949064633452410079243118727003565983716876154407593411885369060293943907379944600334424510224902065644449463534996602155521049512710531266476265643916034038177415815017822233955597254201549138162618293870573640136612971092805717537280224984084420318539112191855393900459905044070433871493069853657040028760880876968610749348357680415641635567863723864949769631448773083053829281686043226307851251320365253420187679708588048080612508156187126262084290010345326857616198746760317510026542794005722605813434682595116336173655237259449214040484348112479730200322795016922813815404394237277857393378927029543076799371598366854087721243459679819086715421350282962200238433497477848273612612450527520930171475401850565912158217565949122456811623656852559676717443091858990362071128631849479855398947180277534010287143686801784814143231154244570207554823191742534842794620561926697946041379621116045341029296765618171825987832379440178533437185504655502682042131709566752597535686858214910850964613878329423984479243350125742397707974148546951909038186507117258532554060203297934865083091323160392185038313101442478465878007433886784444501975945553313634006568037756639891003114922404535575799385491167713306008222713492634936689099386832887415256637747338204830774342544058003628742393564124309934930733154274947150135605525704352305382757444561297460411235801139376920913117098451837046875632588226049263951592626124868903434938158393655328241370265272026491232040648635579219875837680986361044933256350877749128945626252277)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2177945402285968896952790190362570185515013,44645776712785384844955171859136474862990032304586286133852003595296910800422127879240942388797230158174432108562,22123733193708003007256512915451443979694284823,26611551472500956498200064340238363,249914984625687903788257317617523236893,36348465030176330114072247071154207,329669314529127011234061102679575765025,42090562382727454293011416969829676177205289691374034114522471018269510547402167202364888162712434818654591361060,30507200271690417996972081419132966,289786876145961771415217476801295687720,29207848483590993956023702987743274,42090562382727454293011416969829676177205289691374034114522471018270001185579923514455458876455664394363308449838,37159692092101738279995128829878320,4714380351523042100796253970481,8511596061658291066123174680174704005323036816060805763471963659451366470852776517692340701667379,32291636424575941931260861657227316,264535763353474756201991309898597638197,2177945402042579981707936028535229224820792,303081509101033622453000683732127031353,166631347792662100779071171368931768274433159372864,1365044001117487929582151035816812345350146132627529794,102286270531,36997413005813306931700094663303236,36348613582981044305644446177337413,34401264526974473574346326309707850,329669233399488596627505512079257247819,4516285765540217175348414259277,344805887039303305568349527816844707243665733151736087466168082581667849712248956023550176946721083195654319288459342,9809162813379557668365207738423880430771185112591521816655,153395109028534878346314441635518888448565103343927557385956402997572440062557601604592770423222345809,24015403004543193477223899436589139,36348603698803543262541502466760788,343610791872621557239770770623390916693,2700650360008570969491268022784478535917656,116933333969616434252208668891460359412122296524889,2700641055169211539279876315016958179713120,2341268975356205881830385299460412090523745,4437085405367838472092169281641,36348465030176330060011458282922091,4753998060147892886247217995884,38944762048520955777467745472913517,329669233399488593970904145081876881518,38944752108731538506212998047080559,2700650360008570948939381839642366060175472,63215343025067688612021912447341941382158284333172,2700651024622628262516547352407702521684085,23139743209830981828049538326741799438775367611782808740373842704484265768679203818862953456827724605573694236522692802093179,23139743209830981828049538326741799438775367611782808740373842704484265768679203818911954117664339744312420179992867424542844,160784627706615053042306989768226414787526609477758,2373976629551976331116860018831492963246207,329669314667782341887047864394165264512,32454083870705731396463146419363970,329669314667782341738987399898625220740,19180029382980763326010922409612572752151486597,2896555290654562075831835521414744733261958,9927157977628895561040576043194671288539167893423033335298145024739584107086581741159059771364825403824283786,265863855375867962913309200400767262860,38944762012251852897356972601286801,42090562382727454293011416969829720644082207096613015738346835672350177742421219522283555662368242464360721653906,36348603698803543136440712900681878,11062487347334487942603347811156493484757688471,26611551472500808888218682208198809,344805887039303305568349527816844707243665733151736087466168082581667849712270734095276575263985532883817418828390555,169496124042945989665097755756622127265,32845135913176024472889104132186917262523753450864152856218737269323202191650184405155,1211771632513129182632111379052776852134877989600520093549909349702946451010967490651017547837290644414629,1486468370563103889895195782924636499583143,30173966186365647000374853050017686609755972180379019954024514577459394809026844205225,329669314529127012709926804134576005290,2373971310124390039708249346681830655828142,25151990495518135063633940775215279,10000865737349224919805811457744585659210315978153671473695926534102709612608995296781371517255293514886324402,2357306247030429951114795393205,38133128897534620236136525740056758,40288013329350044786871,249914984625692740376979460877364011192,1959755441898707304060346790299860683647558146904782704808446311650041513717888397839143706813,153389468671470369487717484626147977610785598360925493126588870740805508571706803495469919453381566661,2297891170954439507351533887691,5138008103360284947877370235574911642725255089279056898745418825472406809579780658909772455977694280594596044,44715231907040337174733,6081463178402656358419413329723524264735504269431756234965,8511596061658291080945466949279426809837579838743517267270254591671291712143721486193500947226845,8511596061658291080945466949279428456346473437611428344453163456735023321455963990887610086498528,3327632183597052416259234759529943897207865452708080926249620292763622732708880609,2297891166231496493352251138274,34401264517302919443476703504212195,38133366589275718216912308687053030,1393966071032206863317590806199257819455719,43893669991815062738214028346073320,297767842768886324675622598228019945705,30507200271690417744706725779120362,36348603679460730148707435671462123,4753999269073784573876480516332,289791500822561956476607513468725764333,48253138119925992682993414055804896537039080699709465455258402527570473109549060511859253546445191235572259201269,225985960004859883121437423467369734391,47371563053654512607484,117293223019939310667490138593108784160215018873085,41378651200961074779814674208366847,169496124042937527184234211813264662793,38944752128075679929750955316224266,249914984556357215335558195021281468683,904041075565377921905630841241999991822377204750491918,298432375498543073614266046162669150479,11374719524950642685342765600684489348327612690,348932491296809660466281005539713425684,34401264525765105032823350836502806,25962722379003040868005932969009433,4277165383049858760898741064924297285445117362072971388327224024009742102551219006639327232378301863757794845094330147101,2700651025758472939902402098495965078397214,388071239078751689385287968,2814896167119304057994264879638778559406369,38944762048520955777487551446163749,38944762048520955777485350545695014,48253138119925992682993414058172657644640639668969626580540417521434358810861316534782336190112235631743103770924,281815159084203050035309444903642800429,2052652361666616801837239256099342342267186,60127369418430493483194471356775145861748742132903326937614948803919548711489921743463705484150544367296847552823,291121621501903273450427572234391068985,406205100536749562531644868105586299951215105022393996245118965082741951340861,36348613619248819002176310619414847,8511596061658291043872092983191030806571213756411420122333497899637663634240584013816325071085888,38944752108731390950274806880149825,344805887039303305568349527816844707243665733151736087466168082581667484693695102617519934669009764154448184426471747,2341312180296284739086411122333524329668932,353584464723875827563219733036420636998,3179084428597937832759425868103,73524821064174516113362475346274931413321849449878716512936266,312388539099347892855931011526531162445,15578613939272752863787444742398286,1840350064727867873146225339964625327857999,4922357907851473454532463894864,25111423198109535113332885581654124277511383157483258131882326,15578673360394638670127030957252952,133427601756,2373951369676212305604988639129995442790751,8438462922218652144573797151908193,2416733410593332912086616514914,2248356640289046589891889733987,40242836246231619833434049112187236,3169281252668854067275066941797,3248457433439234608620227502438,329669233399488596626911032522881638759,36348613582981044467807019185250664,36348465030176330096057848561672553,30830530399284352705286530546442602,34401264547526065005911029542265195,26045070262855704062246725312356716,25962752089563983933305315077923181,658839173112475542384220615154782689141103,344805887039303305568349527816844707243665733151736087466168082581667849712227177287453238992601490768875156519625072,1229689590450551616316692326690582901250081065260533676761256355487325900608283121753690413665757959725426,18724300374935347837849803781598852183744685629003824331808640930908740691704089960991588946026867,413046755310814839438456815484394333870361783832884797891529515380,13462141313365143617471599815054015888952075427289453175157,8511596061658291058710665974570741369568013282227241593894738639073282296383727283924743271588214,435153122846078611387537614357758276914532601188804137254983361084720233750903,16876707997218406375844691342532984,16876708003264511321536722106851705,5397709956205057776161970889082,181448059778641439907432735099429429627,132938378182530959275584872833445011837,25800473008111846123168991139438974,41378651200962255659681159054860671,9456006026617632002532508992797327201161814402,220665883629064880959728941110247465348,539746387153924150805006531880291308184850249113023757987965149575,19626964415127235466222857569428059073039049097,350926333013140101358080030046031257994,27016823265510902063684071874208139,170161873746808514122800793972367630735,170161873746808509400434311102721368467,26611719850481367213785215750381972,285804709508811731431063030512051757461,38944762048520955651366955906539927,36663613475681846271812945831373013539505639246025000904132392460279194011,2535573241235889011043306938781,980554908393378670689491460512,367552231279353863301967535967615492513,1393966067137469202508875981346426041311650,36429743257668148554839500790964643,140912772126152476445967750501308440997,13143681514011552953858130199951982725437948920181880725929,20690355645787014686121191260037547,249914984625687902164655582360477868460,2700650360008570969486398046258649544171949,696981374021346674534600306441713573306799,4922357908590208005375455601072,1023782637246374174374468139226923248000974142375567795,341258444614200913996833975057638725687079334980985268,140913745681813451726148126357649236406,680645160573946205408298928809460843684279,8762912169371864912962428359254457,11061866597186511232567729575578131291539874234,3258315008963877428407801323963,14185327923603413912766716913440351238241283386214192766228740816892067183907672342854364164432321,3763488853012987520906568311237,69726994937104720352957792854553596981336715908214068953384936794709424721204237940161169668620526024,36997403091412955420031421109248458,1861977715034651971918688280365360862513850912870265864326178752099647477356349815049086738901,1959755441898707304060346790322903573385187004742713958484965895427817390774561102260486971868,8032388858218151860399957738627550,239227959216150793952679051551682449977848751291998567686665000401186732169136325044642273,150108592584295851601158729475226394127084919384911819560501697250543622971957819546930360545673912802,18056804426210063437101360050654970909830213857743453861732912837527921913658105871566614239289827,249914984556357215335558131249337639396,36541956938209240966662420811506031286971317461478,37484279964356260222626800415056360,1069699889406013868998261842411,160190229780312344661223248253991657966,36348465030176330186134239155102193,2444750043579849318059466985053404553421307,1676260545301552901382421718863791123481600361447825917,24667243172166816740276764467629925724625215998,319700023431096891877430481797523087871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 45639641092813387754282802510853429601182037425860663585487660345093497177883519615918667354440266997633648596779138611696934697484720786148466057183066420414410579832994329951322403196040180965328497985016019871331044563814078623565772779883355603389475251694082138146554063084263546870988830833027580151756026529279731523036261996634310439289275504169401559421247972317894128280087097255533633735287075999522178305549116649162279929959359623398725249263588166271096060350822259790776640013949493608887262073580251656303326058738439541464542762630320677616040316804970680510886939301935674368780210128429336384515009566908670273151980636608902236911519661193469373132884117661976263029473210613831210441926833916152435480069117828137665046706143985325335085062270582863631678290520505985712850052791679024912655933656489452772482118102799107324747849457249192834107292691032029769347163872906924156361941942827830125516377519997129508344284216982143296278973839493678984814331887207174697341233128703990580143632839062956875012065022934987258283444849179492277869054486582017487328377124671656255028117059832679179935398581952908544151580388090791111153967618371980732962139458608121761620361268770778009268118547507159141832512151502102434219982675421353698619773396799132490925795360726631893495371953780734459016657923618938797360085073890122856822585557414806194595818432687152947421130772629166072648857981542818844863386478483110748411154661486884558798427484186864218977854963025254657665927581005404587467706585973403831846959826912963594933403403705234103820803154220495942256256557740437388362090243945492992143588388627811757102823868111935745212928894595022366598495451045793287845395756688902258015740602074291376197755853167801385884404095782404064342945030834498307635487835168410347603475187328468650107099509728599462819645844318142683464839173164638990977101679368722320772167004946562998797618489581231523332770959379415029498084189594255069453277488128123068830623763790087581399465730163987448432007852269935906195524030994365996230975917340966261257065764840570561005396192753257140621830218812609251210790167003405088834199905912189177663136563879364688278147971224411182899341157695246492146819733543000367604331276438181245607084824347353301174054892823006691648469817766886375344078274241000537588481491112568819316348364107237009190159039063061788975602996347324394701034227628531172729919143868155878725271894458178221927374242881177742718210555882002575180223976978721610060794421762261984781155685687274377436238988177910898457371020939561942849475796670671669834660242288577089241798369084899467547796313698517648746477400440702805387318882194958504154965478781525773602835660584683518400723466654230105350736096358038801694347313348094598289491435607814715872051451426478204395351883042656148793991535114864375747496433675141037264746885280886452154627191096139534585193251095541064367297436595320732120217138175569647550084758514450349962179136141387565708796682681744174703368018449488173875909174769919589990866097123438282446888601636380911438281621412590050232474511433923266103467540990277196591437749915382805483134273415386314311420261377822517997416977915445632235190633571349276461127072563649082986287264884522048545651382701133289713028922419488297612847257007632707870936744498541073399942002985772243885515073482313466526380987428568426499896380193378261710041991498435187216257933751308030330624656795895810894674329583026726675381268042916516407011983272651532637767141214716174850254075043015563892754231911027257448863547712451568454124849922836876553528495573655094125830820055467812623721462621818135000015827392396883567313741901852928478301254731044920624500461763940042656302705469494668774595795530154396711626520854144477640184026649871365660990164777051584781958681697039390652410619269517538254197210365417812916710763301413580084561603488277)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2618982591947545738260058080837899010875905,36348613582981044413735236354482692,36429733317878731373643538887614982,252570520663333108910138647590993306119,11419370021989823119058689621496745598861484552,18823977800884979702348124209750537,1731607412549244862398280873221053219347422536978442659261124101740646844325486453423183667722,30173966186365647000374848228884740881295938940589540128094502717943166803259310907918,289788985546274739647263435732494721552,3228691499240032483407235752467,169496529740660502482443517802074087956,249914984625692740376979460881928430101,289791501119667565757524818067067642391,39025891686938661836466681323135513,344805887039303305568349527816844707243665733151736087466168082581667849712270734095276575263984794887953680879952411,3169277634155644667994081370654,22392612161006856970413618113946143,105267119076267271097819242177062143271550017509678744703672864,14318020388172696730525442357800960131483148837,7226116457763929726604089275721537393599020796636029438062928461111849,3831672420585703273945420019742591548696688969573855614466540440085778290398536238,1388512247835225678711245106779026382823983,26611551471291883068604057329115696,3288099321908715335158465962546,43162116570670403235581058788500020,312389269503788992339116048424494637624,87498540587382135265958799750679425355496345249010724698624718995037193250265374993784431585936908936,1252389994361083297980709390106840874984127,69726994937104720352957776570297034750128890379314929260389481145680829600634803469518339762016068305,42090562382727454293011416969829676177205289691374034114522471018270001185577265139593527459316538476031216034514,298432375498538237910356945134169793236,1229729234503449723850545481016430171910443621739288119808768975232702404316112959776987879945679722259161,27098339224645602340964829340574429,121319087369427323371008308165183199401885728613087,8511596061658291110587336947385012763614634956134195955888084440717603066298862640567233325474528,265864829109788672645582608886605030114,30830500683885788242436133570355939,3307908780684068553995091124964,3248480403915251002112605725413,3248459852176353591022632313575,2177945404801116462586411520497713007829738,24015403004543045903271312713065195,14987908427791193491983169240438849715256566509,591097437698619495079716940827075152590015645779181771182333355010521745917305727785539479513086072780209115185554167,201928716485416795790930957300122158528348428514199091423923281433411129513048329405506296,26937228762215408602984871358767866,14987908484283707950242833953951767473993163515,27423036036831769076487460338377469,196739780002063761798353350045605307135,24015571418791378817272311907099392,4575714142751846661379248825089,69726994937104720231489114044160345482148494630920598192091426175709755742151145151340675746210685698,249914984625687902164637537175642809091,2047303554053635294532858098331679192228612,8511596061658291043866665228994543409054298371793607764108918170521456136030310812157336607957766,26936753373896624423361110571655944,26936753373896624423361109497651978,2824649826625972679215919331875594825861705240866437733814577379966096638126597334861809446862210947610654596911950045964,41378651200961074779814672329057037,3288235932887478994295941636879,25963197756447100751516811624719122,24032658189687888178490240397971131336241785014615043157414154569975182433185752128294094381454232665685617069158001721289861253260485398,265863855068857623359001335084450587416,34400779250852296318503275804762905,1383005126336948828372125906501576659367258981229044506,38944762048520955651369154661360412,14987908500234443899661822215098082563570672413,40242836246230291163457577316524831,2700651025758472938690081951870983779820320,175401428183101427229613827673078337083423846736675,12163081962518817783158759987986129997195563074266295968550,12163081967999850429120689927180798771620075045264288129833,289786876145964189709578563828674339626,13070103765463135331502226614322835946057890073998031692588,2700650360008570947729570576312198826992429,99639967481854775027659686119237736557204381254177331662562094,26611719851690145459447255248675634,26611551471292030678585439728968499,37682762693105437365090147215705086877436694448564311439255170050237965904247535105319425221992375501706537739706116582318912,1229735796255624072886318650414250765641191175484436077385953238941674780864478450833372722918984259117891,12163081967634475057899587264534014223625878064279969080132,26287161677905389636427190722732869,329669233399475295786528078589718864711,2700650360008323352466977630651960259945288,7171536714892235045580014709345341901808195542800452347035116464350026,33207904660844987032396,127615299703113955308007149046949094221,312389269266093624316066273627577459536,3194239696795664159131280984832859770737437090455878638708387258957979794034565969,2941496666928071542907461542742,26611551472499923282298785941791576,2971918885460017063918024693616178987659158720562706142560330454159777482281493342,1256646908954332457974326226238136194642997957758943627423535493732733406549580313668821076593059534742367,2253109510309658361464696925709226068040555409057306028042644541821518650865561659787774010208,5449923915134934673456441877335995466673587937680175728080008310639046674581860624351051815045695280729138019,18457473108456721297118797215423459923123637821674147475041282682790534548264331148080360817435498,153389468671470369487665592579631048802863564451578163296246747955781747008822374033638137453477372779,1238694775224335289728548419536523769609808855765459291157138660524546770274519950160596682954896328532844,2941491830929447007632860357488,3268310416200443119517873316722,2024961480960195919802631102996816166732926165886794436365022405802246961686151938647996670843,18457473108456721297118797215423501060938487186127729445344271065908197833392973289600119789331324,38944762048523317050794379599422403,5449923915134934673458928615320258709792578811029225240546671249617889762817796319067943679844928651872281556,500286283523935351216753422789409156188106682880077987287809330975509561385951,5449923915134934673456441877632457593216731323150379656636577944057427012973484289102898045065241458259370996,2177973983284185192088931761632634967270389,2940209146320842284436787560927086423483383,2249014550538204328309693028571237907941464600890135052150474549247938565046978298527417279480,150928844997184697542429089700462688495944480079419364968733116971074958564960023260424589935054857215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 831062030651905443590470674241893155946993438346112146120219832518567247994088628523071575829772396297327951917708269206099304344147795692651294567739493784982491407485414085638083097884776164841345880552205823658564153270366410194155590923385586446831448179096140624033331193207556823123608644947184108535928620772320310886722063266771660776713631881167033192596963248120440038210301096072336767309100161675069148148467438979850007105213172889573382683677671752334880009467853816070951475514590963573690770227359977843066237836998979738486612705182414700356281182139581916205719106917798763400441629909766913360205681897161132923935680160258095850069791034102498690339808542959540759672360034930090555501921686535582621546704490786172430533581805181775631707287178413185440175988116678910592261050908686679024055690787222153108130403869875916873125016517400664322924216693507490274410370981583314788064997091080126199162813599648254627205920829334423674090729154635157031943331201694975042623210018168068331215274602994641127544628748235740752131483719303797790112488077228061557264315784833265055469303082727571497670211922743905764515811029812124448801992736582909842223252817322383874965151181654619891792255845633981791852638015413954605033120221312119914743146409452656310460536218871640604521798289795607734566888371367677726320871365719791255348034803380808465707650968135635891134009007760104452583717018022526586997586726296699792531487186748024320606486095544672142630346547020120353484515996179766225860876689248474523327470520362440196570245438049214721235622530553069707309405449962481007192756124947211912239930039155209102058676065369072175275210743844165020112228421211539301930234631354626034940567223885648359092159784994375627740134806123287090984485507093708339769997996277618670986907949692549694811379694755136646361847828273311379765611925641409286644782415803167410245730010760184888611297290918024678965164142003158067540461846420847187531785611321578891897253772686496510238913601158268548605761073556768530009899325706577910300993180498647860955881304228370355751735338496077224157835094022921626141266361895168572752648496238930242701658780217904009503386270046041995180163348854429069353251748559873170612006155995094201706333071845314529775021395799071464435248986679799988782256797233581872754250962578326539732897466685144951597608425929168907022891550948906697389287258042441454800111662843881909669159079240995836366171305070689159216704932987577304663506953109584645238431615876290754529141543130387700928821079881695732996934196398582499005238060683036867446196139600672189195843102038890138305508341829392841935233895488021592145450360391249597817473406269582624710742441785810699960088333403017540635142311366114566887727923038810208560180323836955977570788516090088604768031595017092383793494742536169187429878773097396075607977367281477625431586808171008826017475069088989563861734533699976318893279169070251260401486792441772428414643374588798718771365607090739891488384642774209756013033199425965376459786064137295095744794254484898542396753295824752193282910767587076410765709236671897858209554047132324942843660813343483885224508097468564228833873932836304142994401322)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24503042583965442486148619364934887,5516518345920857878089835914510,26611551472500513668249323558937871,656327998529547156840430688608605153890077421758853525184634277308981568160169374457430680405613599891291528354702615,80356661767205336419247791762621884832238187176470805066393047,36348465030176330060011458282431977,9913353851761593747972150372305305835636827147092201951030244586236407730605127120071862423496177,3248500954916242623680628401651,10348721929557946407712505632402277769360352760,249914984625687902017081598982059959802,26937228840794701398171633912555003,46031560154586979282178054517747335329688309799321157092701853951794784889401401128191925843398231869166775292087249662387711]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 445270329477674435151979544987981492957018792565019110248949613116338444066602936736970719197426768321640676631069074431407855583199711958494799164505487069747866032884605911552293390871674538489612220449700261775748488743094977179100452050178253611342250267696244079376080620412725168445657771910497293990876272160861576745485819950688944065541684734143736863789293275576056269589525428375947655677440127088693355436136946471516694798539151785430923768936768562524290297917153857221751603987166914452624434612284195198371225255392321618390812598479232662470035621160669667052055337146842656154805671081742708608139735768545131576352275625096449862865316889538064869109688346840079205675127167471330007375290777292602939178149230931876203635019253897331859210775259297309359802266200216140216734825170486269917177881662167297398722708581497117475310623687542339274851334773068461186563258766923602210474069530422247622753442822681463162015290165216129264683545597716656272371500313029405361163432748666867998062154700439888100545476733569322950801209228794075179280504263972648258350605645748131155766095069231738674075783099209573258563632867032605996731117714794780948499698679122558333478537441570187846884339481905076012252799191825337048723270622546924767801289505997756587691994390417413678100920341100510167637276345678954977350975345735804593225348366597425046001027235173159793301282903999069368058527969438138564093382216488248994348284626703771541606368755409994540635559661014392336968692384745289360345302565403935940689865432357190505871723936237552058033463761323722608276948838447924002848957954336882151400237476363379132674521563699839243938391845841584425608676453584452155028345875394589430789669386949042382155366178703136028890777313032261643879615826416226488906985333400740412945125613748666474590828796070644043214500244497598786625636382891318307973417663174914834280443416719811211309144301966153724942791756546051137906215193495152517545418136042696433820546609980097596678411443530499722031196097962584870830032081290116998837514870676011078744985785147071463074910340484888300481002825254636870023701807583706999231967779311637329589438296076538428132696388829211355922132996239585420040022392531159695765838389710574019261981867345845863975893614282928834143890772314240394701149482298963779784499905253213115918306817411296927693083445672233666220602102218918113795929782819459712673142570469983923070388898520730545188704752280129923481097092671495463675080403696734051418614631817893501294273600993279912296330827284904151419577061671423170222459646287170372543866002425135809246953145261762215098611811166045753650763666281395069597468628228207326600132010795857136103703954063014076881650147537045508428007005595552170848758372543454339401958)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [135891462873206274092685574762690077880038209004432463804840583104502123015227366647850032037292943220,289791501119667565757524826864502843253,353595011656118440685056017081438381948,10294117756187307002898307386443012436072195623952172288282722282035732596634780912985515205961446008243627919,38332820851612460907926940588086449218014535163429121620515309487580107348687648006074723773885489690590341867411,38332820851612460907926940588086449218014535163429121620515294513764145421842731081689661233783941984745183881108,4679299420362849231924675364756646633058414936942031447816810240183118572837847627276146340417788801959700373,38332820851612460907926940588086449218014535163429121620515309487580107326906917823714559328629071100785304119190,38332820851612460907926940588086449218014535163429121620515294513764145438178943312185171849019685159852925101975,38332820851612460907926940588086449218014535163429121620515294513764903668960211305236637893756940673401256781720,38332820851612460907926940588086449218014535163429121620515309487580107348689642172606766683191448639580728829849,24957435293893151835254578263848416859286898459033123925297223160553681848943084089403387505530697042673896094185086993409946,4679299420362849231924675364756646633058414936942031447816810240183118572173233649195565178694435336412571547,38332820851612460907926940588086449218014535163429121620515309487580107397690967623199986003079277612601377400732,4679299420362849231924675364756646633058414936942031447816810240183118572173233629383686780616377988091586461,38332820851612460907926940588086449218014535163429121620515294513764100820351669406445483285231103953129575655326,38332820851612460907926940588086449218014535163429121620515294513764145421842731081689661232455740382640271894431,38332820851612460907926940588086449218014535163429121620515309487580107343243130054210069942536612673788938659744,23139531379719968188136811166724848367534978547540148457659189976257484574589731115025682389218868321538561575439524249577377,344805887039303305568349527816844707243665733151736087466168082596637646098680012399620559015015975451696530114848674,38332820851612460907926940588086449218014535163429121620515309487580107441253092115061141447523984456474985342883,38332820851612460907926940588086449218014535163429121620515294513764145421842066467691766356667649249852319180708,4679299420362849231924675364756646633058414936942031447816808412324817348383895495412993318011852680371218341,38332820851612460907926940588086449218014535163429121620515309487580107348687648006074723772557288088485429880742,204451309927572699834405505137446230911278272176399351196034852131255761583876244500020206162085743915399395657422784488146053031,26444811223671211182896387706888703566677001962364268652056779885934059955847348220161591938566652154663389623172955575003048,4679299420362849231924675364756646633058414936942031447816809874807709240112118096166814935913434572090615721,4679299420362849231924675364756646633058414936942031447816809144056890574660659004227918892054966943317338026,38332820851612460907926940588086449218014535163429121620515309487580107348687647924945085359278807994801336723371,200727544703075223114788996453923891117,38332820851612460907926940588086449218014535163429121620515309487580107441246445975102028745229179727037050496942,354246563187936337726579473214343554992,200727545010089185166370624409654503345,22123733203013410254319563146368901555558983602,42090562382727454293011416969829676177205289691374034114522471018270001185565965809094378673492629173029258241972,27423036036832654574369339227613109,148112887547411795972980754703655199046873712032893758155765426108,360820133009093264424887359760476016657271002286371160207656522601853794420621851263706364386174823776611303899219639692758722494,38332820851612460907926940588086449218015197811961544927160679388103324053162626940830045247215920872604618041279,329669314529127012710233048909237200832,38944752128075679929735560005953473,36997502145960387247928572459100098,38944762031595994338920335577229252,2923872924840597328651607569360796778833861,329669233399480131637884917059992168391,38944762048523317050807575350912969,2700651025758472938690081447459029421303754,1142339819045469265424470187647728645214836023487451276135363159064240051507613617083203708713219315378123,112497825749082582939114511650876170894565322913915353217640397,249914984556356006409756594790616246222,249914984625692740377177623663579244496,4753998062509238268276360882131,4679299420362849231924675364756646633058495826655462027241293870841208794794009399651895272653993105474824148,980516218044207988565208049621,329669314529129430709013854405904574422,34400779250852296318503267751667671,42090562382727454293011416969829676177205289691374034114522471018270001185568624833033031488742304797672339515353,5578616111093817768747212894172082389967070026825403997072672917746827266310764747879187170812349927470229167058767161343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 41610223649089054226966575018328061946984456156852880589244736898170157273628058508210602776269543744773977319702387298923424319956529774655649247805640667908057026310664275553722816225517471620534786485051899140307487716792754532945359316996142197677018925065822952899300221975661613662876731081286376238685112079861436428171955275366952094619611688436434527901870639577243589090562147527269311985271721492087738314186948246766036568414354275166378407175748293407825029688972999354932904393860671615284525526606795425930802983901357819016040448203542284958382657616076242377606061038267921958124859539121309145603298562267818486660407075237205968568552736505149809409471273739533865246922118037714861676492134489143896819766423288321026035251285302223904402895878419630912995709385703189280371671705350879447204912112573782278929382116836934438840337738716432846280631195875234482743810620787552253650591367395936445640377186282808595204301517357537032958117328798797043530894206795917577509352562503349623991521960098417120418273086826277760501936677354052390156884096231907907606505893283598449256283914668090939672519675228770077999521234803914369443718619782272441080333651342454768904842466733773400489513238013206720312069099595123880542727083967957010209141320766128188091530960818910134421589911211139390382989115256782161878936495250249295747047976572546217814954385400606448135937337252366509994694570002091353923501907223276116483739795276263782334744446661177777651354270028487137795479011190611702025387358183267930307733183151115270856727174415942556612412631390258109303448289258314987134086592482613608349590201434192774850651693755002566092973135945659856401661320816806065264953276032419889801025992706891318869324017449650659111879563132496393950574239933199807882414099198843863206736018105611996044391724888043622620900603709786331613709678916453718336108003231933321902411931126847918735226790009400682867079492503136546739559193160025076713927887866012035153746666566911505219368519114646728685702560780616839776347885883297643758903872905354760367761095194529960567150201009162119213328186781717665005423706897673834307433655542064215221812748662470196560275712974447649075004355198853005048430931369303536075369144561946904812851576981436634021356670424539602105548680703597377794875299275406816412663949928922250742013395016573827473760014301754236677541535559054101192785746498789870067519568094457898701246685219524799989458173970749020858803465979307382979214818221428949400156155076049563568758292065773234275148500529961577627616733047599474652221812463649208758152795809090326668890559331256696559253557709077956220084630521602751486350915091969802924545697674132792473457095715216231331608013415779726696329185479436188704777901363297265542388390923246081724176297476587345093838774200165619879961759409469294948202395084846414955079411218837802552203820149844219937847274700947636163352269439938748470939530079964364885)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4679299420362849231924675364756646633058414936942031447816810240183118572837847627276144716942169733817542858,1595389806252153703421801825166832420255186735115381096,1829385139413300194538614126487837282893303071292695034086559266200627166533486284805140228461,11061866599845210613049181464015914949150157168,2572472061267224819775385577861973540814643793019880670828076163228013992183978806744814803340740187570768131569695697266,1039013191120396855941417600487186377755266136187210309677497279646393588294979942153415207283,362783067072755989247805748732443724079487148425000647877371332988873934809460,1069691426925276478632840243573,1747805223165612392653747998189517231204726,239227959216150793952679051553088815110496459603152773356002371381923769280737163284490615,30507200263227199137641373174114680,4575717769086439512511479327097,30830500683885788242436133569866106,329669314529125802308349581039601461627,2700650360008501615829978394264931558402428,38483200975586846454973174775286189426206889247087677821171969614759099963480782940215378097146540717127093037437,265863855058951685193079063626908182910,24957435293893151835254578263848416859286898459033123925297223160553681833969268127443872157743935624550969908288079070865791,4460688102808745235149596245723932246663080320,8511596061658291043882948491718792173113829911001049583995535421352782051480959961935389994166658,3046561925524066386139474885723683698643420222049941885412258686591025614498290993029032708433741381612302629337827486084,41657524977319447509379147341180510025884494834053,1484751216796856741835453534854254271639906204426709383,44045426392711580129991132783261232502108276646285542017536196606671605764236065783471329199486359981105356755671753401936264,13731926387110321368124134350590634615138937980970755172745,2933674095420884787413359423580460368193577272291875385426532540280173636863495132848400193048612385947951302387451381977995955775882,4599946617810722334605730861292124862968346490303260673737201969128819730072598068218556545318842561384437180826924788107,571203542524761869131430246480625746792355801678341033353308916703449687368147514129608505385459864676748,5890275649405028403685719489523029497636796834591018869694875185721967628278644715679159239964857852504418701,121319087723320984968784310167092935301088325773710,154207973622649109478481197839203608975,181244044937473800445988390233830422494896011618704,539746387423667312336533672536162762918607707192265370283100187025,72155448937819489043121246058665560454863361990708194425903527005330064048173779845808820383000927732879795431826,7226116457763929726604089275721537393599020791800030993665040542968211,1220808805828762807593482814318377910000590170513366097445070429245577781441082148927239924511481009711509,265862475864986437616253342092771207575,38332820851612460907926940588086449218014535163429121620515309487580107441247110832538354048557091913534055491992,25962752094399687247799226938993051,314022468416409279757737497297604191993975072058811364315261292656759167674419647552767663118031664501949553260472732,1113240908809296672658805355858519180411672327698365206047632968896781611750412436468454979216241957808549,11182284807229193206602809089266681353527592176349654559143,5890275649405028403685719489233996159306528405726253107331347965014390299136315269312358230838292998216853929,30830530399283614961624373072931242,960848545539514261242746006514462271679170319543806388,351589486519064218131366043956168501686,44542112788769039315264634093742519,135891462873206274092685573858064380715150936815105349466621272183387718319893195955221236838820227514,395289707478433732059082047945153712431424149092019941009476833520827476627680081593755433093086867309929972726081979,18724569265673699112750315814087748598442850570371305624712097957918180814416409872193740792670655,150110795337224425245091840142587141758359890425039562935242559927309075182270652013152583494604859844,2236825158256656307653961183765347019059841654910837091925777506219122404447053966268133976519,1676284294747831798349486414774604047138536843971570127,36349257348076330877596963707038160,1365025001596120947447919247642549149613326131570158034,395289707478433732059082047945153712431424149092019941009476833505857680731957978383327767642553859396167826095057378,395289707478433732059082047945153712431424149092019941009476833505857681044233746041819309690615896863370305041705447,48253138119925992682993414057019257291715448646367525064310965387989735483029350041743823896314489306745241971184,3238213283663329133028000136803374811812679851241780949019709236433225857727250958585322040068878825525176667320608729590,8511596061658291058710665974570741369568013282227241593894738640047036051943809517410778687318519,87771946927980011756505362529069128026165491427872376253177940320838437246411069827474709378479794684,13357214440811840084666310017794915421729812055101078494981678169463459550804020299142617525890482982554825636631186201670528618597558783]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 89051734881968552207731775032681267156432157583714092053030055656161184616569525840408200028029930021590771675549247076600144362071039518645737810831012320287605489674484200804101094688129717477428541267092413269874046759886873403330766030117533685294201330377765889805474342184841912613095134912607899426270772589679792737944922891574446767560157085898564216505699941885623420340116189542548893390227067187326623420802536719448220801083860289647793489751950164653635059728581641409927333897559588641693860395984501739594741994390717065657883300560061702690313134300611694039012643126950519363993213763906134559104405169212406278152605367797748873350034169315192126458753016624254530830255889273406621140403559553551038849201103698753570868841022169478126059217477989787574531440426426046391639364977447935878649881557010399014120322547889758840732546656779482555117695538684037701381602830834350877668396954155278747135796942722143175422203825854477779745123727855892855161600322667031630902121183671639151216638419249197668522138582260943974973525108985237794103395070770965634758975287598315801621693017771058518400373189987325677017415231266358557851894684720132399842321015104111484194823747821576350248489486821868599660231099302434827377501311323470426505523777031944260898335549417269082902754705633794408886007219680599555254280731382973204076541092950542445656261423936933975426411883449614698560319803262710176522861111712176620949989199544833587194239025865498402019005196254316011243679187666245715333049658672865960776269608871637739678302731112891641823989186004865635061307184461078089250862208608044718975791595943003045325756669679467824773871537606837573132892134056840603998398890788724121227852366259093305370154992305365507159406698143735350008004516917559040837304288205537096150336401918241358233184861013092631374258437509756512526030636492400326790079311830175650995288377560295817320697943303086040601899701497223839443500466106192097803980654347192062555703322847474221602927477531046508631436912817557063483455768599550078452134991569907731217012991078462103957931516968578543041037312717854821279428078627519721782288032644077836232182828297352529715418557428951452354136937134340295472474779493583195581457474006262069413267602735621890848865992017809215254261567904120772530742295555754579140817749092216291071023638891266076229371075041537418046375286281175347530824967910229336784841293756413269934598622682521460229093813065334435156224283055055954399589870284921680757701700770956494471310537657906618110917877080869448553386209817144574114057084484518473957580220076181419820060886935325182251673136142729422101208671445930914712136636444981784681637045315278041818590211122351837109664635663568057095469525680245773889319269107866492901091790866397790559061857303790474455588126208661554976345906688010727005557078318375901011163486607049182253943767565775547357549708822158266900681301258834800741675942271154551257584474831407391026830885612557590583542611700203166127742497307065057349)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10294460437132860206942522675111939408046748235714655309505112777772467730882321114022222385647586388331735762,13070103765463135331502226938910752933639117512372444572371,1211811276566027290166085942772786470130921719339941315360334615673029856956017984554371107970384860293851,220677891954481677030106738100497951463,2253121446067332196344108749272615414944099298586514307163652323422796202447719672358754495213,249914984625687902017081598984475880221,10714348990231935028870283511849267020382089769350728574290815636876803907981208364981213571689314,16588313339014437755454780750293998193541150239665593486060961973234080585669987262722841070971752,48253138119925992682993414055804896537039080699709465455258402529397885433987151770857394876325057067466157566851,1731607412549244862398280873222699125467531492264404647923266937092273650357431121598379109255,14318428742969336494004689828256427529660541839,36349257348076330841550545242237896,719027789234012256309291929838134296790347705777130506266033687108308479626391220211316394591788329970663,1256612733161757723413007957781071323834782019743336487436338573332257105243961237723643702901069185461233,222056717792738147419527235017769260895954473601268220298884663351773814450604798140991239768540265429170454531862881888410643455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1235017257839074996755298664121898291376128031444859445400557455510221836011371825426497808861473123970765290567839154540180166165841373910947497201608029285156941217799736326946878302433863791254664002070648198015459873734471627210750357417802846366910253412224403798337198505897140227209507115555085869423280049877066206033780995416733151957381610810255875064241560791812197792415880546487318574429453311052787401667775569328693913431762771837432066436822761067312429183946992010069671569849785759957256264698415604323601052381462300575914583650584772807502636119586149816620853175833087017786375401591521195335661653345103429526667227840436928418142640145771257035071710341078041089373472934536496253428888500703385182923753671578112188009751355448499812803123127527721360721129457840241254978677964370253357270165705460671212808237190854912590782100166952460648347394125444758407507193479503573163873445086978015996676735806192035789707294123957269924088296771605851023501123457503228933273515143206507819584564962788103918679340956024407399399640035322454876949882740006469843046895941873871348080097052701532574216495490186766808603202397572138592984483238462027740082236840113989878844266015634177210594538769048235970480117841624304569717931598755222130286699626424250731602141202557492053906196108977351577700122202665576768676280434960979517408687947480265060526386894431856962263837806778836262645356456038727856581767635931930870871630135434108318240331601655866033697187027952749170368796465609548044955524154628207454106122068774141398626094599021392096730389831492800304924758411790120870573834522096946590713646567470985438680758388217836222983200818214115053618820305654654929842357174784857249128826534957132098751803526189339092213211037184187116739570947229907206985348816129603236091839732796431038749674695706030186861906430372554084878404288668216156422317364783439523864280695702392214766942999852650044015009410606294160545665873119007908728813050303205332438250614183987755201618018381764744359260818815250126946147985063468750847870760540735024990661828693756892534180524304524162998786898437317942382939162490101415757734020663353798239846759158666058748363188593769301034267124839012204310629919980868749052365233555743174134802185363792834712557494659618501682319553166782552986904149231703821120995180025486958811532810359666891588650269370623698362425906501352383905754023427349031436498673577595958907241991332772233631215105977802252778251465662334649071570851476261743921658590582585530725721925791997573191733551222909038621095155754633702880346977593088832136870495174941032177111095942318124529616624847338905430499116134822954219383154529886116542046351937057585900892604434156656532513184259474266519558307997827359620464666456638901580100855015097924491758183603398608)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10714348990231935028870283511849258792256529715316452179343010293071098322069514098932093301140549,612010661875871681258391834969413735483707930745316736647234883748965515953097765554018541757233900546400656702942289,3238213283663329133028000136766703688329531413609721748783918681079907434592240574095915974223494164567929364189750078589,81324306081364728874615215641580520484669938366708137109544243736120428598822333941950766000476446107584674835652,149835186243697975110612166696726236554915836474891056413678716754668942070441473704509573246864174355,395289707478433732059282304903778804125068123839556430918047230442110414427519420728177639461410720847849614739615151,5890275649405028403688206227218259403971618340036974912478565112400127913487890630948110415492622902506925507,719027789234012256309656195123856567363677140519858402189042715711804173571362663930753341268842374082000,719027789234012256309595486720978931148866024246902039146688674307889728561503150876898660906525492620753,5890275649405028403685719489233996159306528405726855758143791993518165305762092219362763186503937067751419352,3179286331607538832597428121051,3179181154470288031154181680605,149277516277517168757240923236451631338475289737569072202443133571465443861792102887596756374387548162723057868314701008058370060202563068897461202060448976104131117841374463173034091189743103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1311922479880810082100639938603735081321012835946670963463427689139543966798103913991140754823032238304800286870501786225505348728481591862214298321525633475226570783997878104453848596897057042765233649881978281491493803243508726435938995067439997139892282112080908589613869341691446536260761291163544540942290127499880901619394301321041932938874226285071059785152556548589944255959935559214726928758108831328820010155232050150631939959529854411862098414888349322062514186268994904890503471558358624291261197324787339341809380357899744472005387964668244474880947340767341878145923474358090639795368302013628163674524649674674006269358778143464603569550940321391806547124100246567599000157979617335680108634819199759323826722363225578924512630737018084355114115364012689444823423785404527586041273025299385001137253941889254892099164107333136714569286857281143601338338147836100309908780346515190985621421744641210012093158587943001342217732270529228880271350308101660909494497009539516292543781290609187299367546271226472478112426305078644784739085825729429966499960459425538827609784388834533394149197644636228795572434511576974384942894057521518756085644020569668010243524913562003889945442901096157989697783053498034694309374846276180952893192392151020853570423466531735779708314258623012275533454479295728456430469133619303069017144309886705824939004788188886348953894922001821451879347064764721196390298125094701943726325348366330453479807612960487924780238281955906759991017327414438631645160987718022603216204144553371048627649198272955515422252351830524571516703716663789293814108040021148840035744088028295143741955631635343591857143101116061162786508679146999792801396885156100554670904805412818102634876381771903043725619256214084418188280716265109154945975019119923972467718225616095897767840819283813570289101336720501000952929059398637643688141156312054817662981132343677656693383054893954327208751250657570737880225898639428451360549002033062225201992556884993880035474935578239942206235553702196614174236857381716196860219202408430508151906720386618047870929761032401759640910990583751110250592681455825741013538227628311759371973021533817740490853337994741129546764301627691671943247442869193463135223589889835334379081156441314857377215727327308185808908307443552182123869378365996448442950955130080556202230788101938305827247596131835395034200506815524513188438780001857480054208315572572667768686378484573632542690099089286785707664121017893227177054650656645012172292096268725672783640740965201563892723649234901890757992373821113279462031927471124902841328705543494805943860058967569295643120756276001202887316404436643152048101319625179854670363865413725476962244595904600328944334878908756065167437429117361955168526303692059050696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1307903929471671756453892030255036473664127162514215353923707311165905553794072088022190501589,38483200975586846454973174774375667142641237319113789140514495152122729637971325439722708367650356949451857309398,4697656369090191217648092623825156489749551786683871575744576012729681707260095435075340721799672989571198679,38483200975586846454973174774375681967647162484252934464587169545696431976944049662516173044454159462579736522456,4035080688893186678783532846502465199257530440968636824297939760503305191308604130676286483757110238073835770920361373401,38483200975586846454973174774375630086458804286431655267559347410851093751265217169141265021548687292064908553947,4697656369090191217648092623825154679504305979680476897057330407813229834763625342448991941331519377701449436,4697656369090191217648092623825148347124425828760580686409942124587991752077493485075268824197112715089653469,4697656369090191217648092623825148346903516010960407328041586223570230255321556178832348582584730962570096350,69726994937104720352957793759289829958824495083250236920025544562732454484034381606212490943061405407,135618056532608397602153848749475923858263329538317485230355441683116268891732966421442510007872630496,9101173711791128519943355480641163025039064003482037045843329662495433383153446448803510892829622586698739425,492563560655906576999942974426570033934921334529002631404177141979895529669759312284190933796378751811118526409846498,571203542524761869131430246480624863368821766981618920498516390275009216275694093584263811002495869759203,571203542524761869131430246480624752940881863837155642748464748811784534408455521593944561981971637579492,573444380992454982623058181619281798119050725665324963145308363222712833358540124961297032655050184437477,571203542524761869131430246477006912719865024624292643203506030285813282694115582324820808084049837010663,571203542524761869131430246476102287022698491847545994883125656005709610938915265418262545708988015685352,571203542524761869131430246474292152150913143767586627004280505812205092339291904950585815193556506226409,571203542524761869131430246474292373060730943940944995360181523573701848276598147870827427575309025783530,571203542524761869131430246480624752940881863837155642748464748811784534408455521593944561981971637579499,4697656369090191217648092623825150157038387796308487287409465068720423759840155802192816259315246394079555308,4697656369090191217648092623825153774989036754696349171007966121235382138331087885686811567951744703460912877,69726994937104720352957793759841996626514407336884812056022793618559216838952435071197973984575598318,573444380992454982623058181619281466659986426381784007611691375859863516326668022036228663726713975451375,2662033695954489876922514044887500169951216285297373688537207434776861616207966302241151913529567364514848312584726375868355794022128,69726994937104720352957793759068866229358510210208321895752454939501922428416295611623046300064394993,38332820851612460907926940588086449218014535163429121620515294513764145438178943312185171847691357434968214187762,34401264526974473646414918148337397,571203542524761874104784264530978162922511640872836443684272730001814574500742258678735517110017554755322,38332820851612460907926940588086449218014535163429121620515309487580107348687647924945085357950480269917162680137,1340496505093023533834187161269586524240950656812870333933885558355575654590285475321124859854,116206206350159166773333054719293810598339761261509770676290550217791168781929298993504310233794097106,38332820851612460907926940588086449218014535203872333032311125959540022877195723697059547712257851908018040582101,402582038136814802204471256,34400779250852296318503270167588825,38332820851612460907926940588086449218014535163429121620515309487580598095767061955681808819776735343127237341148,38944762048520955777485351886041053,1959755441898707304059573565559344890055238414969477917719944078267864547466449771709321457634,5308116416365143767824230666990231595281133540,2776874275948733436689018589625110306500581,10544766659305177203909880124859981902607642170569716674535,360820133009093264424887359760476016657271002286371160207656522601853794690382979035664116893980669040475671259387590959270309864,44045426392711580129991132783261232502108276646285542017536196606671605773220282704900857737666724267542185451179527440019433,285804709201802601688288722337874259947,27748455837436639403337035805306861,1211811276566027290166085942772786470103955189248441547190701576421604576402728712208589667692943375871982,116211045712085205290701005642925651107032573444912349769523422846829266005165602078886598856808083440,9101173711791128519940868742864451678651702483604328732199551090128396507361100144316162637626887527368601588,17200721430230537551976871223209977,789908078227296758227923408223490565233135752061965480219889643519]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 86073543672904932554501954442987717464614952741774812771556330958620996041062425537498971746074245445903228211829912594442612826677544276580748399107497558994523728429266103851742549706661966660954393164972544920751980425375734669875413622237760053637991680685861187377248892430783030017401491653784173221292473406331439260797711660308496234546973531621481963619927567545848034143015092312728854670427817161863510957847728287319449189193774918762378335807618309898979508942778116073017711541256162207437469100664045686992309778069561073212768555101608698382522533683127295145258083880498630445171931330187303651711571002536648967162100452445055228068794415640896609123186217429809153939896440101142778288585248880854184200424228756752999436553741888842681041889547583765860528816928359751009904587295333218165494945394310488755284259916655105062290683596791979589437443531482109673215959602126795488492423913412023599914388161320297414720238195888198386290570209697701388693853555911764393946823298847074991003934255737026388859545441340784461865923476554978274588874612835376888278436916009344411303818930700834809003176470186108115747881655296296892166385918161675675588830090068429527950472936622869686323867037030992764973621112804979108204079857488499759330249586807602674548953377110124896507846548284873658566831494895426485192369640476476088299359116622774315352955457834385719347135563385154547826086116003388345306236416606214190589938533013320010491318885985834438654745838939124108823786012683175068172081527303036365603004147165749748481097877886506435276188817479062699320690441780795276918343848016254030413062722542494329664471851923012122137050710131989157639041317315596507800667793073121571317901875526143054728768828645182260686706076319088311618344039911575100955364593162511863572962580522382946145613527315939657023270360636215438751157758248252251573487881226819706631643332216113299903273850825555408668117802602709892660367344094611958111275933065890837699117432765156799336755268526488506946128540387738238180171909346226036600587077951661034900452512884628544367470523851792258069196931267173890143016492986996713948047260367224584493264099743269152272317252875689459035492119500018089575171300720062316317268977308235277850034744207379239649835761360289321186444144198840168862336122962586718332302585329766607416905790007973382916729329284910895495766915260728694578823868038599038596987364912417622620930956684899791265635359289617698351913955215468318322981371442146411036816181271662377831770216183568100041451529266469097362984005920200871339713771440631065153483242375404585915476227145185464894979552824362222509926439247512657617422515463935340876263545676617087695110632584374011717717732647371892683813265059215166722424172671183874690805716918382176428305003355415743532169940351026490750103368218719684772883244785044044126323722254697530159336313970036395874624041618090645250940018252519868618112233891721654001654315772723843581942191920906778156711677244)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [265862475864986437616181156932298911754,1039013191120396857752766842598967452339845371365630077379728837777502697433922535399035613608,17201464199093058415306137727840681,217345736814120181697747844839278692693383604086745075009371689508151012269690840630702508,74556815046992924835375968097412407514689729233095366539849290968761586787002770474180829057672392687928584810927,4679299420362849231924675364756646633058414936942031447816810240183162142939411254877269338083372400348606896,249914984595977341221806455760482972094,38332820851612460907926950535644047245772306113300876524811810887967378642002903443208956637018291176379764552143,4679299420362849231924677064873552691276311695341611887537716556237751444006662724868677355772711924528165370,198949451991889181825379876153733065383261333788749014938906421037749602916330863367467519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3384105976516960434826287011042917330516783746264248868066443005805298517193169935480483865613087422092186041995049803441909167747327132494415483343851255167125761898366343389165997102356072416060843815359917755308954574266964244364331775525350547198758713293056400507707030264717890962322683532628001320932599642723560894805694847096025922966749332236073811544149850571873084887784100445759299133726182909797263587691152934296091996245989323765234834011171516735494480399586965091432016843395612681061505518726271794397278281874695866504045279771499434771454481523804951343971565972498442334212810457852010099872927910603810596926117510467332376283997040732333908543483563952651703037080045097397030367527092165434828881658702447015005855865461574895190028921251970036867782638931240426561997107861980992633214896861002219524437946393250193711840554492288971282213061667076563584323654140695824952761538316841614650589705011906153031610941485676680342320822683419246790269160582891683640311586623023664547397239112020893607702477101883936899345329314252022121113786653611946139653963334968001219722275310331532562702707903244757805045323006668636548422408866539617577687308047307323028495505455121967570659588201712526750697856801336924291232279338586810825457993483245495516952911639491620860057070158836845807512890632604942523754709570470119650543958858693771861101490234420704822072963168173144991628878441399730453372138018135976208097371996097277734414580366845438794873438561934046453044438450825679186375435432264601167835237189912694848183787874248590004906699404723077417377957140788437631219770011012912991553108863467075757957716902541874995659281540011426917576398702647138097200702099718255432156690031384443471854907523640174568085577442587267220514101967658861957251971824521670642767896606271274521120158479129582538038302120278709401032850314696274681993511306469469421573236888913334766382634362620286985612704041668900963038634833349707698922930519814574429290613188674206856766907505753994732625581252382522995835206108725064267812021583971185269507820263746196814946269053779807180379252831592238158236678769461067333609421404264752628207080035522453532978801543453410447314383952511828824284675845271718506342129211207810499356191698083911008042588065288273368363181479821098262489153569663397724897549929507610756997376284747942262658802915784218065078358787534338325453976766684592686696411634711934727080668526778372412891590919630241880445838427051222306442784424438478537722955652626885313383914610620505364729487947578081360680970638549615535650086024761781129938003945304149065214886215073056543009199797614224080754030025814216097858223275821827741063816943290301688611955707822122197436117087723905224520575591938183765571150540787019342700763674934794653194021511124)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [9101173711791128519940868742916326534630020139154088533483443272846661460491307117005839635262432609447293558,249914984595977341221788373191983149691,69726994937104720352957793758185375274064983592872297822053607684151536136661506820843125217033302659,23139743209830981828049538326741799438775367611782808740373842704484265768679203818955512919897745527862490170152999503114885,38332820851612460907926940588086449218014535203872333032311125959540022877195724021617719081080443021683773780614,4679299420362849231924675364756646633058414941878946903358291743107912948876593414259460494172038148120490631,38332820851612460907926940588086449218014535163429121620515309487580598095767061955860080650570934580528933876360,4714342874379803979978128142985,38332820851612460907926940588086449218014535203872333032311125959540022877197053574171676572783440284163198005898,38332820851612460907926940588086449218014535163429121620515309487580598095767061955860099994417390361690528395915,38332820851612460907926940588086449218014535163429121620515309487580598079430849644254742288134534637918097617548,571203542524761869131430098236895340949513542107181573219825245645113987580493611324822342996426880037517,79967857157703836592412960034848103754720297840167416989289665798202858134290157955796310585070637546828913029774,9853441257835871975749217996316002393002992707009042889149901479251865781022836652166853594930947135578944143,9706657346412507399006125459016668828792012547702272897230695793531102716953173624450372407531899091639448208,9633265390700825110634579190367002046686522468048887901271092950670721184918342110592131813832375069669700241,9780049302124189687377671727666335610897502627355657893190298636391484248988005138308613001231423113609196178,9486481479277460533891486653067668482475542308742117909351887264949958120848679082875650626433327025730204307,9559873434989142822263032921717335264581032388395502905311490107810339652883510596733891220132851047699952276,9761701313196269115284785160503918915371130107442311644200399753133412829023073852555955657064063494328005269,4679299420362849231924675364756646633058414936942031447816810240183173037292551733500112767510600292377932438,4679299420362849231924675364756646633058414941878946903358291743107912948876106596810055893671236100618826391,38332820851612460907926940588086449218014535163429121620515303501635757597765631162688254204825410626589076599448,314022468416409279757737497297604191993975072058811364315663346013711441579117917914733658966398888548994662105461401,44293322381007923354598101023773521642043928402397147474767943197515781376819584681884081273372814859154327142848937630741146,69726994937104720352957775663683513299501164808005563137185698931288328552168453576817596630153933467,38332820851612460907926940588086449218014535163429121620515309487580598090322544085105258194528374777222256505500,69726994937104720352957775663683513299501164808005563137185698931288328522449429267553264909670265501,21073691125901105723599958653845287246353561930184971849487323215978218243242019914582783461269776048105584788936690243842718,11062503686205093260427672151650747020260323999,4679299420362849231924675364756646633058414941878946903358291743107912948876106596806426459755125017875165856,4679299420362849231924675364756646633058414941878946903358291743107912948876431115360084886481908173895742113,4679299420362849231924675364756646633058414941878946903358291743107912948876106626525452835180913574872724130,4679299420362849231924675364756646633058414941878946903358291743107912948876593414259460937128083097772995235,4679299420362849231924675364756646633058414936942031447816808412681661946644681642215735847133130255832822436,79516936981811260612658179760264551045464166790777019574113859940606793571619926807413379777170030736054344069797,2572472061267224819775385577861973540814643790305782696470620710850900986230970026531361517339082456538542656112166023846,4679299420362849231924675364756646633058414941878946903358291743107912948876350025344216969509043141081150119,38332820851612460907926940588086449218014535163429121620515309487580598090322544084946793404362741624218945958568,571203542524761869131430098236895340949513542107181573219825245645113987255935439956442473740530176078505,4679299420362849231924675364756646633058414941878946903358291743107912948876431115360086952643365010409632426,172635677703381858087730861292300593122128379332075289391000219199971982820444111774583798122416644418391021616302847204765315755,79967857157703836592412960034848103754720297840167416989289674777668917895357021649423092531483514668302244885164,2572472061267224819775385577861973540814643790305782696470620509762966094145620541514216326857705390028722241967862428333,8511596061658291058710665974570741369568013282227241593894738639073282290338064843904505014760110,2572472061267224819775385577861973540814643790305782696470621112609997834165420445571007925829056625483921131126887920303,38332820851612460907926940588086449218014535163429121620515306494425244842079215027257592382865790041992965763760,2867197714893189352240010159288568915065581211122391352253186384318325663180278829386749339565959633606550649855406944309263047176881,69726994937104720352957775663683513299501164808005563137185698931288328621493095481578929251114136242,358114513601182225026044851511286666039255038121566819510074772983419633406188370709033172244660876837737227641548953016011436723,38332820851612460907926940588086449218014535163429121620515309487580553494277994447157846714376869000619801817780,38332820851612460907926940588086449218014535163429121620515309487580553488832147023700510334992267707945075192501,314022468416409279757737497297604191993975072058811364315261415322259894225125330511117080284175310979200197526139574,1191613929833528944736912251038076039474014905693641558129931387428017406289179947718230077476688701272759,197990824462751131360841492918205294950133200638253579183146957341976050519572431320628203659248752474241702065372870889632647136605995381432,91052823015154529643064115869745560074195245574212194907816596230453366745210131646112486912338014907,314022468416409279757737497297604191993975072058811364316667682270412453037466378726997740065362197920110121744183996,44045426392711580129991132783261232502108276646285542017536196606671605797165890995564467393148865362984029744771030377935549,5376638963954050308836808201081693420667514239048528078312523999837842501613804041125591849670744306279613675277029323454,464243218322124070680570368124882038491492064626852245172291988590008423813169379339221981406195887708301980185244353,16054316580034210234856026648981303118412872263429962953405416963368360444253446011754692781552325,24487481507683044740558368620397815789009679142,13384332785133072631864060644830828021866221995921762702194187198947514784998668013859175814771504,2020950577922014871115577147705211693879427353149943583287623197171037351401026434721924952982,898207642148088606473405333289882986206228563603474960782568553582836395533906808607141863700385138586582,38332820851612460907926940588086449218014535163429121620515309487580107441247110589109824723479914657369731216344,7358117004477141864230136490310696092046273085184892742142609493704710178838447962972917028044110841023411186,60277694500676746151773278128625222386043069113834641343632256972428985812281778359362874958493312168621989016575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3804353566424574104717632368293307718280252632990886911215673977544712256151293019474391834577075254969352600317493662627829713191344277237578468674704444168609254545952558038207875676878306306953221232053416327638553089805725942529853891638974006516874819148180964291225670638166078077785797719512315947748710942315468683549764909249477996816166216683654454212267001262289942278116409279679287474296702671917706074233643312481423806050933175729121701097126860410455387627732776747184606993669630027379801038870948565763026649102710271293536753861147943023318666044864814168985344712190089922246041259791253272612098331590156330518374752963953085476357863847006126697041307202681725332292782326703040168452958023597538225094437288036317692526979985234869425981793238265942846251018984072489898528125514788740599516010578382781962496924135853693337567707769582133877831888474947207061618735220098521495986322806851198848992886532050538906275616415039845924188636276411282991602572437231809691686009967782875025901338269171949064375027621796490214914922453851866242980466629642592916137819587383663027354002763994709646396395968671250078112924126604929868908229887130030415955690058325776913971993023148482092986375193318127738681842431638793726203494061896893076244610863081445876086981673804750232113341019183349192248203961687556127653371335814333697992326781484124526316169767512806745837277276941806491189312630440176897448376243087686891582845181486685951808335577601024631547296070562175166854663143920664520803966275918202699227379238624459516195907475554548431759420306741218781708561870449895474005749820196163268096741493203344526459886927201286064784763235111752736939070573941054868436495718874809027530933882330725587214562235429532167277539654781690609697126689391021218132835344866372229502892720190367310936666431076964423810205968769877517016522344896014928216776814106246037029134914007208483541405944940156848703719748949452077319010215408808576195902283373543756239296464654193476270626836529988521597137863051517248618536171180042163305496713108847103513952840218329464653009468374044754884425569715088689841084077287996221684619683603264127487274889145876167317634763477697842674825959259544767743109098249179841576642769221307700854254012397261747635787882508834581526817833276815916078451696182719461508476562828498613634367993983685338948731540871429977783464740172447667636891052035320481317390534989837551650751837016906053252393025296115671908954042300548034026709747689392083719762304042091757309737938595463511363711307069016539955854890585311318339402706989818871905481424187721799822621524111384074592089198666067277862742408645824117999087219345858995169079099662249300154256605205738290402504705261920840953242076098606873513842686272256896331461691735417947847721151586014600478638039699331180155363807008983558594070341003367155140505450300163047972211799659428006933632571700083616124432809149526310339823638370134144818036292756482380390824433238105805373982677953209)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1633829685685189530256843340400536979432362105500765154025489783062606561756205961011534083113,38332820851612460907926940588086449218014535163429121620515309487580107348687647924945085357950606392696961610794,314022468416409279757737497297604191993975072058811364315261415322260259600534663236846631205383490049955111240840236,330047522103732358644610094,571203542524761869131430409520409527567930848145294346231278117369901761210411135569939225637874066109499,611520041609477654202534700388943473127238694472086987354623605401344353333612233306210400279116327793737,38332820851612460907926940588086449218014535163429121620515309487580107348689642172606766683191286490200249840714,74648442579281940210270349168572201309477379696299681073562451831218793131544462073512011750942291019,330042799737249488999396429,21073691125901105723599968224802823949869250411279639541346118313098236432634243824857788788063964501974167384816315078390873,529502791084902426875907528287263636282811745231683427158458636728885308948723468289393230889835913635286072187532385,74648475970377156679938074530177395573844743224033644378260381388336948631734056031666930972640457829,5009572180864840943227164265437994774040647449885633155816113850689811914718337122825349504359928096658404671,10293833308605050421763566712816155133768299634646307910849521563754224177032824957790050336809081420168410522,1113227785304947974587259083791683169626291858600463331946929206495690263550880308550541613794452224194000,9119562017218133807818826414421468527124614538777426819605775866336474997289174149334501558523898465775367668,516954557504360366051647811507489199087040424161870867282230647281719082335357610647827190373097143711958423169603649410198991256908457884854677405226782523825405933055]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2328773439094659246573051268574167872524517700872972341620862940597811346665043433046302529947537758476433620286373424124439583909383501034324744956648488706212491620301266050923502491072942952495578863831708040351161446225773323899123175885256094771055430965285049501153015900123035072448704859894163553466613701963696963959540659149331969267970022716623336708924624830385583472216101394897800579584361929603077299843734157295163073274375332978954547888307490664648374536871700050236865127506201033180784822854234502894807441809017470954978696689092675822223553973203967621799314646653372250352217547658100574098878214920738156877905615522408989387162755472040687795627695805151769702693507068852249535325816694493924258386775855149244764334171429867460141202352662841212462327369141802497773617584960682494234632513589137410038176180055632257742560601638696470806333099797413850761803916060387322356534505562285264404279729339669215913463421299656214216522162026087562152689220368639391818115505228180707543459031282328672803220925633754783129968017384582548157288818762719538078640847245174922552647061123759720718808803261106954052088135880544293918578975796377815566419688660229174119837683103291202212236789666742216824885625213726609923610423170576246677710057797501167627842607791184572853544045126319224906190017549816136995914977079173977431162555118562797618913013038000033712778022147103915815934443502403772890642057316172580420622805170385123473332737888136196646627040554384904157563888157590389474557527986524463131212074267271513668016589976820225385421040417318112362031735519465893139433831292970831999949927325834391008372720526626829524168043910221268804868535532699229132178976894012492321260178854648782227924761998569241060065183675108934993022869249619952233855948390083460972149727121892334490983167229856534368796884449204369241061041271896195774536539970953987991041576465307927980417147914022028168307453832967542441707461675849270820220905686059410736315439208332429991203845276040098061283619924017404706993388074150055737941422916885542203667530056555796268216490945110631871706204661269467349413983742109980972415493479297357201981568159124676621062549348240890928456525807071017970195563755421329615905543680203810710523866980231208605258228942638597581502925276027438138883938353700733649375345639072030203267747129329964492070691340685366156911590091399583377474723287970851108801026179470152911941572223539733702982030975091870608513820509890156615304299079633798100061602389331224605510071850185506217389541030282222197560485336141241741436372287738294992143406915402533798510434730971438654323263489374901717063203738319803881425222138520755334882511907616527074865612702738263333478787085842150193636956513315883955716119233599816900069667224527710976948535315924571041137651584778353822852455549)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4679299420362849231924675364756646633058414936942031447816810240183118572173233649195565178532285955933583102,571203542524761869131430098236895340949513542107181573219825245645119305222643493092406248740735571572481,1112348475743561092172121244167736170203186196722285473862637828027884949016791764228584355586,4679299420362849231924675364756646633058414941878946903358291743107912948876025467168011853073429228870022915,160032398925137357108904564894952915350925951825876807503754800482513376453301005976634944185911690934500221214055863736831070777869867267848,175401428183083482408301623105602656685133379581705,45191248932497076101248420163991357,7387815280415060154270841510026186832458262745965438868915103176963935,69726994937104720352957805518319263194399824734092491871446479576905400201683215421066278235262793698,42144900574278903508194739115832403891236730431419749195782808812625054592392073255428242956184843796424765478862768509663205,4679299420362849231924677368267348702758624772127698050962247582262885996130954300060916380975321221796313087]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 932175869555523077058219093690312758840399022048881246164989909052809337115529399660609949237479416713612527795422764013024587436886269843206539019893609499226507465343384130673731660004978594088696809234183615694482830060559878626703474922531485183895633792146655181070297786316109908228727780925744442683692454272740750830408413870381124446456854366479726714446401748343611392244360260649420096940537610165494069573579509725487715973786331913772573772920462976785878045099014966898624795773585445512180702180973324935671893820370738952718704686339424074981581928927751881450222713992098613010878301409323480637311021680414213754027329305036190514816072800425345966339982063358429875048998287237946047900968022086720910661045212023287613085139303648364531951623708228084849521342060592148559068379673206904639847441659330388562460465494757214424154553984001178761152484788828457236959806281159404562275796613707572577494575517991526621837821198211405252014325118834732057905847053609564743731821437275846724194062929632474831433381302505566669777221727700846064748871735576558596493505580016233348741781184331643534143392702689648120942914226373513981099266685360902221605759531539233856949668682419615925865594297809202800557969016133637177284809636548013892143562647670406370502543942750947224209124805929137562525544257003041416157585562656893448776621501487582055910940187923361436969820462829387228506328330598488401292204958772192465197674779977658649739805619223297383640216837762078148782461349537474171836069576546114085556569377275416996536852449848051550683723811110680079229974064362141045714246762891126984253726477839337459425607475967343564528482050969743060704183164212023587590476773272760115925832731064729757834314532561280317056731953886587500128127447123412238129448782579521005830712526779517281273215172546298531390302333800405811813893592989029225334553537969682639160616083253278487907836672725934629654415823994153917032211701981605098216327196775795915560214719860655583534239175655125027393727333889442898431990563863773654705689827438702476278542161444656149237864756000547299627879435215246894664155597330274618774841697394810047554936296440837418905596712481065245918161204296465454612160546921525028668381007949630110881176572528832535730873121235825817454287246719188648002886741688950952801152522069179407079170418964859655281895430962917238288755260648901350784815775080974424502980559315352672901988467020335576995581898513838813379712268581937913018753389792977325479131275034188534240127417300290075145863098543136472418800341674725702248758273334632690074486879654585069898080801454654152908817573777226347343937809366968316510367563088106660802120539257190106447106040072327680266703971758791701861505835137513863551267653029206611945268094593343876464417505613799573949128)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38332820851612460907926957995674755659210116349655997066556716702957217363475224883989039747175928328002746824704,4679299420362849231924677489684147229861114372334063063799634213262757680589607928165387920931280706745776129,38332820851612460907926957995674755659210116349655997468389307482320203135900682179017310165478276077520706189314,4679299420362849231924677489684155372044569030311434042044243561011518491762928072148067752422629582397618181,610794830774939998891646362422377554168471029799280384088105156869068593081950479858396579603886082048675770355791878,315254382392007446159140247759145617365139672975085500034515908543281907289764067465619256894876455237064712943417351,4679299420362849231924677489706391071128742246781084542220799556636639915580308896890121521730153098736941064,314022468416409279757737639900567598360249273136381927968228139827404690735234662808485741699610673905701106772719625,38332820851612460907926957997556730981701347826747166103584509920764119848712755064798049854938655742979563698186,4337686864567520680967434471863724993314020677236059887649257474469557498490501012927004214632416155249559525015584618507,38483200975586846454973174774861371424593648184548054823474426824007526044179641512605610317306301035676531013644,4679299420362849231924677428990577495915700703223573600043457263701308945308448129708447565583861662426970125,38332820851612460907926957995492534107022248938150770586819273017961674749916612444543393171285858402921057728526,4679299420362849231924675547015250480672179430812075011528293179008623281471162908499949796414449878797760527,1414231471746104181454691858000379316473804677191368986847519949570013982917366488668003113533226749588197720788409136079720687974416,571203542524761874104784264512882446285771949331197888929621012383537945299864480717511666781808817715217,74556815046992924835375968097412511250831968951835946999151124379528026804699293722543740588055539320403622213651,74556833403941652177341320157104599023672812444022278313611095137054691587873588043809766196783669021093958629396,4679299420362849231924675486306860263709284485433560612849651760226118616859885715030421913399340492119980053,32890106919376135022677561961376546904880299968951324349853626391918467096382873930403553962166848527251559164129859269146646,4679299420362849231924677489706391071680922405963866731324967625427309195226193610364321734040616694181902359,308697191981919742894818485991056238602470566810818855864747888522318305941818312197276619450486968963572533918730359806225397784,38332820851612460907926957995674755659210116349655997066532196774303363141741491331554634800238028502047809189913,38332820851612460907926957997192465739403650640969804454146986023443894904922540157442486131231985877077740075034,291097237868848164196230948401213979681118099092797912648425398022297805855527746293928042256352437432837864392796373811751663643,38332820851612460907926957498351534082571582814070872016692946170747066103538062938793995469767772404855674615836,37682762693105437365078947944881143483704669513795966470736424208780895862272076329263774575942088712712049819822420098398237,4679299420362849231924677489706391071680922405963866731318979122379131944706409164926110655301127014581385246,4287252296636135747575717300535534701530804415507553532259500128884352198174348520787484816785388593512127937704588589087,1674865130926675557043449898162111118866356498107391770335028172348439879648855457596684395430242555123459671285995283128697349060641,8511596061658291058710669618935456932910134855235899886651181588977709985555114544930339472652361,2991152096371856379651057465422,5295943655263834415410060726956599299594710933022614843536565894945947262328625555385878534795793456267991107970919413841,4679299420362849231924675364756646633058414936942031447816810240183178476493023638195346374263766523698067540,4679299420362849231924675364756646633058414936942031447816808412324817341737755536300291023207123242436376662,34401353679209041055179220847966295,571203542524761869131430098236895340949513542107181573219825245645113987255925536436128190698330983086190,2024940593141410858820384912575137586354244037084624914147628749338647771310766608598746380764,295158765741095451588319963180455841722606173048154146729393606484900666816844997424524641387939663066263772553411934631270726109,140914395382511031741242093691549923806,5060991475183430023127602641376,573444380992454982623361738484027844202088707274005482617642780596372719833094434044227388303427896457699,4842033775795345613051007520950848602861665669287969809147077824284779623459446263522283840861926562514033756885350201828,591068576146892775030640566522320386091511922520504127093149148472263137629305157064330414256764591504916459650136555,35038538817944442969298166931066354327717498399739424662377004741998504303563327809291570612198110775916135676240880868637165,42090562382727454293011416969829676177205289691374034114522471018269510547396185676383856041284367691284060682736,384494083804752775889725308421572706801975270549808253634769629990357646621170,1512255125796549281336301044023379092367832340007400169167380754131632119254006892974573062899318420851595602685748953544730233686292315974515199]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2498583136189773916603598306086341143717635790348074094318247104040066174239620345829266997347332740456941704085175113257414887517615792931272051683279433108935792470302048460187319550472023281456426015366111152258340375428860293576336098763654561230735466495130712678528371182726762656654292037729152691586883449654072481399030899223146670916452625155428354080351842373297553196904729483026917814842671102579575691758112616428969113503936640161679446150527326300556929623062565158754246209161832631949388499196399699458380378298251260145572293530515468119885282266414543670600013055011388886704549033549641725673687799603572676255455204404808316817248855445939868994967313277670971676660901303502633156437184962079338072152513952291109310870913029766235240847474597915107850072568373488237706604223437911478427871482829577107547550606185081742411756692089207933302784434846909856025393428476991132336016976997868510853163145238911776460660961448998602887001659247168411923462408520030942856528620818140221788607123395901174209491336364549249225828398464968654065551439110799501936868563531435810730601441064309673894937161874781212120657982121248302734554483589731923526700122786814109160240782715731283794042229314933194139765064250140854948669633204492740033350324070131448460425827097890297850106612779203996691346920283700983830339481002803679732153303863347681640492553270799151222913688201785517972972825112333105863516214098263701975275518673474305400583017465132148941019943711577576317562462178685862099349424915631332684539621861077821230490095112989379391320975822078448226626726447467710969058556210028227011864716162265442387732111734516428493297252519807270281707468415021904553319797934034064665200891577163003030519658840493081828433295917927436877701491039618317696424570201944664885163947817272300275979248308280050741393534479516535120399175116956489665158793810369173710759947540999166885270219368824184935102454975839699332590446354369071998506407796928242521448488240964496690320011164935198965147547567590424061299268354537058391728739697951023403684106737701624450928349673154796300104715936553475907385124401239901145665649715339372384154167661778296234841122141446405083774294321134202100947657092996516481320291756380412244387221378776870687813678713771732387294493942536784519884071096180199118022438886272489529347954123766218362773868939292685326172779495290114131256300856580701432822267858384324742346302884915735966600685942495019387757585329660978378127190700240937122969544156767168131561798704767520024173528259339995530996009697653540729491479621895994829814042585955812990303411021787784038992103247638521319205028527921460271789454274637161155300048492515088355094327293160605756889368763427224932692544514433211937719988389566139732184742794379157963334280984468704957393393589709702130855987261468754106211755318878694801817775704693673659444051746889124978038227167152361756327821010192589144814864563777261985362919730336179416629083052958919149816758215806250061530778)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [14185327923603413912762193784374804016152500509034668720177401265742455806997539960987297100446350,11062503680887856738926098464989455591891974801,21073691125901105907084341641434036928993535962997712180902661996099178135069373664242520330030630303597912626377002368219800,38332820851612460907926957996706820752046302546456408627892260955134169465906462625246480450963261624642581936799,1329339804986335204395109359733962755772158704414498197057467082187207454090023650630371230739234823436637988183451665572792699128552765708679852,1305170661712073913492553525966285904792961150241880750,38332820851612460907926959986849817424029975150767665631428201013649010295584020359910281174561177643918255307542,573444380992454982623726025956601509756050624252210235964535160366564655560149759618999953124874908711703,4697656369090191217653563847470091096137741048346530137150740188955930247901559713378899067277174210721594136,573444380992454982623604609150837401594758344548006526751535457134555189482341515864499267923186947308313,571203542524761873607764584985939885931321100858401116094003289062620720021742021163534150576087255595802,70000534789118039871045479992133496848001220061586066806981596555074344269334227975053332843845499675,63734730825571101321240870151540189735071107065960734906609103259905623743715381475452653169889616173036506037020,64636589534304980622736154116266483899579496081572580266297515257823995743297048108103847294580040395233354169117,70000534789118039871015837217288743901972785889423842702571159438999940284940126833547307082657676062,8511596061658291058710668183399206366824822938314171957664085699182941371659181584693032443296544,7780120749819315022366527535046305421212447029224123866591632866749849709765562108236520884275071430011501345,573444380992454982623179613275383338372526948767991958366714798585981971912106172256151922066980369185570,69726994937104720899348270035871020154287137973967753220961310146344604990897054366179542558815927075,8511596061658291095765949524860210671364100841044736946500033881444310560097290394885417919953700,70000534789118039871045484515483081203282406191783732899581645064587618492328016001282738860605946661,573444380992454982623725988901321051678132206886141880366551400482614711628253361413096810694481268554534,4697656369090191217650082038424759884324087831805848103973165074127972534543558025387812351679463782998981415,69726994937104720656514658507765300750929715066306948650949344162251045759403018063412866743940528936,573444380992454982623604572095556943611199740516965410434886250055173952908175123137488129176655943023401,4697656369090191217653563847470091095364745457505986992958047532380903397227035508495815773098971497656073002,8511596061658291125408724369181797553123862766554169115544835865070100643437782741213521343789867,573444380992454982623543863692675662613770849894476612677879392375563923484816534660251359661565155588908,69726994937104720899348270035871249313833808754406007890589549813205330906624645961045631939503045421,69726994937104720899348270035981434615862453419246811981250199043768485915879569280775902394591591214,70000534789118039870993605136155098312611458808382790623218070543052116385211283355700344450936060719,4679299420362849252296032931796653818302119290241023418879779209583511461163293232079583329441611357878336304,8511596061658291095765949524428851524689690604330064705107719790666116249336641235187760155966257,4697656369090191217648092623884426659145611476572337878850536736248294635457614498105192057571312048214752050,571203542524761871618168082494711589450559044277287075546129920757020010865803461041555670854064683465523,571203542524761869131430350242098831342320574677851310761842781489011849713933850427315832973686063872820,573444380992454982623301030081147446439459415137168428298379949013422730632184410531760603584805694716725,573444380992454982623301030081147446816905250495506670247886780108427789465124363390791152639709632641846,571203542524761870126198373266256288452419285942790765310472214405413669573696119677040576102145691073335,571203542524761869131430357645553549250262134349034492690758159351488172199398584006016521453885198547768,571203542524761869131430305770697570932606584589233208798575441086535041992425894329018885908803119856441,4679299420362849252296032931692917676062400549660564117046368443143493764640044869168052946294978882840935226,11988294965258456668492326804787427722917781567551018622124043909464254889971269936142437315272524981039822809365265695537201629619962571281638996814,314022468416409279757737635838431403431808223411913838858226136781987556471028905106470037481273340281871169686190958,38332820851612460907926954016906605772545905478082082168932043044897048763459424545980526138699019146834848365481,7890206442548370761810355310063415859604546319016542257258993250525740104960576680140865370029862700022086571,4679299420362849231924677004016919649968982602304941671012212285754045165242610011298759658707621399666736124,56520008011289885645188831186023145957885136544824753065202566199042370435540956929133792307005665125077929278463]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 117646491036499960450541450007280426702596004018484614914140316450593322276940197073225318892191937547101283353336868945958733931231682337332129466052812611367863778353327631930828728163498737160744751604319657266990904480458464138222114081924249039058323060612815111244289778385181906466226268919494249938905943984163263265827694601998424801416828512679988601591291269943440206098210882731688192698802842963196402586302935636871012509335102254527177699175654209197775002740773715458250027425166639927640436234751695686185916174466513452839890637231725957821233769974503510478838537299850259951782887879282805333055743502982343528305454510613932798263311088103396801030668652037930960290930338950470890207359368425459909429499468599632899920224564537792022480713171441649430029978125977399956958807783348154985806553230677623983069075539604664431486488395821724962217612933848063178253995423780839651766310244530300859835609179933787699362352847918847225455337030447715115038184275562916082073696897952678683136029810281208946621122250638771495113848297866992285461734826217812047412968298448284167659949074129652814491162540547410096294893131499020042638275094352035883159916656772574285463167432390686970496405338929309262314521824587857859975117401458531134782778624725737214779534785196259358663739260192105701869816548227794135310713909116439343113901483188153177562219829608853137612847222605377998664509031692369777324250962414711862449587297372047486755236767613652578274257243025842358698500364244624994620112900080036642963476279869625857258363197587972255423371074386711159317090204096460329908769698898419603226028197171000116093357749533537388397244787560122114134735616270599837666606405165280159711080257312398051702815406640234744245873862251327132712049986626827270698917160931358656778794670802550403178721600668265530739932819868105901463950126274232173197288591418592930289653393760379877451976545877006822096810064878817517100474452867386081767121216260193848270894692595826086489587047050537787203000583804546194958093759649260333998185703292178612008750719486154809892596308825495062585702522609670346660086157652508613034061909728611239969139045889583157170130695187268038579411973520238227157679084536952255720082918711262380956423648703202813397521202853475136821155117729874467733650830099747955739036685714510801567064008920397484867897281555633649974738915697412101580083810695592349402535254437962638524357892672062419692649801154859690753548361725958241886578321252424793005373552470176277249328904681259371071599481110424191188677964585753016897424080471525289630472558129475482285829237763433479436144063590700528371357180612612587697061338837329461812175759193726734383282926276897385412933510655739654853572170895475291706153628201382524918997320058518931109795132808201602218063891842156551013997143065131524865879895373063035831051171018694007959918232663821368214836871350367611832573736266167866975108084039812)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [38944762012251852897356971795594272,35038538817944442987650634528285647256542897242318319629515057719639672108227228609173617401423336143500055513897974990552121,4679299420362849231924677428990577495915700703223573698123171879118195880242657867328235317183165482177510458,8511596061658291058710668956367807641016011261499337108056738153671238747633061868212668921396360,36997413005813306931700097079229583,63734730825571101321261242999498505673484762937917879049885630965378017761576458910663915013940701812935575911570,314022468416409279757737578791477601271305831651632789868724323173859176108510656480500609739085001214956146232769791,38332820851612461108183899212692527530072422677049802006591416778242729558651664951071011854531545388940766854407,38332820851612461108183899213178291098481468015419306358870054332087194686992094054181618266353707443243219795232,21806581508387274277069676472433356986777328556895869235243227788249562978649461112858696333768982068889054836911724928076236011121786197,315254382392007446159540777930407493599568256519331081229392719505132281289599847753053625374971357006769419467210084,149552754455359748196721381893358271846,4697656369090191217653563665344882449202698978699767529532739368685436275350302665427247441221656966888275342,69726994937104720960056672917925107540413656863482308387566697905985312304305037251665263678699191751,4679299420362849272666392694941424139545288651455705624661661271401904625774200536894688290032554388404420066,4679299420362849272666392694941424139545288651455705624661661271401904625774200536894688290194683974989757938,39665930599476183161945893139803420369768287957659850095377609361604727344103647057743671469151902417648035023219466277338614,172635677703381858839301300239001998870130805496233141127740358065225133689810246278076234708314703530217242196072444728887590399]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1432050606962901491761574097373018980938895742917776119435225984247307971102507539822132175588971452797496753926787256099786486956668605627892493235096468203943683068220911624340375592022934301787324234824656818329544396970753269535763802313462994341395070607468674813179282525810895892093284876852453560268112152948489836640483579985438356864896897560280079973179099866629708768907920338420768554935817636225263324294621436051032272197463287582089411203138185669999855841259931834922619834615979523695987955614176878130642573190123725844936339153051229645099502429890015963900514773115553563163744198218676477585418014838752247832860095582390589250750902048290215745699861693593991504363226467318544236110335222050358577326784105540163612612504429086415874284313289648948662532048057139857195154740034927731808200387692961390323670797971103074799059606418530735333173901794678765369237433131854733408097000650224526050625717130239716081048325193271425045248989890963187188024345228552461309151115368801335912872460206459265022650861215612735501091535380641204887021775538711271260778840037583560702719032076868103920901992185000590469375699627909224096646325054617524053287040187892958496081827829725387281467230214762399432825907401717215079112261264339802535882998103899941316827331461990928477271356602653724146554984765983178854677227537934309371815480412399546811243752787550027562542591306613499653139713870247607406175868440041270858383934647103064822854271473984656638151977593784458061275158629763067948334072419933032317312905554662873352322103939304201626383490990064589232367697710654933193061074449486260393393287731815199438293878823139256138407853302832271065416283886410461762254882753454729316138048184588460790358934130451411010471342453139869816584644903597484823055723900749369050872997328413632982481550225428577594628894693284990606945140718149640358852403560923388035429578935133614009129228617733015266488479973596511649989297373658953779754865872958273407343249643948064495734436785341566587760657699061348397745594692778567975623228718896840435562755394253273419201618286218979553920522356497732679811751017627743783517195512083338928791284397322227662463522025450473350447340247551063108996393359863574964486033462230134262272502201290701848909194294636751780912537278637795391550387151718777730854092271160075794110331093268788816411512262680385988144924991749406337256508984046767521407009074526339820021520291037740517549381465222165430561291318573374755740150800775542615646927534213319710632190976118086964362947727089244586338735747523150721428451492119508949569109164524416178199394507203240442748577327618978259029162071178468739150039231166567319230792034354107079407874166721818380802219472150984279969087827764508686366809835460880972964729676914767633896315817023307084455997593944643674764458489079098385413108000933053221464597)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [172635677703381858087730935216455178524979587736250156541651217926530529362630809861498487738594520795662024839865153343075761768,1414231471746104181454691858000377402028665989561707792268811434719131948264285824356951534039108909236906252489095247416723945668203,4660468099328384254674424368421138484031958635376862364397113394447142580945646957189931322422694776964550105219953966828,573444380992454982623604572095553851386168882753370887318041149790322828601182921485632791841884753477369,4600154710257229003786629630338646319537580036445795640682792289552173375357335662016064848435728820997998511404729089812,1039013191120396857752766936988400472172314365524592429127025557777876907828346494380522192711,4679299420362849231924677064799452991943244920868874592263758213581083786284248546263631053182551273544728392,4679299420362849231924675364756646633058414941878946903358291743107912948875782038638687071080122434885631817,529502791084902426875907528303178101316605537867040247114482265218235293521019354955426128359194486506412590321745750,225988638144544712374158664538889273178,157799550364101252823799310079828920472610907309253097785870486201230751897135763522474074760000527768903507293590726285702624564896545029982,19535204946916181287708076769403432049673578103744727478485693418275558649084595456132195335194298209777859015110678533878655810271297375,56670314736587410971749312514758722252997498093912607631652959902068995404909263875602765598463144736192756563811,38332820851612460907926941086502555459826105161038162337866661423329240340176466694823677574347146204663689363312,25680894312502955261809,38332820851612460907926941583825732584063057810528353013692364631548066488299369689935969615887905831229975543674,571203542524761869131430298360003638645834294132647108838522340177632145431227865315581751794179984441287,4697656369090191217648092623884444752101199168617880931563976491507204961393249110891238863897838026345267199]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 39877167893589072426037817132332107205957239043399346371958468366526766302938511605249264287679318250436555358841211866693828211672608387063118881903448984498508765516901980619624103783484755675030954485987238524505563455152515037623663659169651644376499973673456609687088726455888765986284806159242361198401851017588423418226366842279508809722612297475755222611481362172793727502113474835642704664781546912815057555949462010069125561999390668287654648776445313216041004909112844725843211176334206176934918034224471517244095815555653164915846477168589139286495570729122658020177346589371982560809527848331322391715022477908162445975254498106290840661925884513556174263132309868666894513719358295831128042450029474435544513222838737522218821622904491255595666043649059263427979895564825424111304940959498722515496851234095768615348155782528765019640222832839099394997350298161416357205529406762519524792803088886945009085721735012493182973332707955113253849280750098366098927642376830137577439665204999688482998235052165221589026105756495236167481873116498150138553447859180615472722595894820369789268444985882374331862660097387090738986569321121395384481338764869000374258720039734747373696697804646476000877979317011486528687213311638195903414109969512397959230704932845013497418365341761595346306423534715085359974089505493224525464296518025074539633238314492465679325360286972332148365703593661672883729530513445005642501603039838024732825612545510081339528889973004716943799515475555888440959377918157913392697723028952321566079913873254533531381808454362282504765708250144344663555693227518579334715827529393615228280052064927953129512138870154123135090109641921901639526070939421249085390510544254826881575221798910396333890346228010398284493434431204966102460216058262629581672423294147721782805591170115399620118959715125166124120090710488372900893798463948750918376479346075720977848982001805941504607225532695230886733367812772528979907881128501018559929186586980198399291232317192005331925143901236271100814849528378255628334855463642685774310875784181442278864958410497985367738649806199064992626673123129972354149365032217274315066459769128126484297617701217299820566647070871417524568832381450803344289995697040996893391414845471790944311561760968632148602825755021802676907525841425690249362283094895457687656191433592909441139149624334468062392789045187906231680607423304932662567547262016828107115613990673197575166361166437464307439177198748184522252771835526422751169052358349539661729767706043961721465195393803381254612139219219463502953713158631849372217924594097116441789729549773983761704714214279200691835481690445193738354418887880201557633868340508002544681174772607477070798830212895027502514812489225279978720835905446141502481801540460918425067511800691303530874412297167794922040892561466501271048204978740)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [39665930599476183161934693868645680106840974439779278348512299727453650282843921007274752590777702270280668806126880600211566,8511596061658291058710665974570741369568013282227241593894738639073272386817750813083676432253123,69726994937104720352957793759068866206320843634263433239962784491141962177960372651335131076705239236,63734749182519828663226593567099334003335360486071760501145469881371774581570110749071043831515286154163014189261,8511596061658291058710666195669268924790496287596992197246557173227649869807033246285946004029756,38332820851612460907926954515383494535032922995787386544372173657769041020620306576143435429495441810676663828818,315254382392007446159307129902925277995263521597110471740397629210812011734944115033429553943366332889314911653577143,173312929573676829829374486472791931430095098626921319855980008611211007752764227767915659620189952494538782140916250147087827440,2074129566880072896822741540600318910763577060760503596742989448376907248411173706936440005947033383949944239064895392842433180058099,5986814225630110669682464321551307417623773166705218908602555227567565914139128208866424287768568786291661181450859806509787079944855723908415121181405335372278,390692875681669970381466437641617608371339576245434199303706363859090524785355752196406309689777567495165628194458919209330375835194155082480081873679397584102622347775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 57365624898387865788158812119678408681957494835074582988675677891016168275479390735939876423277303797554111391089709211896658796038636419746051320356094600748722947609223178185679391971430122813077951045680245062597683508670450494768682404042254610017139643010611318999939821151004064186665622193656308735280295890699048591510552782838650585789142392835545727446473949377499154500527432519695793343462064981035583184893502976894266867746154686180418176929073492499884615534308186106656168707977878064999826206807075360681407626457694300947629499811001129584671070856737491209413036905179164094770938188834103038002613568059646461483228489237434966939634836140980662577575620808307412192775932024506868651053860618374490634992827390046285269575512740832488004859565242406501419322982844561266251430720816941040208901596938181432209233605940136469226570592840717643515601284211014532372596479874007238541987731006097513048064008915529964734984122927375226708554507805753421665797750738206175090492409845038998229953115348092989143455095482115861460348600094329610798357575035851981751721216354725313784193023602555722680540555235309723203880399431095019888773889046707979470991079321889755919846040250794354627444809784322312846902660103190319243629099027963890578188250398274217368602423129216257047174457864833356225916061729305090425059650525533988141540850172291302214248020118529952475205786483593159833069411576419873383232595502147894764918924509787624455613330301140018225355005588476105279816496741388530480018696338969192217491781783668150857835986849897748023943703021601039091110214483553465932268372004484669415950926378643373837801930552758540168740685180875845820936533938167367601466547271272592144142921873516020314462654937724831601634478071106067644778683308439026251765725373806310436590550448001980423587924959417781762444072807781349260600299758146586857557410349028305904163291860438421189131219375057448784910111392012347875202372905771157250945019558396668195073628051906754458455289512855353027944682740707753702618012172535550856736965285545480851911815677483348295408488211670991422412533360783059962848682292243934334425195335633479294310046719873500844858034201832038567987859213368369601548108152665753776930594670620719606887127351505805307086726284008791534254277597376147214746900642002747908012007560414669998297091254001855908976666659647277067538548347860313549454015172965796092450795996641252380235898316927647834601243766234717730955906089332653729283723900655236863499755633022550023401568385684152031356439139718704256206652148769447635551805978054105412946818610664351180611563476061441093307659008946045453371556356792189913970891040714178722390426608178968607399946998973770138268220724378388225680104303185614313347337550954239547395995121222105570260)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1039013191120396857752766842598967452339845371365630077379728837777499070656463691511511499494,1414231471746104181454691215706526458856475683985805438736155256180819333658549470606832001292372949594052875611654352092595379880682,13630759780753479773091092093846253,13630809339459857418953168171156210,2572472061267224819775385577861973540814643790305782696470620509444195051581908953629908866656912519112112836197501485824,556476205024658351601314568145766665825288352236876722694918357816568107070693958294836554981933637186558243500491060532850553326541438578531737708242518792,314022468416409279757737497297604191993975072058811364316667682273413281274316055143799455951764421520972681526231817,315254382392007446159140247755663201124630090682495953397661879743643654902746294946630001898744922368749056146129755,8511596061658291058710666968664859765333640480289648772273407847751854762561733981405692467200886,315254382392007446159140247742732736232507526911039993753468383923045530836212975725779928623649157602071726126121874,38483200975586846454973174773707778361968631168893695912604598634851174391212208092684370312430748602324553417634,315254382392007446159140247742732736239922744082092270422011804317278815002123588466021448597179170585401910408365015,3515203827222148539640720020789748757581203155217077125901348822155710118503308788333116674668936553533487405118247655795991890005859761664617151812043542742015]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 16805265152655483237191258366144913528561457024226430799130974592919572949786396729995962737317934350467717460310122907316364128486828885558017997348542907436567406647838734158764946091507732301945413638842935180749634154120923068497713990406015932948068957846007894131689120062420371988182321131238154936181759121018052145076179404207733876501119925162366001219488456922242145570672153747542151811590041981571337953535225747816187966212769928548523424180624737746392126167721990806764296689764139879299546339405593851296598594074173353669515022237552044694206739743685792707121330339774313542499143953312322051192405664590441549508449365753370335275565722920900631187612859843271910293512031763763843512918884828599226374429024639651014333338007539670889160909082195427890902131528545201725595576422818742505612435955160629935353578525426324857180594395464117221656273061689414261836528956284857975360112310284911898764996478381693904106168151805391787628734368674982018538660654452550629552312090952029152380426490709595242976559000272606528918515695741394268972680695128393544644210652887893996383948317775915343991361290443710429372541720291654519246455032787466573224293965790227545785559523518762091792543554308674594635477860578858746193044881915079541305358649317722662845819006644175632714010303178247936584046631520994955279858289078081222775873709784720288898105256489120981333674675469753270561094285998190963492858933677810403951801258738348110789304364156456340323647754855866123032762558887703723236660602641797690030020287757212784743586435426942269481144731302956027406637746161121948518303519337635652948504780836652896149752841324563669805095452529070809310832090139406639944937641020780095706789390951656811319212937199017569764370994416807631895997884768676117185297145945856489431854366379050262955078445999770293142425506689963952613797043373247844896716430145037362461976615833979054541502230712744441827124621106067162675726632403555374442390874936505227013353697079205244030745073731275413729738145243924409035817435696703776751978427238150671189754447575454564766834653919814493521247130967095841933069168702732108303415003148603429724524433808874885836491334680639682637552868530721040641683538386716412700367884712271389646241376120378698063899875193897086244082021605828872128026388365833687761852535348458301127521296211934970334296945714512620081085061810148006907436103554720442903539470267921833744739563318791107708061128134315129492764507899918679280218432640257437970306861126858005965272910631172781547977554821554796313207314313942868150164232979235832074333177291773034509627618371311581143765394633985732017940557493767011504757656235568219129077354111459474868390485193744506505805847120384920507691140722510006232)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [315254382392007446159140247759144463779486836712142256711040775084106546900785565873680259472887652226776441666258023,1039013191120396857752766963948347139322954160191607516146656231415021330368918975484132443265,4679299420362849231924675425598450144649673686936354074470871280657534433010661192357368400723534179781952816,573444380992454982623058181610233663427505393251631462057520047883923173971536440365907573022559823840564,1039013191120396857752766869588533804295714878857054711577948873685015851476915291621496571287,57365709533497315882065932064852783510812001292996834674567723768413630347985683755128948717119089263633740937993094059724506164147259647622215224470846440976008632,38483200975586846454973174773222096313000764615325763142914604545486124603114863492429197817154896839732904445399,319035490701515104604555226214753650136,21156363473349222391292264514885713090570710963248692605735213416617860047425814409168997833207395036770066610767576657151474,2582563900555324998935676909504392502778365465226270510173168907732971365812328948220554605238579475994921461374408312314,28684021984329619700273413008163680068914146558927792194055223673590524824166130798971398830778696636268285226221410190750213915774062546827953036407841772011636223]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 56863876234103739350475673504934548569520522543324922640729322580932183962023259323020859425861101415712471626407485277762108598338975165094212990482729533331645868908562895635376667132825296340006090551689546659253642991138741133447357176302734100448066207767384588421798653392546828429150473658225756750252496043156973297070077912833796518076033437334930482968687921282193540086322602310847646097335720153332651583267430493904684648959245107825207997687706849113120163498428863706531090107840853010236003518025569265435106059402179354643947826683718989483965827482101611825511173369010784250291465095409139082538984399537478052144176588778301440931600987326321044217028845783606590798009873551869081489118188427527324411430258020746191732721093441154309864387749795598197232385472258735010953073272685269058060427075404987123109976379123589312065053915834021731283814798078448771731058525599637029688138776131038424529806736801694191132268844868529269780353474376989226917317850805696094047109005161860763734914982674462153837879686893440936501263524920573600530656893887108876517793809787062937674036464499887692656008667453382323530280125076367808024979697227234853045025138067419620020986209258909675541913980055302675934764851030380749091624868052591283253204668728328656772257715188354149417205405023014921809235525436033485099503928897764679087960252462455649599656667379664947723893152508251033039932827158144002893626308881856603833358905452405149177766204436183738470566116359732155563704141586732510134891458231438226881507481465747809981461906540534099053664404502738760796863070711907959291862273476126963862615781573841977235980894168009126325645774858543463303339244278605093297832533728273656389561721773318470089795188251225851870260702689869743676435078853737162588115099602547040744696696506208324788835415286543801465624314803852926120409408500376464665414177993365271758345701588768888413889914960854730425686446038277771975363362005601562388293306007395418009121276211900389648795431653064916584601493733948708713916532715219858712719511968654450904518233438264333552153583592094908630993760925376003141113754347653465070986681722870340957794277245533788784589620865372904640436274306524062190808425362014336442475581064538674798917484058163948029059663682828070502288490602869836617234058571286811622441600434707114621860444495250911039864688596928703857248363047820301581420270148549612207359943198937809591559852299407671519395425006889679966689079150356160400604780168014954203709730811772561402834613804739318558269117389759357756206812438650547024311822662567594638504733169676936188425078820605180610457155674312540510000459876058078296785271810360187264697143143266192737061596067112049228060545592653117703633722424302152170587704460049629765809637440405420771892)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [126832664931689069549898296215694269084453780684281015305142680392759346009922652449392190]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 63 s27 17920 (Replay.Compact.unpack 63 17920 433300602298569214212879317270892071361187772749546646754606907234880453491427048431681180822632205903393701524381509344566361136106422960585681147412007421029998957178035513761488992461119344952978715670918711349365855852244811114071866270317285604483321284792226577444089311627166856551973622678258812535247971326762472703928)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61970394219636518647310986460400113430292086181058592701116596836049013178376 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 17982
  rw [show get s28 17982 = 61970394219636518647310986460400113430292086181058592701116596836049013178376 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61970394219636518647310986460400113430292086181058592701116596836049013178376)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61970394219636518647310986460400113430292086181058592701116596836049013178376 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61970394219636518647310986460400113430292086181058592701116596836049013178376 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=52 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b26,b38,b49,b56,b60,b61,b62,b65,b72,b76,b77,b86,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = false := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b26 b38 b49 b56 b60 b61 b62 b65 b72 b76 b77 b86 b112 b113 b120 b124 b125 b127
