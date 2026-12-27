import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 653673445696395303623195672580))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535120011273) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 18143082831885) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 46731190509573)) (.fork (leaf 47832446984199) (.fork (leaf 688339999733990172990170652690) (leaf 65426780774423))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210967) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928))))) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4342049) (leaf 4374817)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528357404677)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358439) (leaf 31338833174565)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 96211495673871)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447)))) (.fork (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 34638441930775) (leaf 65425170178103)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558569) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 35738356228129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 59] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70922862583865) (leaf 70922862583841)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4342085))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 48934106505287))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 831958574674898568059919368208) (leaf 4391249)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 68727329235029) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593)))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342109) (leaf 4366867)) (.fork (leaf 124801482793059) (.fork (leaf 124802288115811) (leaf 124802288148579)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 56631493189671) (leaf 62129454243913))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (leaf 67627146567755) (.fork (leaf 68726792478765) (leaf 68727060930605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 70926084202601) (.fork (leaf 70926084202577) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4325757) (leaf 4235779))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70926889525313)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4538757)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 84122371432581)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 95118293049477))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 4571535) (leaf 79724190703633)) (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 134704470073493)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280507017) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571549) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 1025081454921766890906921844766) (leaf 4489631))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 100617059360903) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 102816082665643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 131404458745903))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 140203773124783) (leaf 4407727)))) (.fork (.fork (leaf 4506031) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766673))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4407731) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911309487) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200551768223) (leaf 1104300550529394713165380698174)) (.fork (leaf 141304358510783) (.fork (leaf 4407743) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 4407751) (leaf 4473287))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4587981))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 140203773386959) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 134705007206485) (.fork (leaf 1158785629363652716748094996564) (leaf 123709890961621)))) (.fork (.fork (leaf 4440533) (leaf 4587989)) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407767) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 136904298930329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 123709890928845) (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4424157) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 1208302022488926717672722595944)))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 131407411962059)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))) (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104933028021) (leaf 136905641205941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 4588021)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358985919) (leaf 140204578889951)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 4588031) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141303956250849))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 100615045177361) (leaf 137998441078801)))) (.fork (.fork (leaf 138000722780211) (leaf 118209781620791)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 1138755) (leaf 13690830859)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 26 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9866182672) (.fork (leaf 10939924496) (leaf 92368640737296))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 11274616867))))) :=
  ⟨⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) :=
  ⟨⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 11274838056))))) :=
  ⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 112162400469046)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 12885450816) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956)))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 136355548954736)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 3022859)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3580043) (leaf 3678347))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (leaf 20335165456) (.fork (leaf 21543125008) (leaf 22482649104))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22885302288) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 27448705040)))) (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30938365968))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3580051)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2482339))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3285027) (leaf 3285155))) (.fork (leaf 3350691) (.fork (leaf 3580067) (leaf 3596451))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22482845736)))) (.fork (.fork (leaf 23019716648) (.fork (leaf 24764547112) (leaf 25569853480))) (.fork (leaf 26912030760) (.fork (leaf 27448901672) (leaf 29327949864))))) :=
  ⟨⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 42 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 11 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133256232) (leaf 30938562600)) (.fork (leaf 31609651240) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 42 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 26912079918) (.fork (leaf 29327999022) (leaf 30133305390)))) (.fork (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 19932807220))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 24764645428) (leaf 26912129076)))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020))))) (.fork (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22482960438)) (.fork (leaf 24764661814) (.fork (leaf 26912145462) (leaf 30133370934)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938677302) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 23019913280) (leaf 24764743744))))) :=
  ⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155)))) (.fork (.fork (leaf 4186179) (leaf 18322391116)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 21543616588))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080487500) (leaf 22885793868)) (.fork (leaf 24764842060) (.fork (leaf 25570148428) (leaf 26912325708)))) (.fork (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 31609946188))))) :=
  ⟨⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 41 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34294300748) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22885810254))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 29328261198)))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 32281100372))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 22080569430)))) (.fork (.fork (leaf 24764923990) (.fork (leaf 26912407638) (leaf 30133633110))) (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 23020306544) (.fork (leaf 23959830640) (leaf 25570443376))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),⟨(endpointC h 55 0 49 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 30133846128)))) (.fork (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408))) (.fork (leaf 31610241136) (.fork (leaf 32281329776) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨(endpointC h 55 0 42 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891942512) (leaf 34294595696)) (.fork (leaf 18322751608) (.fork (leaf 19128057976) (leaf 19933364344)))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 23959896184) (leaf 24765202552))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 13 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 49 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570508920) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28925952120) (leaf 29328605304)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 31073435768))) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34294661240))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 38 1 (by decide))⟩⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 653673445696395303623195672580))))) (.fork (.fork (.fork (leaf 44535120011273) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 18143082831885) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 46731190509573)) (.fork (leaf 47832446984199) (.fork (leaf 688339999733990172990170652690) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4210967) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928))))) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4342049) (leaf 4374817)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4358439) (leaf 31338833174565)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 96211495673871)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447)))) (.fork (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 34638441930775) (leaf 65425170178103)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558569) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 35738356228129)))))) (.fork (.fork (.fork (.fork (leaf 70922862583865) (leaf 70922862583841)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4342085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 48934106505287))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 831958574674898568059919368208) (leaf 4391249)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 68727329235029) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))))) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593)))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (leaf 4342109) (leaf 4366867)) (.fork (leaf 124801482793059) (.fork (leaf 124802288115811) (leaf 124802288148579)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 56631493189671) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (leaf 67627146567755) (.fork (leaf 68726792478765) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 70926084202601) (.fork (leaf 70926084202577) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4325757) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70926889525313)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4538757)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 4571535) (leaf 79724190703633)) (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 134704470073493)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280507017) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4571549) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 1025081454921766890906921844766) (leaf 4489631))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 100617059360903) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 102816082665643)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 131404458745903))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 140203773124783) (leaf 4407727)))) (.fork (.fork (leaf 4506031) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4407731) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911309487) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1104300550529394713165380698174)) (.fork (leaf 141304358510783) (.fork (leaf 4407743) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 4407751) (leaf 4473287))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4587981))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 140203773386959) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 134705007206485) (.fork (leaf 1158785629363652716748094996564) (leaf 123709890961621)))) (.fork (.fork (leaf 4440533) (leaf 4587989)) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 4407767) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 136904298930329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 123709890928845) (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4424157) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 1208302022488926717672722595944)))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 131407411962059)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))) (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104933028021) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 4588021)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 1247920940039696207939779362936))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358985919) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 4588031) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141303956250849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 100615045177361) (leaf 137998441078801)))) (.fork (.fork (leaf 138000722780211) (leaf 118209781620791)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 1138755) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9866182672) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 12885450816) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956)))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 136355548954736)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))))) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 3022859)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3580043) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (leaf 20335165456) (.fork (leaf 21543125008) (leaf 22482649104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22885302288) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 27448705040)))) (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30938365968))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3580051)))))) (.fork (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2482339))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3285027) (leaf 3285155))) (.fork (leaf 3350691) (.fork (leaf 3580067) (leaf 3596451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168))))) (.fork (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22482845736)))) (.fork (.fork (leaf 23019716648) (.fork (leaf 24764547112) (leaf 25569853480))) (.fork (leaf 26912030760) (.fork (leaf 27448901672) (leaf 29327949864)))))) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30938562600)) (.fork (leaf 31609651240) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 26912079918) (.fork (leaf 29327999022) (leaf 30133305390)))) (.fork (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 19932807220))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 24764645428) (leaf 26912129076)))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020))))) (.fork (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22482960438)) (.fork (leaf 24764661814) (.fork (leaf 26912145462) (leaf 30133370934)))))) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 23019913280) (leaf 24764743744))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))))) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155)))) (.fork (.fork (leaf 4186179) (leaf 18322391116)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 22080487500) (leaf 22885793868)) (.fork (leaf 24764842060) (.fork (leaf 25570148428) (leaf 26912325708)))) (.fork (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 31609946188)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34294300748) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22885810254))))) (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 29328261198)))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 32281100372))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 22080569430)))) (.fork (.fork (leaf 24764923990) (.fork (leaf 26912407638) (leaf 30133633110))) (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33354858582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 23020306544) (.fork (leaf 23959830640) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 30133846128)))) (.fork (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408))) (.fork (leaf 31610241136) (.fork (leaf 32281329776) (leaf 33355071600)))))) (.fork (.fork (.fork (.fork (leaf 33891942512) (leaf 34294595696)) (.fork (leaf 18322751608) (.fork (leaf 19128057976) (leaf 19933364344)))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 23959896184) (leaf 24765202552))))) (.fork (.fork (.fork (leaf 25570508920) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28925952120) (leaf 29328605304)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 31073435768))) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34294661240))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,290172304045878823540396034,29856974738307892275596510602104836,2795589178279578608743152335584827031729545696354209435686,43567507215594198805125342282715176,319035490642062546810317962949732339754,42512821916204311943080085215842347,180786690887057399296261342489443831854,180786690887057399296261375476134842419,4536095224758256227553485590580,32886730854116157514563312765433374896712696565816,29856974738307891843248747082846268,1644360053834124851059899494347431228936257,43567269502090665129625028923592772,252573765581478272060221599536183152710,196739373710084838569004015051107209291,3169205089899514502266808701004,139864739917,145237708878,3644650234838908657026756776017,3644650234838908665822849798227,147387617364,129130860630,42269670743487100654289191162679384,29856974738307892383682901658996825,133428187229,146311647326,117319700575,146312695904,139864215649,3644632100508856551023087980644,2206991148294064896001969964121238533673771585601999573098,39674790119581311752153971198857326,3169281252668872079474821173361,196739374274607258476056057037340282996,3624840776063483376198047174775,1644360053834124851057981014944967000494200,196739374185455023761037313553412001922,2177964678688214697677821434983189379027092,43162096766047774152942870219264169,271180036964453118732863071963556090026,43242750948432238402841872903016625,271180037251692689122488069898568995136,201928716292707995510383608040661964598666978935059013929161553476797180768943821715870017,215853767038173765905436267528324111369621186876978427643510107213464195621021628018463042,231768110603286941988507080886162466278726190237578176770938067927196180751601295722025285,37889938074459964754846613085688136,1644360053834124907879560590187592115753291,265862395022569459364472591800288678220,334986226650931677965451236856615932237,329669314667782341886507307093751009616,32454242362093741088905258800255315,2911758290802637286683556647252,2341300877963929563555027474510490168103253,271180767438245461506337321580575330647,289791500535351403257753963260164870489,69726694506885316142734592109495530162684787088102659064016864682942247898931738553371603303605735771,4912455596463784758257670164829,319035409512424133531801831671721890143,148459852128,37321971159045143031472553543995746,36348465030176330186136438178845028,38701234458606031571804503137128806,8511490120864970974319640964144869127309672528700859469519595468491436666030717186170915874673000,40891863459700451058728490971697514,289791500822561956476607493682885169515,27586176758401615272575240493470061,319035490404374432932769850692023095662,149533593967,36348603640774365979220955191316849,34887794776707811614253449079099763,7405832655303098032860190200639126858159774909499028279669,41657524977320113908159717963498964063937754141049,3961659608259324773984574607740,42594189297145527381072347183255934,35374632025900666463176820036080000,212692057483966287548203083734434746754,11770942691551156265013402512615905191588505403563188818308,4575714140242945341170752360837,4912455596463820795857493037446,329669314529129430118844100839923421576,212692057454238801643915383324452229514,33816470335762656856443373190571035366057435882897150662029532693598639747884766728587,44542568424457712653901311507501453,41945152189828673927506035142103438,334986226591504507170974256626002563471,24016036850396227171037260188619153,191421813670335937805101588467052712339,30830530399281991810323858977591702,3268289863133308068728265838999,4912454387537965143628763894170,33330803112706224588713507713865155639396834173134115781716579591163913676583464604061,305741993383089884747231710163694391711,305741587804222453912633502745214980513,3941850149484205748954369036706,4476666848432088471460024291747,24502874109260193320881697697501605,148460835238,24502874146735860711267074377716135,200734117808355358642840545602935656873,904041075565377960457624274094220849208906528489476523,40242836263157024156072184019194286,1481004570367263352856031381048371540398512,8511502346563184491127967887151151831885135912056666840387387849564096256617592624422837472203188,29775706427637671673137684370493877,180786690877146625427060612515202601398,69726127021236978061097998123183669772651639894031052007153419407646197774505994547322669833996669370,33087969501180658900693624616549457383746579109948013845641679224356965442458634424764,32453915510862602248077773164024254,42837340469862738669863241236419011,42999599746691952033254819246707140,43486615319706200879726026239840709,33877178738644710889909606375159270331890011096617530022068651831402980506797429494216,33391511515588278622179740898453390605229409386854495141755698728968254435496127369673,33270094709826821001092324170314162281244304751109151925759036637769987719196622721482,33512928321355037134957256908667102144574605605990669365915513188987350754847273783755,33877178738647361335754656016196511939570056888312945526150228015813395308323250377164,33634345127119145201889723277843572076239756033431428085993751464596032272672599314893,44623698062872319335597100512645582,45110475893359959425771834543509967,45434994447018386152554990564086224,138791064017,138792374738,138790015443,138790277588,138790801877,138791981526,138792112599,138793161176,41944676733798531495709248820711897,41944914447302065171209562179834330,139867361755,139863429596,139866051037,139866575326,42269195287456958222492404841288159,145238495712,145237447137,145239020002,145240330723,145236398564,145236660709,145236922854,145237840359,145237971432,145238233577,145238626794,145238757867,145238888940,32845135889649792320983642237159275912736232463371080901403626488729187605282162479597,32845135889652442766828691878196517520416278255066496405485202673139602406807983362542,146310861295,146311385584,146312434161,33087969501178008454848574975512215776066533318252598341560103039946550640932813541874,44218049870799285927118155486925299,140937171444,140938351093,140939399670,42593713841115384949275560861864439,142012092920,142014452217,143086883322,143085048315,143084655100,143084720637,143085572606,143086752255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 30206632325375135917924965163346278361507202786805011073296581523726970506441139565174957254105979940116396806024140564096561821870544059736366984349399069294147647477373133033783106492925722312885758124790277324695224847092280077546812956212232883301342116036807341149192597481791044625564786893221290839259358746477078708202141267454820429175189697114317199743822246669457948042681067057073945822068192295342635435766418199977566264710703341273597262652205255461198875218981968838647548380192180154170237998847339708026359934538523513129376866881290222457166307911177966911994258047475705813814129635811231673673588079324771564753262534677207190389921512201552476524119233781798985219045912366007055995645534816254993525094342963014419820710897193490465678939118985542749628443884743419869210237609305586159603502020428128648150675818339387021513846935086496792373443597321546489309966567799498863573927133283092394495581235850045045800632092992883731678291403186945252794036185018435681651327195978798260833192850782435045763684663144173362353177387843616079014572336497357489514568138160662614386636760921209912181191200857838211118792367502426607156613529989702609434451676005074763176897094995546387743952463020168795657699614443168599884206823654182547861434094888876357062490839214573951383453792970888722376936799737317198326101411577156118281470482313868514066683154100026392375647274898734144669003610317758295133327342936011318215622346410843623906624842280131742961800248998336022135155206695710218448063642381429619642434099236791011112409779046109640110955857098372671236396564379770970414843788089798488748190743462870814885275911719627999923224229285757866691358660678902773114588396571140497759348468823342405001886397638075474623528019401468123480100357324106489590271128649705900218658952709235104058938439671902528717227156124087150104654837626391326207477455037352227110465415444909848023068399375788309955423955992064925367392992160862498384774697780314509621733690407626306665703541267759769317583741085254783185915193636437266396870758094635238171887902645188088906342685907740697032706512703955976562427486718482167933231271279686681189569329733311379591458261474141383275687417214025305958535780084433851564086548852883022855083851062509925352844890261604918315260390625242411062160451042548147211688915226237314857374703103661678848950697515225169341260362697189530371881921576804039953348468049145644175016533696686083847333369067376608841886996557961303231281905108579254122709708178240208612918422521119680868378636060562659022845560750262158203586392569334966549751958466839768421575778876517772321165962380819773475438423600631407666666800261133674273295141652861497246586945385347094150390424669749212012235149534777521073565482651403273061114916682298873047091438526603852126550610089741701063028883766018426979736996645464250616210798810065000639297271950397124960045012082812823244715368010035324320868364287307545627553594831138631388216322207131758261121282653289683733941745837559321253031814180670934107170929116048523736681372907169992540305659658293504099237341583055392588852858611609423072074191418760299660196624355933572749014111860749518322358449607933604497808411127446910579923493924116514986495438939607589851917841172727564450956274242755600429887632186334565559281672813309658779947995611185559414351949520244120966762433360408717202592805039507325856241551345142333669357429693455544537936532363112364007662895176990033326367369196193510962336699486226203200530406709002285308836548071270363287867152475623101189211254899006264785087695093218398270226371167341502333666725713508875937499921745316806)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [143087276544,143087538689,43242988661935772078342186262139394,144159773187,144158790148,144159314438,144159576583,147385979400,147384472073,147385389578,147385913867,147387486732,147386372621,147387093518,148457951759,148461097488,148458934801,148459983378,148457886227,33573636724234440722578440452218095502727135028015633221873056142381276712234115666452,44867086978116139380684467528077845,149531955734,149531693591,149534315032,149533659674,149533725211,33816470335765307302288422831608276973737481674592566166111108878009054549410587611676,150607008286,150605697567,150606615072,150605435425,150605369890,34059303947290872990308305928923975229387736737778668102186009244816002783535417791012,34059303947293523436153355569961216837067782529474083606267585429226417585061238673957,42269848960903835281478738002481702,42594367514562262008261894023057959,43243404621879115461828206064210472,43567923175537542188611362084786729,43243424431337890851080237217976874,42270086674409139736314939791774251,164836928889455914626799908256729141804,42269611266746657269405941041074733,43487744333112172858460556668047918,42270799756893072633023721590886959,164842770223450787612399675505003074096,159525858200692207160373819950410895921,45191149885203199064922868645237298,43893095480028267547037878207058483,44461220852975272587126889360790068,44217831937731452542039522345357877,45515906152365159449172146427662902,44461240662433752828473741698601527,44217990394058842542234905365320248,23366871025121762210432779341533753,40242836246231619887554211526119994,24649501500574706483201124028401118725423215202033571036274603695898093355583962616379,37159692081219635016118158491750973,30830976061325863755319075576123967,37322020676646271670718814619046464,32291636424574613711617968346075713,3169281252668908119266956415554,2852329912262680086762054226500,2852329916837526664636671988293,4437086614293784211702045217350,4437086614293820249297304687175,4417202202117578852661522797128,4952064843050818288247934423625,3763492480381300689683561189962,2614577723545570838075144278603,3644650234838872628229737812556,3624840776211147409582806471245,3624840776211147409582807519822,2674044787859293618926168248911,4912455596463784758257938600529,3941811461496542637806823084626,3941850147122770305940413682259,3307908780684068547398021354068,3307889435804919377075756274261,3307908778618033211142551573078,3307908780684086572792720855639,4952064842608042356492755145304,3248480404358026903089242706521,3248480404358026903088705835610,3327718239459457803828832244315,3446541139975180761164048896604,3882421773157893877671758271069,5051104882929962842485103202910,4575714142308998702820923478624,215350837716757361802056450171237143137,4575714142308998702820921643618,4575714142308998702819847901795,4912455596463820795851050586725,4912437462133768681051288769126,4714380351523042100809141457512,4833217761362263787724288037481,4833208089955706870690890388074,2753282622960706514065220506219,4437086614293820240499064181356,3169281252668908119269104423535,3644650234838908665829293298288,3644650234838908665829292249713,3307908780684086572791647113842,3248480404358026903089244672628,3248461060364195340917863092853,3248480403177309174984658391670,3248480404357900795702069695095,4496476307207441694694159094392,40242836263157023597555461481075322,4437085405367964597072870511227,25962722369331634563314672255537788,8511502347558620262116046616531139689158242875315138363209329172256317556397022001317400609034878,8511490114897092048473876724021444064044389635500375812371209939533631729892593514801937575776895,1436882652777240755006518851497363932151191849497137792,26611551472501989515868194491077250,2341300877963929563555027906856054395671171,354244615838900883189965544579389297285,5620457541502900817219817707998975871757128327,24710209903454551836508395502335790491171153824840246656161662022947525910985351893640,196739374185475575647508677245140505227,34238985495089327314007140776120972,47488005385650867809738783000436189590894863530493219662232857285398631062,30830976061325863755319075576910489,305740289611161948329642283204863234715,33270094733347861947765134040883848433311912145368626622349378443523580705486028935841,305740289611161949215212099532488086179,372203474579307724337596985681841820325,3479275619725248328983523385117586881175982759,244591987919657472651178308204752179880,319035490404367179230296328083927470762,38944762012251852807179409755640491,319035490404372015524014729752478749356,329669314667782341296265610299314705069,3961659608259324773984574411438,36348613619248818930129712503493297,25962752094399687139712835882324659,41378641290187205579067107781087926,3763633938869511260075741549242,1436853423636632838569864403081850229240200482384646843,41378641290188386404907991969534653,41378651200962255605644567039120062,41378641290188386404914592797889215,319035490701512684686700505707836347073,41378651200962255605644569186603715,41378651200962698327502338215842500,334986226650931676194744017943636218566,319035490701512684686790593093546545864,3763633925145079588652616389321,2945653665003042088581688901435088437088970,200727544564406592507241439458740343501,196739374185465904093413845215984358094,1679317275217739804563269728059338550342509913076863701,10544832519685995402349798394182754131959970044217669391062,26611551471292768548348385963545303,2744207168724471926019010336589917078688473,334986226650931677965469251263178478298,41378651200962255605644562474701531,37159860451945310204367207345001182,33512928321355368674922788757486635675458823767714120175127575799581791549212439876320,369546073282943220349425811689477051106,334986145461851586930250754379193520868,10544832519685995402344480995411874415589267173789083833061,6794696478645310356574207047788900400188861765900271664891568016200422,32453905642403350847595833979310826,27748455804794756830026510030836461,751327671079381300143742187551609514912241527158018798,180786690887019922300633359198328099568,196739373710084838716505899046529110770,36348613619248819020188510105637620,269408099156990343750078204944663368059641247310123768,319035490701483669729178006070387282681,4575714142308980684023291908859,25962722369331634437194090674426622,7405904491031576252064866961809039751220057046279606506239,265862395022569459364706778965074809602,341258444614200906683808091031364788934652587824747268,24016036887872780005138174390309638,168821191800840131848027118312841203506587338117897,36348603708474949747400941826478858,29856826164950110480508988338770701,319035490701483669729033888670671704846,319035490701483669729015869874115711759,41378641290188386170687825192129296,16414992826172372786782687032019830715854656276,2901980534962489597410538748409165874565917,40242836246231619437187652528804639,14274088619341188512830270403691151051837149989,36348613619257083251618719209001767,886073374391403111043590286479992213703827217709568808,32291636424574613711635562948039466,180786690877146625427060665297129739052,334986226591506925170187436274468262701,4912455596463820727671933408048,265862475864986437616253205729169937202,196739374185465904093431864012539433780,36348613611995263976402144514282294,200727545010072261828227523482348884792,3248480403915305045320213467962,334986226650931673833344533357150343995,14274088619341189057571037272107088029225882432,334986226591469448026535107444248154945,14274088619341189057533560571699034524809990982,40242836246230734317731287641002824,348928272010818129802198241841128772426,44136801381671342480893399403696971,40242836263157024156074383580238668,319035490404367178935148418506528133965,341258444614200919313745958197302217302307576102359888,334986226591506929154738201590283113297,334986226591503298392206174830169166674,334985658654310537019091836544430642003,3248480404358008888690196353877,88431287059663199562113333663126607758584455467862,69726127070132307909463392603091610066453745949581584878999765199195960269280937821623862593810338650,4437086614293658086717048525661,181454388682749623236625799429826548577,2814859607345103689718300023759741516878690,1611692281590009235987237189431478521697123,397739251164516792961962857,2814859607507293618933214021940750292456298,7258713083014374285669091626844095006031152935416199943019,446096283949101959950209904,271182714529760371142984030935738749810,26611551472501694385977413647635316,289791500535351403848500148974770361206,13630809339457348391521168549581689,11683460271360928952060639893885820,196739374185475574466917056527728808830,9024219817992745001124991616551930683035602480209349612415,1768274060123221135123312484497811467216776274231017856808776686676806146977681426742214660992,32846217878073819984697671506481214342866131225842365052893714888873389409435162252163,138253991962742876746046859520825103237,33330803112706224588713507713865155641954640471647373487233237411233558742414851314567,1238728951016804078523314180234523063276152186787188284717071547035987403811837206653159941191105226740617,32845135889649792320983642237159275915294038761884338606920284308798832671113549190027,19148843016445345784024781799429006,4575734691981878789866722366352,34887794758573481057614517123650449,41378651200962255605622572242146194,571196432958470899479685731856287758465303892781747699722723317648020154473224940105266600859208027739027,265862476172049973448723401007897777044,41378651200962698327495732555649942,343612739221663057438500444930000098200,137187070874,334986226591506924726925142144591860635,271182714559505990934475874395163988893,10794867515916378994874088363897275330103153566,354245183993966258135752028319805182880,289791500535351403848500148974770361250,2814898825899734948486219871193763530478499,334986226591504507170451836862151267236,26449272401930184010181749831209893,33573636724234440722578440452218095505284941326528890927389713962450921778065502376871,34888101785837554388561591849423784,289791500574969112473386972039515607979,289791500574969112473386983034631885740,446104400660633770826765229,59463377576053754148239326183505758960565624439221719981626288,449627133650174958236059259014682246544515911274460318558171480998513010807731,3971604240612295381216374363061,34238985495088146722386423364817846,14274088619341188819839400146465459226819957688,36348603640774365979214356245156794,40242836255903469112283620210807740,3307889435804919377075757355966,285803329829580036330057194135986017216,29856826164950110480566163481203650,4437085413632196007489959269315,7405832655303098032862185503273322958962461807224272720836,29856945013239396436858044321010629,200727545634048443732645679314963469255,200727463880430218673145489740817437641,3644650234838908665820970750923,36348613544293647100473241506714572,334986226591506925170187458264700818381,2989209807968922211905000851186354768155598,571203542324468270219810457925370603687943813069360180484665052410392463900252519180807250647663527072719,29856945013238510993142506262533072,40242836263157024156074392170271697,904032306555553959089378854991524403604803207920096214,329669314667782341296247521126498341848,1644360053833817841928238240636792017687513,7405904491031576252048251611940966137172410672213540475867,196739780467530425495439910442933425117,372203474579310141894088338353777873887,329669314529129430118826156826532680672,196739374185465904240951760211743478753,35374384433056663080494796507845602,29856974738307892383735682780533732,1377018814961397298710094143134070100016189727008232423,265862475865004573717246933364547752936,27098388727737259745465289083917290,3644650234838872628229469377516,29856974723800044570455812294874093,289791500624483086086589599843102626799,92410168387665774227122023504932788791712350715015085452301296,40242836263157024156127160138372082,86379590011949863611299119581863648680656524986784803683832821,25963197680277837977869680838185975,334986226650931677965451300636611843065,40242836263157024156133766066607098,37484418648699361344060452782937084,28292005688878021485959214633933087933679199840932879111885871628808808856140433331197,329669314667782341296247591502758712318,25962742190879372928743624695649279]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 207599500382153365574980917345708939750952664277869057476681977408012406113386127040372332220563720341466152469827042480520732161297039585081865041023822887070427764264505618662037106621110218474608413018707291971993033868355620338752559654839315390177241412757219565455112625157778458908788540022306577534143430609189486936464631360875312900849346222518186803038301089475280701872916339811084306904451525059426127012600774255597962181526039158519531298831068594685538240271291085281499993467779316763691990890827279989942747103807896765635676989994106322173868233675622147404634019777768441765638040870431132306079926952732533198574444433456970481647041623497700733110800660349002882620684966488583940230971058884575139698973340074441817541848603682550007284569204274046731805084179802003410755377000010692051221350717917988781347079357082868981248141667990047169766692710387856171568281884238482441021552624368763497481797855312906256418510983961594976869091336386400911560605186524537736236308311886309979858065145561647533701867164374466559879778751663345377914485910854278973153348700536637037459829454143931465262983583699285601044756440506808287652329153277612424547069180598138694841984705318395994536958672438133663216911480271596287142866755950777524895238528445529798054140030594169876590729826201966859662509208967225368020734543929701554343361866898424348047802256275784432128152202586898282145037953896000214300824913398222520675122628180542599535399600184747986222278098169777418918084319515626217484783532311874073598490010711564597991176295670747065608823227911106497109074833697650408653194471142366738638726627568596864074995882731142386434698115183566318517429640687023448581419119767740447502281842610292938856121882028734907787104387107842553405455513266900490539958946178630856833285049693437223751549073741823572852339308314688363691435508965131003225515375684227780057244803825468301029970005419583320811873445053667009193576239899898390201786584931395983255376275869712091219262642859352659464495427035861362935714445205681588686806268814107509982292026356929267367174364226879832673519565109145846503624173749393965815292907308527145215578892307548995511013247700634918046736379934081659571663648118700775249534196524801749618393676832959873123172028842685907788548304697339191049499933461121093756607720044005460792950964642703362968836965703628083880014855086356996319702815524761706197692438724662266330769469148763185695123353431986376848597739419656363750935212068281814862528559369664376393577531918472887611569008396410176171723946698012025350202159290756961507336601839236379657047611250251286494973857974618099125183566700722127005749489889996330849559496776254386310490846312817187430264644230769940952302093484785686108567320577325908871435989094579041817265794684055414340019368538874439692717660089392917561539916543071594185052075651159967651907571899080055619534000778502408538021157726058413880604247812173093423526062847181225103327958621124382521335387044028859712334320485011594400623181730897748766787612477338972026580888499531470560107826764204595800927710654889339092011849186608341420184880956174527128565813287943141755697711012906781846912220445776831114800181332025297297079663898315121276359622651959674338575889490324822465999488445237590897349020107665258878366395790298730219394965015491634532429431494833684824960448151924153859722680058651393029746297735460198353898493571769297083219118145363280408395998255342538338637165590284459798746993217919519851343141385011781534949244843353228416085505880828088127295511793486710826785493563055391893230028544598701275775928172412972706541549296392271350829254865304946150947389968042281853065339440381251264948999900325560644970591511854385695522637228929199409208610078973069955111775205869718302583959426602793162803999212853837986401593092620603688381501126007899294734085866852990442546562963859391787821676464974668537488719858066970698140548390316465209554595397612976097343017889311959172844666504942129860579779459636182957027696060263492496339712327413472965838412730511111149716414752785270514388626948274443691493170)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3169280052597579692217973642241,196739373710084838273784041277499872258,40242836263157023633650230003930115,180789044280397931634582743388680098821,289791906767859638938543304787067802631,41378651200962255605622568215614472,2204199757480204786193896874888977169645052049840969954968409548128617590244980713417138246665,57868744179562830861597193530148325863003932300853175597429772981887112203,180786690887050145888953636101090939917,37321971167507476194809173950993423,271182714549567412066571908728794911761,11280538133259982205459231384879482356524236259778277807124,3307908780684068547398826660886,34239153854932604072338688705664025,69726994863764960002842968330799007700153975245319147790340323731467825810726734547678966971267552282,354245183993957793293813470082250150940,34059303947293523503556514251533935684227094616451918228941088003064985321341859927070,200727544534682733232712511959215608863,359053624936848659371365410,2703702151933648721566110946340,4912455596463262281318677255205,285803329829580036329624637465257284646,395349591820148435031073217231181997197716235546619419590621196389203674141737,162184233775764140360870569237741704235,312388539099347892855931011531362997292,36348613619248819020206098801792046,29857420400348812579478538015904826,26367786158194048610117759833052219,22068687851210498055109441380160573,23860292263105795367981130918100500969515100832754935615613994093686755286208073176126,36348465030176330186136438178616384,196739374185475575499934724654927221826,334986226591506927531406708697816896579,2700778631646068291820592459300206359778374,8511490118875677999037719550770394106087300704698938256499497442715789154341891269709562509005895,3735423892741089975288115939112848551771655625048462402597484263120782853886448712,289791906470754029510015972627910890569,36348613544294975410161736666747979,981873342138933371907235151074264588857644951395210346,29695695911199014045085832713802928,289791500822568000662839593871653606577,341189497632245490297183863539335120015820131472506028333435217862059808695739413480804830728276234743436969612850111247475807416,1889953982252026189662854602100258364299437187002318635274332380992849167192790201,1039000258166148931698471279787773933599168656677291969283594963321976529527904481787345900730,319035490404372014638426778065301411003,2901971893439053865579837921443282954589372,13732644744760477662857886165045544297675492750495447061694,40242836246230734389795478748697791,334986226591490001536878406972133348544,319035490562834384738901588312830514369,5051103673118321141768980501700,21156363473349372698017562040212428402551755802303279318163280599167938102584306648709552688291636589618204187457909617169627,9926833213547353970521852645325379363707007395982160154446239870713695559451422831335230492448167643138757867,957917871879315610108922875606253559101967573994182005,29856974723800044570442618959861157,334986145461862468295644954169500767680,5427378194265226635819362751937,180786690877146625574670626888589120963,40242836263157024156111775565616580,1039013189845401805318119772843180187319458882775331188617275405197757234162328713306979800517,34888101768912445249696905691370950,334986226591506929302312147575373567431,27748455833809861944499745350948297,279013817936206831536605650398674111558662016278649831050711348425227272627377371173623242,34888270128757788061640817137620428,319035490404374432785213912503003649485,38483200975587119394058449954320259802003044880923809098297731318647173628616895921335810879097991754806366148066,1611688953327415915705866931619878406755811,40242836246231324739686415571916261,15482503022608598276110407692416906582095595092293771698648391826443310588333048042984,2896650335486922270927977336381814061733353,2661936219285555943256419648185031353440507768890811582575091465822714051479752880240150384771083283608408169118765484669027527792127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3950932242337485796627201977258967421181020577964131591740181097394407764366673333565904354227153712195305376954127650056492658818828637259450530896997876523851721370350876078599532107126625149718354403773468415763523535352547927893752734994945330427361327094944712204096713798540129275717405161856429093295227098686459679484442738437233959444149197425413984672919423715646798083263801563962262048416533990471164994150169002076759848196630124608522074096142816644241308900284355369450738527046457516743947629453987760266803421103357752325212449493547846685447122064258696239108168435141521716880885838485026405249341073302934654530245541485199789912964444291299931086608496419947738416687684293787156370738901227173997002421851036154854384788153337320775738006370737216557418113988924586120152335781538234673912007995188831445918303620708605153264957044307520314036917129617482230692025642188895003952605083809611330838018930682528017849498265539935325197916572237011580025434909097989491741642665378719348347333375777585151527429261118820225987528505424531285315769331607121044506958788901538760441648741260475187317519977441286185987909444478855220900761008062262484841521902449494218760821817256913742147393504767524060273364851248777138845211146466360627330045014163110159290386143430866403477256979620716410471442015429422764332467906597692388309960787146553903395780154296846642621743802528085354865700560360972533418901958909248296864000651169563643767480215694332582434192551876962313275528570487189060702138911913372139258790027891747681070138717008231293820441198745407771536804773885167460100969691224494733259572518766293652720368307839607713609914994183035335827384956285714958273069341443763451956979081720416454900690979741127909345261073628941424285826634849466411237191839327104479682841699106298269944654268342937992790974207977983683448600849442684687117968618478047708851837592678038152752612144721402333437138677773626330474452625571206403057726556373028792687758684513663672601826401224834014226435655339061214754336102899467505929483607108584004482759801865101453045371787418479574276340698993978848418430037554728929142725232650020139596966143637646974276647313178294020142193771336815776997940193059078105304767554940362170701521687478562884054927167189872756159332576546246819771430741121498765972916336233185959415265418239368732007298422116022056775915401132262301847017902620530958281283267648984872407130371198006351125102094578338084917401882441673757747877505835674254720525049299635638060866742901696890694153843084227721513846364427587943547211451377374197550724388280941261783333492124694042553487804338282296570480790474526406010517397998786584430008786193963538292125431038586118939090903846003539087232036813053400106867076569846575843083721544534974975715282450370262584339511573813736139023663809797086097970974353170553609382454469027346821745924737597235911538108931235142197648217622523002245587021167493030550413572949269330886491620677424845050642501424712747534444391121753260712667960863342521201588315285373321488)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [119857585710319015125355296985217002404918193133063,319035490701503013280161600873924925003,271180767418438420582623331999615293247,3644646608061341673967591003968,334986226650931677817895292068379236199,8511596051213531589166037179050448959091213858628970652375119604443038921120942926070641005270915,5051103672675887553964964517766,7405832655303098032839588059269133716424428897701885908873,40242826342710420034693485685020555,27098517492846962714182930439542669,38944752128075679947763143794497422,2232718261148887591401655114526708463850729756158391343674426346809823072387011416769992333237,8511596051213531589166037179050448959091213858628970652375119604443009202094862954438635091498945,271180036964489387983389212711083317186,40891863459698680045124049199437764,30830530399281401352353118770599880,4912447133983083493446827644874,271182714549567412066698020513477564382,4679299420636255572522553737456395791293855928268706066639007973335614786802288709477949376624446950757996528,4679299420635788317202344961255370948947362469135774947377261582465686305426968377865119110498582069059360766,30830500677841897302371705393387519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 49216496871266439782660852790891962808841370901768145823798420751111171484224448799361535022297173787524632600141744190849444140724452174241976584584854004418715305483787457725493564504846915743371768603994692503487638818804486765854237324680712771810901268101334397510711683121357063171334331488944574048545573754478074844589325101346725898720741516608646364397476114300351372969132738974285842586636956138827014210035603625689669958815929584446320019760447833324808606994588166314849373200942663492639822821786401950030832648204438266659893954163858911160480877199205612758977952745054438137318900836959632034533462435478419042576620654464526524925408913588586102625861998284046218235351126087748243544801853477322699506343700103855409900228043395687014376769326622983787908760211562797891278792782344811896611508469965813621254795698177479955307269382006851710197593581707238610058214675787978265436583163759725996530771753624432916441028722120030694802462791028723609716864323343970525798997019064702964731577798867934989124841315731600332749922849242702852949599375651642825644640823830080027898700558092876822218382473239215202531166213318594330611255211401534595903131790465643201572151326860441309144673439799622233473165448578011710159166060099553232806229809190582678226903979614236766724492965886376697287226853129556638911470604608158828475996113147328484390975588693627586071849512182689702746766557813542448979007603334916754094418603498311595302306115020363447257280412613203146302536541051156917858280994325640743703988058974871069964630555062502263208197398785969988386537205238764022813148942517528008904633926862876056664535567842011963261812282307690607055238049120960354449753729593771764225660237933950958459689432114799864609880929447260434993041765822142028447240319443025654653619538950456441635182668726324623324762539670049296494683910867532404992233417078003595239962685568145051536753669898728397772574388001083421466749153487008988505446236116246056921712548539347223459119099455170317985574854808182221569975825561684953543977799397220155614063451114667173500324046444690396598420453465056243720405876357862065091076406794145457416551096586471898367829817461212659759417822008824426504740835540259535621931169808436443753691086698396682669446914747978509425889877599405590788015308730939596665324103196875753325486779361850709247766281446974423543895887940727929083594741826870094374006630265063065429574704310138908031811868695082084450392155316017977855705061793292465605637693776535862916318120257207269278412139770767812068632898170053698668178205257738259192096546522431306667865867986287080082616382650685930809350753881729042055205004542458384814651185791516084887649239673477622064430305788866714869171694604711280299906351513930698342192441226538897301470676031842471454947300349802761055300131225660)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [319035409512424131465748390855910103107,2943916169519694873247561717574021342166095941,265862475835275876673440246468148992072,271180036974392908297564157524103141449,1039013189845401805318119772833306757701564191727169269088759717339234521740095575492996995146,38944752108732128964168327640389710,41378651200962255371417799433361492,6794696478645310356579322615778997319527008244667612391934776731113557,38944762012252738341072510657763417,37484418617267437644061476641085532,25962128094038380849515685307488349,297767842768886324823232579614715320427,269067353208030098152192676657851240870151560540352337466368488035443905796393763481589868,36348465030176330186129841108850797,108524258173145935311373692187889221404084943296637,2253109510309465647239422934311434001958762416975648312463363895846299441315084327252788779142,93546141322454630607484914099147526348717117151368,271180037271470711399096540311254210698,43833319174157359093899,500290811069496047641273275419234686741379314681118994975142471410571358771342,271182714648602611815201425556213864591,33087969501180658995083058038189955322247385790866396750032049994586242937656443672722,69145772936278731734955738222617690085624893068844266783862142431046883193821932395306028617296816948058733516947,4536115777825355249546074101908,54455112777958980425877,54886124713151904496545467646996325496677604054690885399898078900323621014,37159692092101738334143883918809239,484814970777868088527394968,1426203646406363384273394833561,4179584210807202645549156243610,21905774902143333542426947486849179,32291319492581300620417374741436572,32291636405231357677767748917237917,23853123972658047252902510973786270,36835133924361464071286379633547423,36672854840491326993900825301063840,3169277632975053047279622985890,3644646608061449760358647896227,3644646608061449813135206029476,36672854840491326993900826643241125,5308427139790646515001352919206,5199430377267353556949168986279,5427397541800995218319548553384,5159845313771883211573554452649,5427395123654208079483262867626,5556140887739887628072771786923,5516497788721093635854842370220,5278660957928441062175480715437,5159874335076400882013458012334,5397684562711358952885683886256,5159816296010221388152397011121,5318272621038750063339484911794,5278658539781617894542712936627,38944752137747086486667977705920692,40891863459698680045194426265114805,5051103673118555368540612794550,38944752137747086576755363416119479,196739374185465904093413845215983442104,22068687852418981315028874801879225,32453905642403350847562831451166906,24502874092334789106400322591856827,181454388682749623089015818043131173052,32453905642403350847580440816523453,13247584645229733836846057142770467518093039806,4912454387537965128235332671679,20121338889511505961515810343229632,19472262163277692097322184831277249,20121338860490201443845370439669954,265862475855098635551324661907005348035,180786690887050145741343654714395564228,35374988619123491063346348387080389,180786690877146625427060645501893744838,319035409512424133236744013890695731399,41657524977319446616675792362226858838780171884744,8511490120865760242854418042369581306940154534861033310392108252967240256751905106683713662228681,1377018814961397311337922372282001047773227418799970506,1377018815095212671564847581162046185396555404418619595,116933333969643018812124374463653944861820362954956,110356576607101801813367781867384436560106065500365,1101589333251067505020140578154893813589636011853912271,41657524977319448158416254658033963592196535982288,904041075565377960457137080297745826716770613829310673,32886730854124797821054468377034102546341315057874,153389468565524602935150422820342718693749462030391179275270227994849796116495836902914071957739149523,904032306555553959089378686600246694100966922827077844,1676260544721728074391595157167801099542558120644516055,904032306555553959086863776766251526758219632680900824,48552154674371923908826,48260448220232963260608102018719737445367512057216451434975197150887811291,43829788191502278695132,330041766593454182076881117,26773830569670458128924066040617182,247185130805993153517502660185349160752138258822537412929035387496346931384061805810161887,110355506171332270396682402819027104447519955097824,54640135955365504505682058303346780613486911620676947942676705,862311481966456641026256861575338835238032302225819112693119129826,137186285795,69145772936278731734955744190860606969877001728729907689612104793836573315929542331296258703960051004599810758884,135576197349,137186810086,44217831967958730535449719726282983,37159692092102476203906832300873960,135575673065,8511596051213531626219505734991631497446217764421665042333372474932508254787900517759364641167594,108524213413721982187621044777635611778373124200690,319035490642062547843335516724231411956,13247954915654996133583310063550663203737409791,43893570916712940227541026560743680,43893095500582367861899587016169729,2221506863867792269269239825649769678379266,2373971973440353332822661843203198518171908,43834058138376908511493,30173966177316849700689290065384859755283423207639768060358588320135733888400730102024,26773998937979609843517163632171273,269067353208011099576988939337102293468993622576041089833960983357380248658640415300000010,8544987151900799794807333992633310958586845848022013454017412278552260795258444215789036287564044,36348603708474949585266953704741133,388070205934956382462777616,36835133924361464071286388491917585,33103021952493062383989320865028371,265865153430275555696502343447651555605,122050105807928846778535973530233553192811432614167,319034273459790959834868912087643461953,319035490404372015523870596959331948866,297767842154864438412470994213272983964,758628827985213070595656854997199123976326431341446499710596815309,2901971893439123215611988925883110001842638,36348465030176330114072247071152591,2204199757480026929544828276324737835096451329870678099267493830982309976674777428665473702352,229281494473112861001106843945092724094636605184908677820693203965245460589558482105801177,68035915874390269925850,8511596058176178471365949289658645420768088824306706585463868761131762934979778022129558446250459,38944692706953794195462355061578204,271180036964461581656322210144965106142,334986226591506929154738194985697155551,1512268522842465894982223467918673682733066373212614264145185737376011940871977089345960162876759123063515510112163677446684966693013869352294911]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 29494356685251141379359941959629305296949914081292699167502661171501804230245376817705045923557162305807532693494720424522956263586024148589567616827242892050380094743885976700031025795862427347733385174611395384738289992194641973297267005775293158190147581950090655925075415297713614193410070461637814155291554963102802114653421447154464010507991391776349452878082291228260043841307247438543918126723275902977498448914316253996758071275367688875548006785478793860793622947841055202882675038075918950093388827548739735722247228355452226481772313974192516780031174037028910672787690811824183999167310956383719675715048884708569980007044175956012825612811364353829564708130840723001853411420334238863937603090789121704947107939994951007147604504541768727611643695789280587808281086007336446096316061316953221512014410720468459669536571432362337831496984828250459205613241522574768763942943350273202305570656898586747883109327231647921538728510352279295158612587493510201385117012972339182876215435266959244781993182596760785360515072430992010581747235410790404191251985524476396447740834990124158152690761292138648683030670506479771317411552207135305680940153740904330686921914273562938895052765161194970688051014353356511687880780800886164390177893999801347200320638392876069078458202856313122391363179479230277579468017970544266546754435477108240721983347309809418204679199003852874146736443112403393644282477788591523066611290753705582242632464585680659417008178571206419651158396741899858658293647996522939574058998501650867658943972866489448988700206365115684948321159578891371507044758961815998354045807679800139100134407890147450981490745583860501313319308929714945961511560830955686371525207866168041435352676978468258495102842442762137343086814420479664684794860584242993282619148489698218726147395381135099204657741025648992043106140212262037609967900242554985557617028296511897024682680481231770756050333072774851568574594642267250997318221024907449450752566809330431240755627827862592539735064228210472394757461821944522578760058404503736142471945243477547914298342332273917314382276932578131706052427345970388296760038718986501713136269846737107706845850730922687088642681940293602164734986798129384512334563603067437126486500590204119524062233280920786738733728166922442805138126748383343972563995567034868009992242943656629033819971901335868275607131648357475778851513558305534861667156239829078911762943125098384151382007748529861466763537314536156474310658146493961231319190782503141500701201398050377045832276362039411365679479581595459173047096140801896776374748099972565496402752528643108683342503670913190879354411669464258962738662335751783139210542812429330144749379552481591519015089130608533801339843070203603692378848897964146780146106262089246152119581264363836564689199069290755004501228519686810374242111686318477006054276960510060557291557842264969342892777156259911023215908051218057715642165095821567357569299163211347794537669962917263251803201940438786882352359349918144709717680073910409156429086446617392106096455072228877221778989328952177159766941534391673063181234179391677946814806139697137511383918896271980145813308010496023091012056781743358064605097819214494386101953962295494584725631579869583702178083032957642734664824506733234975223384945677838151763984061480649646091734267278945891058994182431233100913049872)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2703749302401941072917420939926,2703710616775713404783830342337,329685946253577782270440872717384620738,1211813463816646131391318849469431276408582575084203897796170065097275424514334829785769963079877538880197,289786876145961771415217476801295686342,50910718817400539754983048270324758836065765286720742744124464947415227082,8511596051213531359430007568139071333710589044801104730766054201041722604333865039835759477103307,69726994851541251325001663682900172814090185803929586187501926099808028805522205074500820058796825292,72151925799181246985300251459544250555344746370918654770768789945748301608178107407860774398697821144370718546637,8511596051213531626250263561010244301053238647431476933564888317118850809982253833583097469311694,69726994908579254037429887338709641899738602958306562723888156264811072824469602521281955056280771279,8511596051213531715189443603635080779676714913948354656237480601393207795164377500161122888686288,8511596051213531715147830269277432822031937577559719874212067535860271149507799869260271347407569,8511596051213531715184015849452081583016235024026072410556858570862005893725027925910751960734418,8511596051213531715180397346663415451909248430744550913436443883841204626098794876410504675433171,8511596051213531626219505734991631497446217764421665042333372474932508254787900517759364641168084,8511596058176785570230631263524445291259003628203170531301289340017351393913324380732554809023189,69726994908579254037429856580883623286934995937423552911996924748968886481914408167966131323452627670,8511596051213531626244835806827245104392758757509194687884266286587648908542904259332726541359831,8440646110385286988662157239002805918568392696548540685712271876071641977588725558832041697449552034444450520,69145772936278731734955744190860777420356923134228643653241633431516144044316817841108466162036825651935216507609,69726994851541251689326215051659485923235289205101058219786725256563876286413636179067435612538772186,69726994884134822321401229297563128499680740953014548426194582284453164638752350120319401454200789723,8511596051213531359430007568139064750085421715717945835347361879298540070868199511733513247365852,8511596051213531359430007789021927541712239452156296578471348768954886720095700446156545037802205,69145772936278731734955744190496527003064598933431244545712223636520692761994541680873751335210781098459239914206,69145772936278731734955744190860821884519190263647686304499876767672759699990929447085057313749084690576998243039,8511596056187371207785720586835983832302543797869680777684457711535417248065077711164595981359840,39667998421687071547189012111049218253705294933732503269227952015653193469043786899593239362976583404501565194178038050429665,9101175952629596184528894054960399497519192263960337043316334936405365965374582454188399588544168609026513634,60127369418428579171563104705021741872613386138696266451032862051923089398995385941779747893773379656198089972451,8440646110385754243976895763145316711177994501174716909156256784384717860516121843225514018382375559532485348,69145772936278731734955740709598167016012695175971949276753996064479704118556907363837219061632605602843369511653,8440646110385286988662157238958335423921383111776452200930693056836025577774833180022544077353887959913437926,60127369418424751415971807261427682539299081922705147566284421153725702883050145590463649016001335660220994656999,10128661091753979621208217405381752839647509765893490906506489560279869439187310000591979760433097044492655336,60127369418424751415971807261427682543822431372283733685716498769762889408150073773084478804209020288919419329257,9101175952629596184534364732348247600250380226511748401055172924345028181955197441098764220518146316330703594,9101175952629596184531380792929791594826854383310395350799648207728792397668329789968496310718267932444564203,74556833403941651943705515887397096312076288698121681956681081065831604904515963215344519794505745628057410050796,7339766774710052663082496003592246403723032461267718208774953754116907086892768639038469415794510945350425325,9101175952629596184528894055197544410706622282475338295399205791977411195987589462072299767774571514896161518,571203542124207261893243739560391727355858059801958774737527426642282550166243699826734183688598183844591,4640544229233920592755315663363467602531820197376924630109394723895323281127164375986291530613722750634844355541707365104,9101175952629596184531380792929819638223466545826474496897579999331475611492740999792599616851894848905648881,8477342088241128132841464564088744824966362722295619247456910005533149339043696860741226699736624541546420978,69145772936278731734955744190800069017474869100762410468653398465683568830596438481069347024232484893022553742067,74556833403941651943705518374134828587303805542385033092882579440038958968931468366882240094354822951391419538164,69446386386874329200806794454816684923496442559601524616923927390860873727206706018293301807447036648950450985717,9101175952629596184528894055197543506080925115942561548750885411603131092315834261755393209512196453074836214,4640544229233920599475096702578075987185240164639036869815669507956995188936238121529269632404005430758282713650784475895,5449923915134700992836385072622869169974604962712286268667042881528933393552178457386195296068008125302676216,9119521700718815411413696319566643815742385669227403256877995157994967750321867448401265896464807905185602297,2582563900555196551815824853271100575690887541306656236698096433264283895537219292836505795484944820080084472422631316218,492563410275766920573444965968241069313692645192798972182391400007065247922800171666998960173494244410646756728085243,72151907442230605298357266748214435772472313358680451116935530711721148166069085544209948657111493772184733719292,8807605888944432741252119932574732203691045732950542339692745535385143204178728391801384356239024453306129149,8807608129782866974004706693218430168784365545608749273765729044546656326970600833865144897415176486008232702,40242766921589124758391021220961029,188903993366147576489773933018690207251091635149574,15386820631307650839028914898098275174166237935730757453522061053404728155999020931646082550700853,2177945402042579981707936028535229224819511,40242836263158204837828681222593337,319035490701483669729232066858370210618,74124259742005761284287242812440177020685342782449750921812801,108158838135073633576611406277905128521599536962371,41378651200961074887916458428046148,40242826342711010330506043954993989,36348603640773775629360802011061062,269067353208011098693497997206808788316049524578532239458447457442112623285465521752644423,1379979449092967072970291518548220736819640147493624659,329669233399483760924227053562556226388,7871783135089207699740047655433101289544234066405268495206,64284780483442625395964152784056235250158006090193306229414763,2341268975356205881830385299460412090522476,9101173711790894859692167319118154734253680312258650064752700531323832240694585460315274910605423390077590387,1287202231928277182200142455520274339261030427176409974,2814859607345034342104000622520375800077175,74556833403941651943681071455680852744821591108078761526039421130278144233556735123940481844014731691117636590457,29856974723800044570458016686971770,343619555180926900069804938295100513147,319035490701483669729015770914042682236,359576863403677153798818078271645522813,4565831178013690097371721866112,111563338170692990189713988632188159238457807083241122584470507537585661110464801632994226514223176583,171568828606760886467925775712182906559616712970602995047949500711159502850263997532455159238024463978921804515367388678147879879906531842961,271180036954583449817358817478283369363,12176773166749205293149606638955310836053285780,21905774902142890748511584419683221,180786690877116401986188154424785017750,32454083870705731396463146419362712,334986226650931673685770582966497188761,92604071785887350867524260873504802615941333948968456249514922,4650381185741721924377912882267954856352455427853681340901464329457369273683221890228500698823698931413363910182965451707,40242836263157024138059985339194300,20562675591939939927662870260066609229326621641,25962722369331634455210688206871511,22898081890299854249042159214166998189934731808722745101615460167684798776886855739638446174316855097403616793852463385533316423963745279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8574963609111983385463284324246257011442795766082825554787531044031015501548132024534475867453902113199312911621525982113062240819389594941749047277753101327161281033211563610918500015766689350966703969987006331056189357630531175179433526044329260709692389973346064505253795092208549418325698323608795364193774534807732227310053416427614552307876304594845266298772443313235295673048979078227277356908442181624771240612314984378182334115561291760081001616979765362933300449493620450144362348922818378838194716429760296477371293033470491753780289861201943404590760927148800006127492736632073300263922183923049043678932624446604854465316476695804036769309416484830305346579984278820225618816433548598447816282004565276767788942300176833872717339276355233212137278862251221414764034626996722441293887756111641724351799279979933227039777251086897638825616662260126507341791896621753586972346285664252611184843782486252637331267671792267818681758917971014383135372034183642635757823577400868666225384192421699636633320369368581071959805575070292424591620421307650704057534794391799521793369719980110018885289701029027732864046861486937325183801379452161956839596032708909203411714461730406668442501996828180515447290577983863813396148032964569995996482725674094238333181026465410869818479318301741019130147379047458631728516745999917935197591082995359147471027970535464329433624766703414157178767596615846232863639856606252961998619115474993719184620581566385561820848898069300446643562556047938058829835634217717726278393251407385293817181109962450468657518845898621855585753264425479503190917230936219918613628765539265139428398757073361939189165439994039879884572326376124331193976817634536608379272334790335700138032813243722873388909531883677363552504293689424297183400648125684013891110034664452889747345682665802373234530065786789038700949819889083761485399841010677682210232375461996843071538888764324492065164379442029658175974671157670641383152671288996386788583530051806626143609890150575141841473053864668917767427882327148183772663960214931726541302570365711669587642634238094179567888018766933057314849087853458262335078259894125266850538625157250825944862146276567634471317827939829580662444173222009486349512987681507173003819946494684376915679314731052671605199475445488360929771712584719639488994256390887752861035990431132318305184011984558809238439191158253495464047585774524209774196981646422664834756784292376161344136596106159555808091509510001082487261481732297409977487500601800054110921763165063084269478940205696202289300656514844551602381137729018997731624180135180125533030018414328648569806189181671356676818881434898121397517926921685059618005983828984845311544127277981355063510516817437970020295442915512880981208730135328089709201479006471132229296672810624246127858162568536822995120358123259498945827414914881735796706709575602977328099608858862429555755006105789936632388191003692815738524079084847324779828199142480346110533678736442131445706014977934261827829809463741507527197165695220119887838884962870233451739554071724347430906901376382131440068607058663165548689974975767924905239993623263110193386521776011989451548088158459955333176353693369325)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [34238985495091836323404952289516589,319035409512424131317327746140977765499,2384862337355084324319774098459819037629728,42593733661456854042435669769493793,7405832655303098032839588059269142178905166206703178620194,1075147203240287192897231061485427009943621468785989228844895338346697491824422070291500315421391766789411,2439314167963033696482458480210975667952932,1644360053834124854685791491456983064059174,33103358707245695955364507380620583,40242766921588976751985115715247401,36348613582981044431769426878962986,2177945404801116451705931570015659782315307,2836665593832969147565469073300193905351980,11062487347334487942603347811156493484757687597,32845135913173483713501501748766203672483885649325971102075544478893195393097389579571,1211771632513055842871579116777572489257689416749281446999393238628102146694607287194989739722918920461621,4679299417081505889429453139607999684798828983329790239496229138649494447859819734730104849226330798567824695,4679299417081505889435421382695334416828894367706659618987229607910344942745265537167649589235034675050814776,4679299417081505889435421018444917124504693570307552089577434612459062620469105302452822763190481199074221369,4679299417081505889435421382739798579096023786749310877230565764526000616856871513758801301494073316832550202,571203542291081249074868433636769046635341035442373801929855440841676510497749527845742937113033011469627,4679299417081505889431940120084930072600936111012283131349862571470419182834788265920549185014985583203818812,4679299417081505889435421382524883936907488868970695989458591928339616555469755724960191512460387339645066557,571203541823825934336344246655481790023951637177665576366127892149393769209086324875801908625433392422206,563979546506720717335901170555640845630100886913630491803692611347085315652854386147536438475084773455843403176713535,4679299417081505889435421321986931534774860901473475030752263775335131222365905498048511784894275762388049216,563979546506727437116940385164025499050068149025870198078476673018993124726599929125638228757764896894201512253824321,4842032543881149807660497768268599303695964140694895235964194451075732960576215800217177636891324414173402611946923072834,4559598963465394182907173330580055801352692201108939097814038159155667110769397188729660948192691835564789854976742628678,21156363462266355799642397373051272871860934455851294354754482531913775065854741540916535450540850840909498118750391551925575,72151925799181246251046556734068778568395096211696332859376165658904837084594402054585948334927242607144772672840,21156363473347418472053638877275568149726543482666527467503742157251601341587316346235143589336401899007367223591467418230096,38332820824733883563749720211924299862779048829923271013429095435809926735605452273916721104213090496599856094545,1486422505706690099261426303436771876248914,3564774379483545014508630469104299263972383470914077345961876343972997492512660820,3683345478862556798622367157753195681614131935211693283538280909997100537263955286,83725543647090696398085917115046631439302459812716533182221695566615563160359192463975056998967382775686148234584,4679299414620782054088803352836462355333060649361095360836521362547198482370182333960791601903397679707299161,25487344890047761835311400015360962962777229772060232629076743158414558149547481433529741063200752857779623823401128935838133329860861275,1481023850745009956058883831352976476478812,571203541823825934336344291108788548787372286507964039857720016443823819752659113148815019163333318253918,676029001627730954970680778228216355192954570807903288959768334634227713943077690367848387720186314085788915987488096,1414231471250201250044169980963593936003510983555019576086603873634271725970487962559093559111931465551581553157326092843085541252449,9101175952629596184528894055197559789343474113532542988420652258340172958407427867459711258234947565858692450,289791906470760073696248072816679329123,1643333277851200350167818181110087466559919368892456293,164834413870665059606058049952423648615,168821191800840131848027118312841203530778204544361,2357306247030429951114795392364,2357312293725581489278889860463,2744207168724452118982367041917144436317553,40567315194272303165123300609858930,40288013329350044786036,877113390002290948326907131509970642595721003117718790441850215800,32688935521529969150439100826744480034218281326031610532496902367182167420,5144641183383655168602588016636237296343103419339667998961682097587813326675653198493856112512396021736192313539802439042,13069553010992042246355860416995210182237063697913593568646,7258713081186426585427966909458550136534239552741975530887,334986226591490001536878426763342650760,1673843777619437957099556267164277462067486413277968614739047197813156810241424470679881961619886471378658407952609385994221635230712077232479625,27259962848024512634608048766648586815886965987051069978476583800893845573132415147402,198774839040538521262847820946224116212067358317967,895245678753179312929113977461084228185234022888880416793814998418,4697656369090191180981445049804391556513587848436117920970102599044934883827214560691178990133525475590512020,75275051295154907750697547669401658023735382810006,74556815046993198241716565973903065240587332499580500104439214104180301098659989288504844970031681737688292105624,72151925799181246251046556734068830444155700226518415395924097871467929629651204016758954918483140527288672689561,8807608129782866974004706632576755192582674584116641411140939897037239860988865037075785287349029052109397402,44715231907040337173915,3742631028552062690679235502077643890435006167360501252326483193009152059639602589,9926833213546853328186465166595169188857412046846682167617581742413820226091523337481818127759405984075849119,81921844586565923770839156600219500123338313916877023243279295434624141814638636531761170808359191548211633429920,607225935806511196440881055007220058711554589288187576279290191271,38332820824731696246267200152173576021711317633025638029444867493931381603316832332666072447436367783016557288873,21806581508387274206450199554251714285625873949957421046756965116615034515447358973683703885585330734902413358173903732849969297956642225,42512980422104154377907133038566834,39665940691315470876770241459484956864973845843549480243008623548073915379139769260661741286012955990777684004748017746943441,225985959915726991514644381635132923373,39665940691315470876770245287474143229449976240575005934588318533948132847344423625366817274398950237456624919868667833982457,136924114464328363683125392005129313787,19106298760411678119954603512736112842180947697612483914430176393294880255]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3398948489927161158350210398424948690740029982304125550305720973732046913304301197613713648258437043651508063565345164086246388117518505984212500059071933311825892987736051242254803607584855498471792970908394923665535066066876940183147877149820350341594813968064089757696515152649229334751309619956662427207269987083795410207915024925488523068396734716017278529966324709016435980030891529618116311939602561990275577000042955814961807225426757726836245107760764423838029172474441901380535446552768656252042596467282624891523325405683264469865129080713840237049988644666877104110547488401990787520054105711245618147057051334689545152249820557086160330125716963253256068563776184631236087301878406955410916676974536256437495308487241320355206392607091011430284234117685098288885173010241388166338419041246470373269580062576510649648754614056750522083970394571154460526221447670719007584807659560899958875094039473677584179532214396009526625782383693403063392656968115672116741898128007037161781333234490108180508760152366500441153399499376063795837896347040937129940425370409492706216170101304128181352264235175038869832298683934402312596277658830072723385416095586813479991232684485106629857724352071415483240709554555003441763759529558976846380448076990420845890081511134111072969089100431194572216713948362575556238621601912879674059131492179625024605766593514526695949166781387055780353645241458629101013078403670693117951163971958343102767977495684119587173463822322029421337182982851777997965040367577397409943058556147837931784814530724960069437164520646672063524537444897821807855888801098007346273916869568487265125745415393414632771566330796715075300262034811936874542490862729985140051881527271634346268967858186618128773617914844711053084322818956489158666687707507802287539546298069465554633273966405556999032262287858039328078960734811045276097215451820909667415450918718842453267069943179777953829926423643910920264582417833243889416918695597448025033362845514151922237264933937631986711645759114394046667548458770119229678708014501704253621389118397857895305965168246692736482380133755847823153824912905362289750222764444521896830217377733446169551619047027030717044308535417645902718718956130180383771751147241493459361503849915473135655333952044925130466706057806674807813729614071594150809634661795252645456606369373169783170903136698411007806951769622576236962844013809703969149531115773977295282279499731281078452036155281361530912833513369566386139496530440589406104738327943326319133844490516123597629433405591123794300425711022357835156732318229356445872565332081478107003721200311501321748748442291986916150542543777159630103465789216255664316796860168736114324309659690231562500796308663713636721251582166985097938477588879091086338542997960469313986102465638541618218170499246287294116667287967491928044352558152960360903824536625064993311411952828189886844515104373922924739385683703086472433794770651296243670457623350282709310095615887135807537130829795003629380317864781550918975046491475113003104717317648305896287470445609449775783197368255409800726093761340459924010798015751784464)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5051103673118429267748898938424,8807608129782866974004706814701932176293126606639095337600664944620567278896729876990148074485252274006367802,299838397850439439918341707,1353055303008051119527581020855715185626376378377838213,3248592836820578433420333686476,571203541823825930855081539897644753149005134354130132139301550800413727814385042287078710245808387759822,319035490701483668991164022366317584080,4679299417081505889429452775187131912774105556568163260323526609206041710165665409062675634501649623265943249,7405904491031576252068854645875623870574072389060069170938,8807605888943698430520883532310417167974168231736554628143324436515916110037017354623699792166477641904398076,107065778322923704016007496498118935460474363738904274371976958,571203541823825920906491861960187164800638631584248796474872615780515811265216190991756697113884562136831,44461240662437147047417496931344128,324351104412347965815571936235324808964,9101175952629596184531380792929806973463706214367600043821094674091554160088168195355907801178643983407095557,8825956118710787566468947973510810205502770310395632663878936652497615852042484627852561844346174412807053064,10544832519685995402361097481243455565282529632310850428681,285803329829594543882776625243630280458,1039013190027549266857548793153570483410588691982406388266658839079678508817794796083844226829,42512703059453430693157354793443089,108524213413721317086845321832059069700108953165607,290172598959535248812580648,3327632183596742264966802827960032570298663787103253644252942014423685523351281451,8238820473017329239125220439761817686344801400685813326055839972825038690502431370130040535889715818538311472,40972884124328619445145770037747506,621851393487825956173166380617035529346075061479306855050390372360365856168979673218083956950612354521154487880621877,16714488301824730090027308998467383,43893669991815062738214028346072888,850780496270947030184693009000118460968403774504092543313112047419,120970133329372788941011891114721451857,7258713083014374285669091545714456591572045192216871214945,5709606073129982281463646862395991272282234741,36348544258338844324355649970380706,271180037251692689122488069902327095217,571203541823825930852956590160443357371319115704617917078836678119080313945718307654497322661030454730679,1003475371490507827579844797439531223508262885719080053255858553830384778285204437070939515978358185893834,82372764762458499750593936875288757116356770063299968519512721107894071480780914020906582646580133299429694349260,1075147203240287192897231120770976699449513525654333553293104159220929640632390858493783327472914142437326,319035490642062547105465872527131680719,1110983392654980002994249762568408141787010774408877533522134078677789808056286369095255490461838388338641,8807605888943698430519888521476019896697833122234525311444988137223899907046961250477207366480302494722400210,4697656369089490281703847485537035405045059690808795460096827618437265631605321555442193698129651519035908065,5599846655523234247873962119333821905508562081510385813224437815139993583120068177218469635380964002422585906548254767246471241586950043890474106627935619265970044574224019698020592481278040135967302227880681471]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7877525566067465341262845060299949739105361885422120935637074849339268688540145230454934403248139032003104388003328949982082126053056631305170772997294971260157714469877254362439324151376376024415924744588866885141775948986645381020221789309724874093278591113669787345757705209002117709438635320533240125828869558362623651435523017957795061715182409210893928930816889488421033053422634318850740921378532144788100224054425527430783239647622245948829390304960991223963514402628330987356541818762293667787752346665339406790695655417187245347986252018186841758405563839441056125777075578861089763603763697205720737437303939262068183109664509032523137509017253945891161401140230834392926027847156379018519792646940951511388278233818554120577145707243903398003929132140511193916317839105784074994550121777897766324636491231802669130260977058488442190077531079792525428913752438300756134186852853546355728016763111033003826197463122879409526416787197815956117972247145765866540815307659464108752655443391084659278430332328971955017241455244055593397514436142428781651091934082741762217615916600122288406319827246816187790874773365014983102620929559049383157364083038573912166151066305094568274311112896488214814680591149430204618360192499376853007366689608162281791021650105870847747062979622871982896276445948147422489883710001067634142727226534800065344643361565375681978200853466517062252511195718032200112616802913284285212526796245004233803693019310155640862671344440828606444314906894511611755659004007299691127062440266723510906960478751454204370256713396621070673871022062128293605908975425389857809663645626059701308081040300852503320171866727521276478287601992854587453140462507360418405252651869709879732491616672740609852215177567004600789154362266076147138225468124659551401053631231776354697669680735589803672893814574996946187522563816870733792198666490498845566476009770166176039264941859514898555367026194836550964338431044338551787915578509686820987622947699875038091608932281235503177479248210591145914719641180422305405344120296242554953671309775002544942572435047587339394222406417389846978242624288474239904288383726526451688460573023782663001338436087229618110335312091831331123484680043089081355336302946567874673126012118730296233237681751363024859523823375654197829631123557517940705197522181954050122419300682674206898001855263092271011589434734603570765957906736226778042900603564516691545695346824915672732244764633778375761983635174974394239474805805700756150055879729977404392167232525623023029567999462264721627292740991510930191442791013927493141921964789475429608628765549317998099028807315851744172111967293204679694640328526257769640344814328057551256670770556514194426446604011604056195658543360606128451373979391257793815984358068306682676891249485186135845465361500113322494566860462395299701591165298045687147902414372140398566640084039113668860297754127899512685880124169522007584940552401933246655277874218034629491033848871051845470003981647160751287622848303618830632928)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [9926833209992504122293234986676676161358562269488415923088221002984846893698619423802600912532122577532624962,69726994851541250110655744868186909765702957957061620663436598606019996492333540306398992678198026368,886073374391403111043590276576471751846832428840165505,289791500822561956476607513468725764226,22068687843956943137421666868928644,334986145461851586930250752179633397893,350923493178663382704348382329758359706,3479275619725654016804185228305548730739826843,3179183572912907672899575455941,1388517564179132978743125178870375623893190,36749247195018736312520,117294695086869232311560892440361669062061644161231,47371563053654512607444,2941594590952405942802891415776,41378651200962698039232371055108321,338973829469033928835085290077565067494,2341300877963998888197227455792690379530471,370207522650437814187655836135850778856,1104582484188746379755768819858952483223039240707350765,960866085833865469567835760890771610971916634083664114,33270094709826821068508646888345450776740856591547445352472401098533624094384032850164,9048371550537812656773343041607273114886693831492554039550,334986226650931677965469249056102162788,312389269266093624316066273632409297257,69726994851541248896450621998195258869327561053896658625275554343899038669481000855299463002913350078,25962128094038233149460105430835647,10055679010424375354548506404242305589511026853411975393949099447281392295156256991811236806771122265553379777,36348544258338844324349047531413954,591068425766741919880431852404028608978879457160561918022735899121695059861846613948147965371855028586386794005766596,297767842768925011777625821053514588613,169496124042937528070308565444673872327,960878143445729380553574118853192338967012184137245140,9101175952629596184531380792929790690201157216777618604151327827354512293996574589651589752455892870623240661,169496124042937527775160660264784175575,39025881766491910105069208336802266,3031204432277668445244245662279344108901393439758161285931546664475177206258868700,129130602973,33103031854804450847416890883318238,4679299414620782054088803352836445167444814485238337174518434135435876512606833527939566994918271505102119391,11585384213835243338186611970943963516972578902006678992561044854540010432100229397258438482030986517351441654931077378575685461536252386,4437085405367838472087873823203,33103031852386599208192030580416997,20122190606767415188096556566323687,3773490297352181487535102894569,298441542800985743238490800279943422443,1132574708316795968929658889488231364567533,164834413870656597125320747548200706542,674797688934086909901475185445679412876854915724054266832081248218434217208935833970240852599628722133970153476563439,354249403002612062446896464730129768945,47375868976515513852403,3564774379483221473756060761199377988289261529097433005025367211583640907639693813,13631047040878708231298012071338486,26123742508572972950008,159525615574431453457948290685794263546,49585583518816751507795575144276926332238124979873165653566401801857278462,1039000258166148931698471279787773933599168659600696657358974350945893837889378191606318637567]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 160650379588946167498578261367704193018086632582939671650371732409327242930957120806282170857818124427278885743826733666263876612904978788719175663054034178753888761361917532808028410628071096314529265670407538427152069829248070257312723194443857293478312510301928762655220338483151628264112599718939600120117128768218907239552494687745638072822906007273998240079772493823977351683309297841584964633796992437696987434258873754780826736235391601885092461982228404441245188083039618731754211876570165152194873468942957650462790911693447246256825148221466313752461807242862504292002768614921339654250070008705838569684482736008083182768628484021683671800271977843860313599212852581152367264070574598354322493672010361496191451905275411137350060909547958969061724671192857098519381807953506524908071263991324008871322673578380386532489205032131403688493981481643094146475907679690918069511152836760580806461621250761642486754652363941931365412587082544133313704257445273529255882818325527244878235167794254827681606372099101921702215682115999164879136321948493245112652895599688484096896791934794472085565901675970520391028980527331252629314235601531299632379531076934534746787323338688278658241303179596922206629450824776262336162159046350653598455514348794900690259566957432028688388759980115367916274383123614654060972080118797193408805353793231970076655236810963524930228794870653089111692893962269874739417291204436852170789215758824188767155783764103363483891043734784116438599581612451619333531461994857302819479982131145423617728472259507992967273626457177244498971710047566163222710775878591889653107285981145876537874852805233628047191303348331276028598818829317441118318673726945894592728308746782886165073334625845270323001801552159205160498205616278258367772750422383093168738820976074807422657992331324963501605597255607274643637427122124708527518275810936985458051272428889095675268042492620610485730868286204295519244566611587289964143101761006362624096563749728890107888284499074472307633364962405895663558537625980352363340669814177634298030431636901059597732686766526610916637443926080124166599008844746234831195492832224038595456214920417661487974961667678604414852413860940525894403533104747030350361727552238396985195213163686360072368350747683068876268000208522566260871140970922812937366373818357595245185992306730886395301042666541684107970775289054349953199355078389776342707368543104560733516676252179523775041415044606628966728280098596457059525899745811510629299126409201534300074771388841106303781887188355341350471028358796789332397310139104932099257939870561329188629631891001043312093180947977974504930775171620347861331146355523828102617586776947753376425669233111795339448525103811394559852647300335822981437268367031548810291665559309166195212938024921390909670591491073331888873715033777047912824347478514044189446542333142268870160906356989227554749811141899562629135621131698191956496148193938280837091853775708227398799662958868613995517911329141397631011056)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [330042799611146500409762304,4679299417081505889435421382524883936907488873906807779785585976340925188502834633620426283105235385494643201,83725525290136227689760496490427000763333739539514336275817605801015345875760278804936870597089902280464748618243,3179084428597937832759425868292,1110983119115099467690528786215234889453431432139805318275741037094296137403387664769050092354027317731845,69726694506885316142734592112146326549575497178346118965312648201299287879956446821514603050839056902,2703769857682865580741826781704,42269452840646544884311785069519372,3327632183596742264966802827960032570298663787103253644252942014423685523351282210,2416733410593332912086616515108,2248356640289046589891889734181,4437068485128946540528741949990,1113222863857277271901085976509600075163865435325822046118050766398074809224693774943309472588523412496935,3169277632975053034082530239016,9101175952629596184531380792929788880397447933022867476014570187440244095650554657237405263536071116077507113,1110983119115099470177266518444325943427250922464292912193670137165433380530177442463055393477577536545322,1110983119115099470177266518462419009685532267196860718718156788475497818143715560965593036050444866134571,117293223368391780953104951280168974951529421316652,36348603679460730058631039705063982,4912454388718646845140989649456,40891873363216485354799449295823409,60127369418428579171563104705021741872613386138706140482860192509375836141241153645520276538099493918264575238706,29856974723800044570442618154558003,40891804018024022179603245971546676,8807608129782866974004706632576754287956977417583864664492619516662959757317109836758878729086653990288073269,25962128094038233131441308874842678,10055269136042297332836173509953661860850579819164023463845061644077153335685187641260232757750950267868783159,69446386386875149686835117211187824847004731127943999298519008030282673499745446438662168276464435662063319228984,10794834846150292915297037800674564365531324985,18724300362002515006732229348186367028045588626756735662145552881711522103794835751118738922414651,904041075565377960457623858139114094403446387335504446,107066489577462889866352630024235140246282740528980237018571328,877113390002290948326907131509970642595731883597741338885206680129,3111248155523408427162036134687617549167142306159696365854094623829902117864511134718683485817253444437614480239046539645618254619202,1227499879202194257147034473173204722371210125523734802795057492048653317613459920206453115319625597067843,105258708695825956097131514980273238888610954925605628286411332,53119277648373520166962170145762763363893092773624403569809614204442518085,45168465856870790683837331392419630042669415237684118258262386298625729094,2060145019929749903983484871239,3683345478862421980788481274026941828075811110379333748998902265985281853135266376,1617136797513395282441248437478981676147273,181448059778648693757498328056246411850,2009142086154061569830041111404025210839627,38483200975584932310215812711349544573163941547877570805937039189198870161624053272599930160183577323514487743052,4415972265571236923769334239126186433024467534,13069553017935022462891540099868034113827436979845639283280,28337225423931683938898,319035490701483668695998102786307793494,31584536980831462466136,4575734694490635975088954450523,271180767438244252285369801768826577501,4179560028158991884237173531231,147926448219805435960698700033732355617769136183782847501000677066475746289631826890571550025463898721,39025881766491319809256650607862370,406205100186212649538809242551225403903636291317219865064326125043116384461412,1287202962679106736687261877935975113250463131167531621,359575808599535520140559546424063238758,4679299416808099548834063629575420762767174622878679667690991147430244252126549121513253621494578637560717928,2539987491078707044569794517610937574905469353256664568205843388026802854767691871442057790755320882862180765395389508885935474975337,1075147476780135128662683885427789019570534839475825653465524174308948086927201908802262818135321134342763,3683345478862233257869797449848274405931009993395048942601771777607743952390988396,120540668525,44542310872472918786137769783337582,1075147203240197562318897377854166976809208668746745505000696935601608533044249192599625021980741290009199,5527942667747819765406643430252635588630057222153683521043510670764016670702368299189535473123315282022038699419195515504,239227959023443801929512722748078849521679703878358499109620592107961632863990486406013556,20690494353107971494438905981706871,348932491227475346269392866984326144633,39025891686938661836466681323135611,196739374175603487404589658599481156221,33103031856012343342865699922682495,60127369418424751415845510035944870282417194306044275763411238703934683487026776515550053187885914322714761470593,10544766665516559157120368643434812181052522012814837555845,904041075565377960457137248679353457847251190360089225,5890275649404794723065660741851977636878474521170689420905753296284383533621646288723229119360867051912668045,719028062773856118002670253003713270521400609737510393661703359866670608119618695091942449890387321529305,48253890398672675248777845093341343251829490015314218690302638524050898585884589783040044599914929943850541753343]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 23646928310563886534273100751378193341807525187317604819635155414694978185354507699904955193995293481419482784448076925540695498468248384455146460606821634547903830164291134390892470874274513020526679299697852913647852028072769014304001779297949208382641850214389163024986885952942706846009396564592492534244846450437221507391554869440484063153774108862066182578526734574433101271871538159862987482138801336704480882698271154990055147458636191567023280232627525413072302111026000837358396916526317337095349271957452474136548210682730510296005536139107648488139218828474439605384267759038891979731145335110824123588773935339957161861137322239885158730968722247357132603482600313273561002454609802067527441820829945759858885577733215408864314593361408202381868452651201604929782059944188350549952107150762540503154170395321205398141108330461916062132671449649963836542058231729397136851446239535247550885504021254494401232708876939502825454914284949897770625249772929327140136224806451636596246283351477493839941030815454953753185959235418814256322985433608877360039842469384375473231224585266395481294831698849440858966514355236478147939117831014772032358792043116968248452338316567043258041954229628000314749113499333277738306500612867316891863503311925440456897002117523333378208428061649513392908840159509788869299582384628832483395809841016782661934179030651554680896759585878706548333850662159514477459377293186838380006538849496588521013598224657692934948789567032998176918895819266075249058759320859847912064471435981814460166609040112292778766108944498595713391014188844096050788644868747984012988711163380896828826222030897693824931534983717519584416101723190357362185111735444809660104818729207796068680174460347632617378446838512147434308720702543158901351686689847948015359517452027692706559712734379156055573985859630489804127929389163136952083699792478605275437762151399805381578998612493207842705393041151775750108619970022185128527317985969626827092204394520511547151280758998312538863620111283176158199613334092700131949099285577498793440679204016836304036655134571341447971618452378066123562406679481006971867490245948639320567739677347857920215221638249389742684418964479240646617033033474072478903176537771198138685468203741830045897328770088037350145429883962917005286191193370404967728180724980836371564059006255121015366644775834634653549197847290529072355396615931768674489555939975828572356506517735506528851655898342032713919514853705327877147860910742960276498854704770941824233369941307814177790220370138168376419011696228035549425190323870858533058525038711142429379037575270120414605601385839684395651502796566340698693250743783478972573040818616517621972985345170281503495472212136247329333733867580803422448530210816210822227474627669268961084048580960498851918217086654443184716334712418791388574315867455974781754315462492960504595547831012398684375013217956996588151777462923115323590833383537772391011696009243263215599592703502660742030418489811956190943236131696204047533141251579383624890104399768572229521023114241331801531801036784131151638611725183401085278749453080820248648714619461666499334)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [719027789233983730842976164776852738876766909322593923450409337925339786819048619228909714530889613026358,117293223368391777464451261618160840777972842603579,1388512247835225678711245106779022087857212,11196291815866810011968004041531986138970039439,571203542291081249072682716218372912895628986543495147625156738765587826417301599420737050244950253479091,4679279258832113744619780330149484291043795189604382262406221721457545844196906428496644901634413572047774900,15482503024420168670704198745596362425685067048135946755307752167618617051331097797845,25962722369331634527283676212896982,334986226650931676194563805780498982103,169496042319021393059511304889044280539,4127987101533850989048879740195536348365755762569283420343424613393121020247549149,5568567368201043539214864288012033152354488972303408297665780235651312351022857565158225967550428222785441446636093023457,571203541823825934337012120611147587342847509839336145349235968163112849066875937515696635169748698637538,1039000257801898513500969161224739266260906157952484285353279100214189460555474489475917948131,4679294939779706130974694334009194524739117838203997477492628950094335226770839644564987949238159688543085815,334986145461866094040086127722213680376,356905019179506169472387071941473019130,87697859841196519625427508256247547691751299130621,40891863459697646811283146866959615,3387302585072822131430645245188,69726994904505182084642313308967720125999690637968707143726227647629437088542143594954130023505831175,27098388731364037204315770187916552,36348613582981044305651044321109257,69726127070125842221641324689488251765784166599334436001308987846629742967544446174295057515359773964,38944752137747086342431839324480817,571203542257706451636175625504193571446064956308203060969198713475210061437291939164267457469558890276161,87697815212467582474556730327372599329118745535858,4679299418175131251803550724130353737286164122076799475474642734573517869980442120201233492467499120516507020,38332820833690675214774687532075857815848587798842672038106892217795575537073378094017875667921841779542390318583,3248480404210452950499029427705,1819043955020968015423801019008509632480555240740487174843346715199709525533772169456520906528114763065798797054557843392826550887935]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 85835930408035246864086053870742054779108244968326664113548859516773954616607232891352638228401012853462830677239547404586151839193071570251545930054434642535548237558308803946404597604573949160645542624385005385213288745891229809739420061167712461315496612241734267441225108125174964461185303329198924365178319412867668303193097960220275803083025000632896321165105598304338713919690689869543869350086908585894014742958747817751259563062857403091135220403948308114672785519614825291670278791471196628961462543916425073214338805257894853598695100048279693112831759058235808141104840954164143078326388732890620446530439181181937055788715219903078119085193593271586192545862387627333618072930078075098467736337732377825056907322802388904126103755398416039610632812974230946630970571254186287555124203942414382269636337852835239569191634628707065514234278755307088928497026414310679459177765207520967557190496596223130226619229833092329233901967547321948927981797574243193837089272856856229882234748188200504171305930385710717809265184712540507482340694147185313644400776316995108251002019498771044504001837540128775523791706044143214119159973621957823951212592960267611975112054696300032139563350237644718471933931793115665558597928186479038803856305071391939187004550127053595016687870140428661445330550900575040926403731498017631815651292263043645167799707056746361061395928320707013052701830515435292040866287661857277085667100861166928315672138670945081701766168613940758734525860328253569453270398273373954128328322252959247326254191585766939257019704971975359965563503297878303246663677930190270518452476123079979094821856224614963185290953340345802593930337566361651214502757683504223740153115686850787346351475010771187750652225121854313892906792470697919631007677617532767007026325741079765273331172740271150844348041615993151301407388939863510329752373386913839734721808882002624260990193842892284902570831711777787346382035480678054657927769656865767786434175402270449158944984590367104869893427699564323656676919094160391534998138652562046481382769928330520688937823075950252021557946658494781234052943457036477866846386067788377642536417494691875673274657137691653204185853808647847132607593469475854389471968531506889697231422599101864364053457939322556701958666962186976417886052660479225799544510351958351376354093732467465480217944080348739818919122625693414441865865270672542116711796945622232494472982546463711586596482611364606892906741528975698814160636041280132466724750677732447219967651951117515151844759280443059551635220917029113816360783954130143266136050644399087061958780328036615818905248117394056482554185369480870665109291695467372810106148881522921592854657992867538389664178340567011664238979102424964383176676109905094917576194400178457444017473838422024420951032300167728083689317413153635215873175940850469799348756)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [270789598507585867264605467152450221586967294083690424767244859205099820935747384024289336205471579752543177445404801635551651572,40891873363221060489675868712216509,69726994904505182084494094910179879326912226111841193965966639828516853202794426167513117366889326553,312389269266093624316282446414523082715,271180767448148981820602349378037622748,33103358709663842742498945082861533,4679299418448837973752361463429312971637799073995972662122571500214735486469383974674418469325708078820206559,40242826352383154955397185897146336,69726994851541251689326208719279605757505851978562815557166764530861589884195290271230810179789498337,8807605888944432684214117220198444919511864125302225506145911548789756090845049509128785632523610914251974626,260627489143925995523301118577795140751302390798411811553857026619715567356134797978445797,1075147203240287192897231120770976699382110366370404267135362036023053356906125429443497635327635584296934,196739373799216521397551394843844159463,1110983119115099472166559464085282315758063669802704409353134654623022596311965764220182301349465584412648,32453915510861569230414072198473707,13618571554039671654017819884033769188090977892137261151040938313540974403308181266149045105862636,334986226591503298392764623382986369005,34059303947290872990308305928923975231945543036291925807702667064885647849366804506607,289791906777793382988576456890967009264,289791906708468739755433353964437284853,40891804034950016671849786357065719,289791500535351403258168309819045750777,1075147203240197562318897118475363073244162707587911766131388978219190325765170292822080779431642585475066,34239074626770975269766216101767163,9101173711791161894740791744861213111792059943000811212285115235730428499445648875665535629345456771221792764,40242826342709386692691415841286142,289786876145964189709578528640275720191]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 37943302519906069358545413576691140484175185398064720320316662847860762422643277466229807250774631810077386676449457910224189621237016570786950838505775907541103241873823461802966668959804978130047101139963269350055541513940738706456012566596805214633825874611018646512676824062887853828547335375769655984474283788196284123259904579496265875870892375040103027408070316803580166801832557965761661301669900359718746483002807839613276816044016439250426946221264192076971219818652889725712277377656959926747028832206738968287972470905467784058887031436109922563123774827501162754316931840026535034143892202064199847679028067784940545777854243612444377202130501856961478742736357772891608152969485572791264959026564624697251975030628656523118646465400962665766432054401296724574837704080862670669226710445516356879214121014644674276710160395765835492155888028396352066432471749209001475171662321686076659166934635520695823837987603691276165987166381139197288425665139025760300505836905784496153159795183816676603295320656609568867356442491821578295024204703573079042728685674612434826068985351382995488073868033839147637825640823117927083666442435990158780555834478836874318878795861105966552836382577028529461320876615696768004492387783549416682767221275543113071265050138108236446699699718549991573581549992240497210159826725879649818124465844331847066334728050835844538756075458877944204064844509235027241727791578329261615114216605602025289654572063594015829333064892520176418747412268884829655787630937555975656740628338828126286407130035368938200524738992061005935342786690881523620040519056451411428412805942165077736034545911285303937612416619344738429276799412424931725623098109016695048046232284053367078067175990463766264101535322825992326855280725993337025574862688669174269540685374858237891703839129638819598659309068075375361243812081640314561417895256149885865500053112244344266617374828080236706835475765995882948036858581648512127490527419220044166822748318772539569678799908255664301334044471649186226081867344071659842954850402409835110704339507080579399906856746403345551158380267899446684887838881506980849369331801207072254153143392830217209085881301257895309426875773989003787003508414570082545585365036503987872511392584237573946969889327493402650319353586680538349818286499404860923361070543792488795962510901573810462332503063603610887388094555754322961998972147114526237607337078452866630161782003137508986112127012355997095048257055710875552829409351608688499681178533126903764342668832186875541463073303562166888826877798487435660555642542322690547970438312102282531758288088433319457236584682724024482603189237516483145884411106854424120301206149427829403208018294095523382941929051757808967541287682011757617493311324307041130823360447941722422208227279228256465502130914771371257502844)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [289786876145964189709578539635391997952,271180767448148981525418415401665832962,1075147203240287192897231105980347103024250155760339069033121722036011161890475787587280198138487818528771,271180767418438420582623332003373393924,343615579333458902830439810956124039173,362783066722153255068022232205120205914478678586810283397377142270884099926023,271182714648602610782129703237834254344,29202631716728869839007436417086282117677661905326475520250444851862585901658755835919,285804384990262908855224656473099806737,72302966444035888400515176075166521801822942864896185492467902074875311063426984258117138321551491846339251251287,2221506862812938601571086908904133238728792,42269690552945876025491641313929306,252563705030939839641123597313348872526,81210194753620531223688575189309832237030450487010948027399899361256691082644152200300939098865117527,251166266672528685326186260065018048635744190852147050877515103132444419455969261393815901,2901985852442746694258853760808720586090846,81210194753620531223688575189309832237029847836195511574026064048990414774041605762245707786002475445,665273915421659391784456807950826145685748513474113630818806155514685730727784478120494637955110030911987,4529389938441198109409836635908506715830431864461716067123524111124744292117252108775202310517405280792174270230344870399]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 33780082665881790343151543508181747256476188324486629261171545400885511340631634130508124025456368505195397142298103152253921338936584079943693886349218292997835693603051317182397229548293708872609732283212176126136139666386613370625837142635900713626056803599247299273545440239279162809984418067260658209521316819602607872555351112501672369428649810281421317807699141802974202081134467093005001285038098867797298522476449172722929172050939060141473905079303890384492400213738667567020906795430144161802036238719745320871163468280443522352499841158545652958418356050504051317775494096787881217144406927345965769364601961800738599305630370946318480481737649478407468112369975353013725071150263438765805079416527887079146219538020166060904469876167596644088389621697232949606225897792186231143432278147878490694044397244103265404732082789224875181308927734217984424821289185727946460309513268773363772521827988659241162487372821698752061908449609873305558759172149376482013959685136048050248647021130028550498875537916683603848641559402199001142919707587997555757661539496180725320811025375767311881811655025357099650573942506132072978170840032321076008916898740067461344870051127924651782114994625577527058890714800768238599081515531325971273276475834778958378134979985713452225395152676803588611957950633815409724362495165482536999733477595846776433636056303448404660004737533722880063399816339733131071184660643477138112201510218813930685304345010758419128802552566959003443857500936114170641685197305363419280815522906193159929651289096832389420479703798141332618083996692824382072212831041408582802795262852266915324065318607377149781342554084421454639859665633043797948510557720995841239320508494299365271282596057324818636985498642739517338300190031733209118331427942735071177405104766279762179850549854429968678983452902828840104259563074837009701788151589424711571671410021991379883234575718131070492681637091465086203973744668882675047880663145033923892747980639606058823508197795203068126082362294415565347394168763361110883539585153683003609897237238893740375000254246135013186679301159070725015306869579654480571645371617500204109666268519209937146617011686782339696572710268218695991177797565460224353806421713717419343165249723532288615580070545347508896969119858475503437955133334511385237619970945975000103903830964194102858713701539765174841225730738785346632040580012869905693271508386770725514815953368876314045504266922454257538372281738232637517622255202761284804253381941756741146306440150803272416042764229502893120274811091572245777259340228496324247528872864111601902084507107453490982177103414240133329709072598660183230631350222812215610308883018212425234482478682100210799655892261640564361740724640034346968451801509816742851942944067253895556620298042570978515506408185087071768246587010728309772882191181234209425721000)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [9913353851760318752891671776038797880496807597191834908938728521605275240971875703399134250773030,149024512430265414752017344709921430865072557971418307910804162436954083083703398551811442821114374696,43242770768774445365753935076436521,364890610667298150696040607894729402922,72302984792024816321087286368350596920814490818430668452585435243604702948534807102021495799734417584209967295029,40242766921589124326005875112585783,334986145461862468295626939762938227268,74557585671487696954135259295048509289007709934438795253531176671320994194633325970148265844349911344169919556172,610775741839184161901811126506737319683733357214425293340961623545549572533481892394929943875194987128869505491642961,32799430912310221409547775268586582656902090798501798904133258952436722280,9913353851760318752924238853451743752469610479854970801205097079793329234005316459901110538316394,204328813881356708714465237254851171642048386774683922818329867058003522273573020111630981834637256368862906831878105689064530130109565348470,24544275313399396565809290807785343151994209604241276404441188519236162691610974375259232986917991771118828496605069074082438,13247867779439390547054783483236503169611705261,9101267782164025507094102531430854272043273724013451200670238113389613761185725001432241939110484244313516981,110537589155490170706837897775153807124450217161194580362242577800606450404315015534174493398193109139228875236821292119497372904857234680786,110537589155504386632895444828178491970026991856794534291329874226736565089916320739010405227244816024708024387482076379993979094956075232255]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17332116294560827486458825241912635106129591696347019326273405142302424659426899259772789847373069016202609148852558066165190889257168094297833919492276888476392849704199283228535434345171311825617424890055739841800186126277609704191789027452813271834125830545221259651043716513622343176537233172685648634810035964331503572074626018195533454822039143443072932635838280480456936800392895368285598396083541554487595063236492441666177523688258716478611974236220151020155216652410373004931428998388614848630242013653186046714073300956458889822336106720328688859502978257619403825036964221414249725294356422585967124315931586797700523091993051687917366973751086969622300343852545687825289259325137598041358064075103622827205700446124329773284403469537696328044473536064243586197129257166703376393938017545190658655760019098283863778036024906812972009046919522873119981387667812186256729317600832876113429342153604822634375697568049031631525686784628132323029389483853717201764751542637594092127471728522272545153549933699964904731128970148240838041044177747297819287687307779546058022547069705498931113793998875557787352798774302383830651885779150263573560323339945575194141649174796011842061825742356139233499750935806163847113618717794481428351376336627291158723723379821542681250805971212722868628936406054175156772042041118782125842544027951198050271770439357120267250344513921983771906766768283326919599883993566927137967557248033384618343174079955003320674742674919067249222572150706740223432239140434230881296462258753392878087361112105061853922531314258314638851480218697960011255594077260110468259121101414067145285233426151599093282357850475790350768601849430289738375351565699798742016499841149600140662661624509149523569557037971378485236698304383277935250306481748894789550128901589243905129509986682959817294725501810892035220176213133104097227730996727170945027694104673597640079682729637930364971738233227066887405910058851481637341590217328489797805175265993496479073959853120529720554454681936742293402200937401964368528885406786427032262099099704195633239395327941760013524785996099481710432626839814125825407817037713889555189039392871715729585268202491790461084077931113906864700897580322566082738507561756020630951793930813090624215217187159168701814231419930171061402049631598479514503185267748224942037834064452846333757340150224756307714843327846575949078369201145401649699190925272202266889445963471492203291143750457617171000101287767392236628367564513459196855656273967748350122645342399320737594499503099041382263053270560525020615043477497289461725153953914246152808051675535857693815698042090588137739198981466774024596075805158123195676483880322363508770233344110732481734785491528048529738162670474363826302091155663083860127059369787553139681995977661389)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [135618056532604915489566473273308479635202863418160584832257717941338540902521464036959194431950531810,346274035255706510375227125340631608555,2674044787859239593324167933165,35374374528327423139978554136734958,1210126202607460785265096652348486069396582958641581333557313979078621519156645012028652629473,353595011656118440685056017081438383586,10294117756186439095185175537727557508617046269363255070579737793117464418221404368692311715638468293918469606,18724300362002515006732229348186367028045588626756735751348533675834014669937708841712184946339303,38332820804573445018272193531021575062403803440046641886368934598131750007245585365748349415153022949335576456681,289791906470745565996116862691509186028,38332820804573445018272193531021575062403803440031831340943146431717920856775874048971705564679141373713475284461,4679299414620781862582054874392282112109839287113260661736223929653066510836655259085663219082641998969155054,38332820804573445018272193531021575062403803440031831340943146431717742429034220154504570024098053690844241833455,38332820804573445018272193531021575062403803440023603215064366245631221926737703098773268723506781486910256819696,4679299414620781862582054874392282112109839287115068467036015293713051218190539067011082845811418382559456753,24957435293889995100336786696595523079534031270041751625043078339469425867546982878304208631678526671714211581834088971087346,48102831394622725289039144677120014602766419751719036554507544119964714325573877884679317604451850267070348504563,394058394784749365567808673194967159625862510606082347455530211328062973788148287195920065268821110653492110802660852,48102831394622725289039144677120014602766088440929503208337158008875260902781108196875902600538399847154406501877,38332820804573445018272193531021575062403803440031831340943146431718322286525659830683766240695431448586673565174,38332820804573445018272193531021575062403803440031831340943146431717876255285476987725422493242596076990463323639,4679299414620781862582054874392282112109839287113260661736223929653044730106716327454169817300152244437626360,24957435293889995100336786696595523079534031270041751624962190271342095167979086985128471095241284534158560179241249415474681,38332820804573445018272193531021575062403803440031831340943146431718322291970177539119887120189690392932098616826,4679299414620781862582054874392282112109839287113260661736223929653066510836655259085663219082642001385074171,4679299414620781862582054874392282112109839287113260661736223929653061066318784524067829953449693834744278524,3046561925523681042521580407299258188419681551518768508898289241301977937112431018925341575629799430369395725337345764861,38332820804573445018272193531021575062403803440031831340943146431717920873112086279467218597766523778081981836798,24957435293889995100336786696595523079534031270041751625043070111343547087363088208822715494413400239222867371896684731805183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1259335745345931424638239656517848831030026965809451161132052173931824315943217477211051812152071358887050785785750187284098314888261547996296717416337846586927411711483623257450546692588579234223207887698234237792462423040164621042080905548670242749078729622257396262638623042162588566409117075376155916926178310802103495020256345188338468330895636943864043262274407403931893011062683985300151780782438476075646321699467559016041264577730740491336977919288856805250652214602059114096032391832719331386631299721963031052807209933258545236507430198517474764525117158295712977847384608308136535862816344068894494287099478466754993285889773827617087662858604869461307042992992828298129738065965851296567898015137875566359450833603760531739384628207214453345850703681195958380290111547013457744037905326476790897893034136085637184886438601384518527791498153049436458819766204515697873842219495928362520597816170184459387984719847600407590313732999070202756295713451933743285219987032538113595688412231257965126486707424437183214000022193712898646425682026514815423641495261917323479590115419066754716262026830699514188882570716177162515870901498562626044553313353554472989663680159519724047518783882730902229152618455213669338233316877460597376747164642456498855997272451864129424313013395830209891293390105090176533467183400147918367841661122285088256561054457679535174907238642275940613667917956606349453775306327972705172666791241678945817424668080443556719518589886144781020730451112672582191197789590072519513337497135074778412075062042260462572552781203907226279865745511694821595959255938393283402118116218082421233618809247844088303227023485913565447669949573270598458900701483785549146567490693323753034258442003704690221514456952194446166196368545460394513233352708475484542895513256563784523464333734104356447780478010600120795213163069042535257120303611030190298980441239835566509270312142667384910274203171832777750977341218298452867166781548154223089067751585302884743765185019332451918510166863191167206939054130559588206360544400931013861077274068182503051127301673277873821710519306789241819638914154260032404352950732340543752957129843699901406945237910539927349675942105149612502709093996170009196277385972433524668516632547442350667184902589703376912323413189857807330006914300078281670172091162794800238181339957683838632217746852458581357401706631390243280570854705447277425308616093699111218081021897440464649667179861044568215839151702543220361778825313951439754430271141601876679970869327895578143018140763794504816957169452191415163510277909740441677204324598532553692745104706153840559268075523354632119686794379810674690996342502212568764602693435104516796539334299165730972205029327257593863116688368984217164187562778488776342892200471505504997090397210955126258185100016728378577270083333398096455632303198634078799558662634588184902922177563631027645)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [44045426392708423395071100103834025535229390650853376063164856276402904114287937039148666084662578762801676307971000926055936,38332820804573445018272193531021575062403803440030185836385825225675765887593316698466722828813507793850126675459,38332820804573445018272193531021575062403803440023603215064366248919600610732234664731559597118418281136105041412,8825953877871619002589398528617839762310195486435648677788438710081080155488892046571982733375078220265795077,610769428864968279996342393910474748411286508542460695585408352147342064466475686792368301122295513507769947229629962,2341300879343272075559443289185064362356235,334985658654325047818636385176176569868,74556815046993198241741010405618841913330729565991837624138024395018480614820135957551626092587841207286699765263,11062503686205093290140650945922930095686757906,3046561925523681042521580407299258188419681551518768508906517367107198332122623817983439424550049037721066053192197975669,2923872924840597328651607569360796778835701,9101175952629596184531380792929803354960917548236493057227813152594433745401147394088281568129143736121798464,307070978079091239923785688444530700103,3169277632975053031883506986825,149841293847924103655643850255925123189488032389231824642386286324299553126728253061749851505323421514,53991661615960977907455322547902996935040770445427389035386228904946870614759682374451168392561931977251992792594464414149219623543683947481875981105057063782952797,8511596051213531359430007568139069686197212042711993836655994912377280362792490222358764212825950,36348613582981044359694239849688927,334986307721145343909444280301251211104,40891873363220765035453339414572897,571203541823825910959723495409214125013408116102913631229982335658331447533024788452173104321888912519011,4679299414620781862582054874392282112109839287113260661736223929653066510836655259072364592236925922844979051,40891873363220617479515155763834750,200602340649638467309850074452056441200032125431683,126831086201922477013973544895968424188031764640800107638267844863681498839019037750210436,44285042324481598519045682642048170784755673289246308779201583197979422597,8511596051213531507648406355979847383508661859992873616142162915773925353068059119433470785466246,8511596051213531359430007568139069686197212042711994461093207317370488118833129987219172729401223,60127369418424751415975880338430277391938374789662555964992572989128780776538043493853016957259909150255083532168,40888108580341509612962660283783171266428788308462249956462971290105658624347493874966554771619722526383465934729,7339766774710519918403699304812224349684251222823276088966771839235992955461048692494308708549131602281738122,7339766774710052663082496003592246404275199142121666920979177227353909603178335033818409805848632893653495691,895967623865973225473937500438506641079471733182305804894534970026241232145946361691014980319200053145484,14318020430711886897514813925708521526245044109,334955385490157646749390113044751739014584633822922751643344660808545555450654671818622745187101697543726013345804174,492563410275735563599674423957123792288002952552731230785996709871578432792467049206848577616053771128297985157476239,492563410275735563599674423957123792288002952552758197314682089796197268427430799066924234691419774235098542162161552,334955385490157646749390113044751739014584633822922751643344660796571836974758838530843665769710615800749192514744209,40888108580341509612962660283783171266428788308462249956462971289740283215014768307803673082881923088742361444242,40888108580341509612962660283783171266428788308462249956462971289740283215014768307803656156739694707238955495315,334955385490157646749390113044751739014584633822922751643344660805552400097400982642141598649698749919470663497789333,40888108580341509612962660283783171266428788308462249956462971289740283215014768307803662201811622737740128432022,4697656369089957557399391200115911202778801458478336491318598665273340847498889171942854551450995812915589015,40888108580341509612962660283783171266428788308462249956462971288644023068207866031597127169154127905364891512728,7339766774710052663067078861809676548146630149501499881981710395389751999410193049644004179021853119190511513,40891863459700450932555125316399002,1366734840804053956537292051786639048028059,60127369418424751415975881830703587921258260929039105214969877392037549988145470825429262471505650353394294042524,334955385490157646749390113044751739014584633822922751644349070693884967847739435047215468042326620661781033285431197,44045426392708423395071100103834025541694956989421997801700660294158638935294085095948628197126897828730259965519394913759134,5376638963953664965218640149393801946007685179372802466027912633343598639497016176974352242156222367810282453160750591903,5659072544369420592221826398578781776776686492208064626161893203953370417201020194861705998174745176282084079185300664224,204452714711857725291536172282809851156534669700300667636944173733768547089914832499316114360755523245812904161983410581339746209,24957606776349819981876974155616436908756673547399983842400411830525804924411155004728559038497271536811998017003486609256354,44045426392708423395071100103834025541694956989421997801700660292350760054759556521773888915040090676594010858632400406163363,492563410275735563599674423957123792288002952552731229140492152550372390637497866649498072633317905494718121808867237,42269779679792558284298376375840678,38332820804573445018272193531021575062403803440031831340943146431717742429034220154504559143322847204026467069863,22478475410926562854264863179264870367293254207712323022606398153722336458866972174415902223987202393899153827571816160407465,371650874001745308842475140415590269235143044407134533651244858905847363394436038150867389864893351548360305553029788052844818371,4679299414620781862582054874392282112109839287113260661736223929653066512831065199849647309801235796453339076,122767958524508699019769329025526309334254246724481697209065377624244001953864379070130781700405440511]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 201739561969035449067104413707069569544939228951895246335472878596063237412109445844395785515566813170215856843068980196802929212181082583228168577463886098251409671019596019283644909393802102890841440159348617392687964682076344969814730766317007995524837174396359940193356434914847612088295951161112962660101119590852856766327564844186241940515684143516957836226855973603203373056350136277269031005338712056058118192951456162015459211186516896575920799730085629305353988599885896849038224198978725340200065050974707629366330554902432930174254485872945049432744316864291096642453046507114978211103460732905066429855655829744133706661537927760338422382982190363807138552922180113182985272379173873807202961700017607057984820833177776443861697118160526049952581036936098193844099473887682538923046358417080003845894671135117738597160043791971187645468957658605784337933875219409891889532885177665756900130170635803410470149270054233914053330340696842509524192277669980327592413891450126504855508129581114447009643053354975971890953795046731833437718036731546244002918473077036696499064918240213304444615596878416111771284023666785365186569521973087449875090818915288790303171784702964929823689059450246658136695180444548012433077136116783772057003032711075699631302262842343534041863528034413596726226776194592390393259335138313720468200579495637537679586723329550716371106635744557122217634315829930064968853240604817880413487902442340992620971871285299230422878456376306893005448795301684511586891405669256168546647543704102804769053154826125686573034141558437264727779006096366527386904128755907752896482195143268981649261452472764670319545073638914907544869630143788613465962944155410622373232817131490174467769175570049318992660455263375435052406844042070096813863419993305138966536890453428373348777692462965188770548473186583001060334540236369843230158681735936399778381021265360666491085580981229344438241777588030104758719080566928591362042401625308762322478573119733465016181791963411115973191442371489401611290688310006011057842532023470624340864916274396613944151809530456315446837515496895256975250304866281367932468434141759805650721017943747652188506341226794538728973275720220533535274810989638839955973586712112281414458754757000890762151774045588520586707549898581651920246239843926711533016017515446127585828771516741382322813139809792970820461924743127960553833052347051678673342034074882490215780018888209458039774361737594469045919397461924583254777481103119895622918909542349344972957471011395226301880951471050946776881264971602986711077085577119533209378521408862119235768425310824551184199015404304592057793961498245332373427415725364046425491334119143414248427753516476944935571886963494404180980611897481179479116151828103276254467047477640373325512776890319395158643791284430055455188443846831583317861092926975731378387221146575382924154809900385809420208374914419271410691574755063028121334884130202237281913857601925700988141649366353730092434715183836707236296878880076801130881617374370651726566120311383395040263128004298291831506493249650725593712902)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37159741609703309695206128017846284,343611360027686931152521571837562433550,47373995311948248002575,388075961733464935182217235,18057541835221392825100465038398651230974054443597729855520919539749839406136307859657692537434132,8511596051213531507648406356060730516327033721580323031326294276379654679644890472042150253146137,150118137792647471026336179415333110583610464360011582356776215190542125033211171591242594548240363558,1077386947982375366527026187575419892860131284965289145236019511266667182126098465279802601496076798242855,10714348990230660033789804915852379923472821793075579697668869124538607638139615909657745033375800,4697656369089490281699868717602070621132930286416886487665093232268888967108974317127548570706159385337507897,4679299420635788317194386575260292559325145012620174525578950582116181243886724268617808523532315560511647802,38483200975587119394058444484189640351130057114164340490972169886694205816839511982856603309931936975738042953787,571203541823825920907402606590802273430852974593640494421881930845599837311086532824679562958875389964348,573444380992369419152815938860464175690846562459827928696000979062901780745950668845230790490481464815677,69726994908579254037311292719062503785772670856801336416515125105047821678653627440436100404175024190,69726994851541250110715034942440491705315167757647761603769216171061723829466827726152212950043177023,571203542558079628563767825789775477222227853429214359052822885557991905774115379679816717159040557363264,8511596051213531507657453165266463400674630438845930309093935897378105627820289512478569006215233,4679299420635788317194386393142494606874232850427729303914609110493149361767245147358920395886545262820307010,4697656369089490281699868353292367779119183157040909887971158027474101883237995657907885650790832731569893443,74558026023221966613972750545783678844993894026134036230469541800167569078541006749722293518906057391936085536843,719027789233926692839049687097413053768753519780080148464500270625548252372661130294987827553135927341138,29202631716728979876011656837759618727028538811003372327992722754872164279836698489057,719027789233926692838503252181400313885617808908985447631066761084499796404971924769395096895295523500471,719027789233926692837835422684468808549397505506951717253739894863209202045655431210054677712860312875452,30173966162841844411471387791171378180349742301308174408173829360123534768247090721214,48253138119920250615668888714199296994105801449927828732101339134705746819882777195716204160647656535071414923735,395289707478386693044761204247478382307855927297821805645057199316767314328288981556354713231391529801141049744273886,8017430809256514433711976738540895075042327024005262969288843770029055109652010943830977098998661407890193586106316036047385487393156081530074935807]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1163698307345278898427326375852157866692792553427255742886483379249653086256078010853233579670518245610190578815070364997941855123053725671339053944953379610546371652641528507150834346948787653488263384013270727353547677682099106344681242735108062639244576776641466852205298322003519085446941034170875107864725737000230481202337836497905286959080785348438542332950330425048044573518309789403846584657128087022747037118311726905881993392598960246386933440127831790778055319651637530806854103760876500568362363745878909376248316133060952256967090555963741318829424869542805311116665936990439470148578550358376180749644732212434992354938887924246542116888377531805847030700524770041995340395196424728280597815455686324663402848497447677602264858936325536670013212454103288317760859275403592710345183415048591871417249969868292714050629167887492527778843849847794215719055691459877505449189866333535104395431539124263771279907453395868849055178478055367248527245037958697135550537039787513163037296109235470925964580178490314190596570564039189358497815221749741792877781188346453086775487236991592496245412392095063820780926590980797258488533932484220477368677603143355618847722971646801406450846190514778665153373830953220966954360173392483801761267940335372995816372464631846974162323945798715880480590668594261291873636871853521119904702310344257164296734101922800405470066168607875469690748747403290987207430768778311606712056484195255488950891916167294395707886229079914571411981171447093683124012922415557809586389578489313185339560985695244412694731810635183083565137342637087497169234648041570844646622385274033127328306001260796701496098319756792065565975144280527309711833547587442530119870857132861835943601363716811779874840512343705027646846141003066145771808307946525404673128196284017889917875732649445274645455688101028897994940096538095628644418131206952776171843754569177386932823350432135140140888265466512690834060583998202844351346431751423040680017886319407748068815282872739153855148886232195027824833552006259284874911771073957828280362991545194996914853451683772102814157614268263169178370334547521791489114957216231915627491763528991952727590852372438460637358961301949920920728510032808737859261862960361435720007594233910257251777080542137315658314596358222742090804964879560255457646393133534150895997583140167250209232842343288180193640808818232960410605192877801169587737035003561098629446942895390137899702562928895219317668512733754791506348577261709555454859253286657025359433341563816922951842255564579518552710202579711367572342305802053184007637625107358299626863751208213827959874135417806301207559001241376011879156873227109697964220045915476735546629201634846893571689936806186013121565490144524587670241707144860370604154057138109861651566192370665912861353966880418877165265241611776900052853441288145091621141715573015549)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1307903929471516117405982045392136221127053441537546273587848720647631821545285173925455704783,4679299414620781862582054874392282112109839287113260661736223929653115513491901814988386035744705971075789520,251163716838091818479009821692962072941069448084528838331453169538418342118403662395749077,38332820853852205650104754746687216051231901763345910470350751379436880085166148515601547066756633755001792082646,4679299414620781862582054874392282112109839287113260661736223929653044729442102329559294029209019456484913885,42269779694300111129762071652250336,397747367876048603838526182,405140209027485312846262153223132551104882919398439328520627558434859343616280885122561743127062717705445381742113520,10981347369720773794107275695381855285343016367907211197696959135621234026390704536911602440581873,247189623450142617918000654733457721135655795280970210148603187430725078143890439659074462,89959197652752578921185999316055582003894927768125309635583912937655730218320672029723996759250809763,38332820804573445018272193531021575062403803440031831340943146431717920856775209434973802225967482972370175636388,9376393545709236165392904958620499607702548852503100558858156116729497117144909543384586281010424503314002854,12677940559850497288863320495535815722891737430904427066280,397747368290381968579867613,4912447133983029388669789582304,2269421712463706656336474846185611030869468482181620327951235867433327329522737424180433400810,40242836255903469112285819234071531,203163402873298221560591964981184325779854544483308,271182714648602615209402324123386655726,200605775007969141453735516523930830495473039324146,89959197652759541568290487472424424349697888131425005018078576476407267593260241425565518506978554874,1824589294409209629135591904772168348627098195528014232487853256434302600962096248220444423223807678734887422662732047572372270724095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 156248988422295554164173787762104372712919212364103039681806533256636005616726475274945560339789901608065157457279985433541453238315066094962661295362483786610141487135523370944920159870185002192560130753702527685064593989583322203470344217603100543741620908780680633120092348917435354354657573303336177429743026565247187285027841926467208633071828531732766577362606323151697657298362944594645796890299157391286006715978108098902225604641239738227686071021726240244311004875201657364004896172482383294731236117855964471998570905446767079991004424334111883744710217307072468221472479575311829269137019029336552493504343428213784842989413048482247565832351350539080251344502461040144496238824356511326494266709857176870988476797824723837842481546799052411525906323067608535896864638246710118977658899209979787735630391753941817886860616920979123649600053978295693928450304821186142567549094692406133238815090111425507172729833646749141746792877503984427119244299455346509113969177275247536238306086313211832090722376360166187288379897899679104013496588859507113009247431746071762693501459140917190205546727230619924236787356673018095869312055053630041662548101782197018891534966490297441623217625317558414433758746734136706002885746701564558387427664286821554513303338020368533644642908819352321262369062175203196093815438550738347538356641493555574647236709945102541683457603582898160563713814782809077302443382136272992898994617716933602800773674222295347770210370167188420131101625730484894876009134950161349880013437994488905938526332151126169460794384675775606142261647915649083136140804251895543766969606475508094324331785648628023258198483293599286678889152631660464501085198352663527396350035357972958902761865225857426448196278749516759555775615076396887046369905902160061683874801253023151763779739970092909594551612969526984804464944181534898297312512447529916535272757280701586862517624655945816107086767672440850093806897174324677486583875213023842413798154918207914187515781063780184460574014561911355901673546162442240262414193734979622126552506659469748056168357566740725721104447619399996125377299953953755151076506974635869722468109832993023870223371511391044359877976763395890464578876332254960533723860085315533001287835498903602449426479643756386002544230956978004803746338429860146464233354688129958116320570552751222021765632451250296055186806539073264838627831149794567012327928492351668210270818577569578118375365559520597877276539725113133325418308896269610247787710830185648464908117989783671850488148722230467392363261911660468711077462408238998758385625168196100826244026484020618192799883786296871209338879608298595477063964119176383968019630435920447590313731803046316630174488228359874374053565381100240489790483339140810332673314849255664427803549290264605354045366853969180925282476032315566581418510203974658192099193)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [405140209027485312846262153223132551008541187275900754331694309536585054253438403288967072257556979887408416699823122,10981347369720773794089182629123573937798159858370160669475036920523177347822441711322135040996387,89959197652752578921178584097780317698442525559768361320219779215844036239745935785268730733306950769,6037059560828159299808755221820203426818525599939366236343865624412001985378933804083056950454633928396485808,736945747171349126522294960929016362760890696151253593635606300143745269456995423841047398888294219625752,10981347369720773794089182629123573937798159858370160669475048219204738417242033007389177832125792,89959197652755562982399209179287181291712713564704201368872197694667743911164121344063278317893170578,6037059560828159344624542319238131121617653079359916961611126811198114077673201509480523694725066406500611535,33817018754242129938709357952484140194947586621759028896665107101721456452934730266068,736945747171406169998113076057162411199845630272132803788791770597594162747409375380360852998668517750238,41169647456368789874758641345088163243168150266711117123695608556479558576049101613063662265770404122737840823089509557263385654892774800966266373734384899700405759]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 326473179844491672261519633174982978916404079624965806913459482820549315642539364761908231955788617649746719203922115167198451450669230275552100651086278198479100378337941519020407670486486582549184024386569357320148221426813903833116751844687133614068385543950180767018611362022279411097220190420800322401539509375392109679285698918161085873941597387717249757364104062250121757021269878254770686731103909948026907041601922000235525065855647660638254609793037308152223075583995277413227205402162073738258873949183596225641761209772576490164811988367238931281545430927823679885386603621190975105637996547578979213546788457007397918325862376125474176966032603987314526409309430954698846176101185495057543858650779419007599776791743227458949466703322078013286494373689831410517127705938840994621048029526910100241759753519404504082041037102519396635866693006620438596369336424351721253181444293967600059116352321872193274703733834674198792396214860138159684790537885812433426172878846870145796682346075446785311104084909051388671944663588369442311696232926196522807541628568021632320732609392126148784505532981296779432609661911094525076204164053297778193584478758482227707533362464974955778684716492160139772432595712921467753934751941913144093064372792564699886724443305678408660199725017709961211626639373923584041154776944098386532046883655455707592573767880782920102861644033368383472361471471771387279549764376731400662927769744367129394191181891143012071379847452632137674337769249292772394463912625036419798413745394073325128024093242021240907356596539204972484344790328128286379047887927692617990593769238588129287445314249595817644480872775426862662686933981437295290182092394542603288789467000166657634655948509499538984315862216271944091376896375177791992305334693972204509220911293609461571886388475876820790109901917840004075570469507464732842714990230600133035214916047802896068791015519191313743385516042606000887150239202226827350594804670383794031913113797264851718289314390012069716331360422790150463988699197406423120470708800293460976957320280916948390671406250807548494474313164716332383401319788885127350651879042931632025474529204712591722261228756670302962299647956637123997711977970278010913250420644668724694042142180080856307125474986931345656312543056012982940743272182414896080076322338734819996991464699796198216054947647841182628154002391639173116097082425748894598725206961656579722607311683521131655004996352849240971493467272202430574937840258614286194050934723517057038598546925181240638240885729188860054333701170832129379817281562579063141074661421211982064614533732900124058920748801270166490706586236203161808021697957603910878537365319971812879608862953732703681031351277641143543842428277562935935066311207186159621250415259895744854943876083944659578247466763563892485040465806099156)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1388517565720764468466142390641967370352231,4679299414620782021477327323417958064146059829741538713327569174716003042389097394256783570874701461076424300,69726994851541249139336124667308826826538750798941959562697666325507865916165445173525103585840445075,8544987155878717804710218603375513159992458879468191229536471869277786204147263272563010410657611,334985658634514376574805911455626180430,8807605888943698430520883532310417167974100828577270698857166694392718233753291089194649506474332363346261839,492563410275735563599674550254349275100259834440415306335213728126407960236646397434131642717371794130567133388715857,94907467468655758614738801402754956889538065652411929419597178645629000223435085871828323367521736996033079563144172667833087714257310693207,2418038762871858164352258491245372102032127347792557216386072578004538324349056988147374695965543256641505571408629110138173795710808,4679299420635788317194386393120258001728691372694043847473532637819263872155197943611951983692202253618362201,27098388731364037204315770993227610,38332820804573445018272193531021575065117901427880775042867388293722040167218459563113421862208010918015491225435,38332820804573445018272193531021575062403803440023603215064366248919912864727139153293500967431305758155475105628,4952056379684330959547406399325,4679299414620781862582054874392282112109839287113260661736225391288600881699477749576737030558806549878388577,4679299414620781862582054874392282112109839287113260661736228314291875543505314156946402463124845861743474530,38332820804573445018272193531021575065117901427880775042867388293722040156326100751653928741697763962548207597411,571203541823825910959723495409214125013408116102913631229982335658337429870411156743965502839669603284836,80569084058888195831383324447135809669207523997038120114248858503387664646298582818925455559455455020077665072997,79967857157698094525043617414357739390199349264517590227347792014675419135869243057398748615868954232101489719142,78915710080615417238949130106996116401935043482606662925270925659428989492617898474727011464592577853143182849895,2572472058110489899742706150655006661989371585124948875859850469474178610398430839262693139048184085446549502885892306792,9853441257835171039791046289713174711787056601583038277919923708680908199431211557786265373188534307016259433,9633265390700124174676407483764174365470586362622883290041115180099763603326717016211543592089962241107015530,9780049302123488751419500021063507929681566521929653281960320865820526667396380043928024779489010285046511467,4679299414620781862582054874392282112109839287115068467036015293713100220845785642728101912046647176190867308,4679299414620781862582054874392282112109839287112256251838911895620068433927274739347113618336809060378195823,38332820804573445018272193531021575062403803440028540532769379202172907553473683666151955817601390585237347612528,38332820804573445018272193531021575062403803440031831340943179360812337524313701320393935659368243469509499926385,4679299414620781862582054874392282112109839287113260661736227218344069842463986947315512936794026905146865522,9780049302123488751419500021063507929681566521929653281960320865820526667396948020725196889288859613527127923,2572472058110489899742706150655006661928648358139276144972754972445367514728362908255888280409146234206486063199444645748,5376638963953664965218640149393801945218431475934250007710553744678088876023185440347362117530202340257878149550984771446,5376638963953664965218640149393801946007685179372802466027912633343598634381537427967859496499271620653702654894920546167,38332820804573445018272193531021575062403803440023603215064366248919823634521096815456380446062902891988130051960,656327998529500117824541033861548089112266257247656551028797928874951005173527518063050805686307632870690956465256313,2572472058110489899742706150655006661928648358139276144972754972445367514728273645382739123839840690033530827060879144826,9633265390700124174676407483764174365470586362622883657878965508425908549209329743439297552816278833589237627,4679299414620781862582054874392282112109839287113260661736227949094888507915283789881100081572145155102848892,1191613929833443381265455743884410551044335205324256238591575578947935896137450254352058070667919945217917,9633265390700124174676407483764174365470586362622883290041115180099763603326717016211543592216071828108588926,9486481479276759597933314946464840801259606203316113371693676482015060116027942283490501152379036468460500863,571203541823825910959723495409214125013408116102913631229982335658337429302464065296062400114279778989954,200602162134785855818984475857304608685577465378691,12316339267171342595586071195479544009424850184843068650691937925412064676434456557314556202956676,493794722969372891074190387002207147048339229556965380673010082865885465334242653523962870026112545587145080790169513,13384332785131797636801675114822601414271058955558445563887380944421231217893925155687434788386733,271182714648640091909936496013044627379,898207642148088596028645634009222039743186573558856643912675960252784029333727317079106451496306531743692,4679299414620781862582054874392282112109839287113260661736223929653066510836898687618615073718742049475377102,33138012999511766365780322446636051135783719245243112935579499596113892833514395951383314412536204494989222586793982867650532,10015349881458749583804497239611964933707599991222918002760075285017952353006680099768993969676092242466267698609715068895614176481057364080366565371,893400986755082631304333517948306596301853298825896681877854207125996315945931268840099267701877850193194340730289327754002390578839509512478853145898891263]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2087137673581802578974129201696513025655902449716748626491117901716524778881495566079174864148175707795415714412318108547046912179592735965812776606094603348463222968977122759489422662857056032582077323643816365090106250421057078765851193992305429218887431468881051665253871413283181682170619651285968805787628722213601227280521335019047004934603527216946511358667400356930504053718083391040469327154552929996105263978321746993984776776099209324625212192771941609176546646845721275671455363538311261867722372537725566658513740827940958512159769702789821443868913473089625025206416914160817239813262760157975837764664622859055335125805128968260273275329191123160843213807926667007466366851785320945374921443837522519946604013431392985072242379039568424813557222342045443620486796188549343880436448346329163639769660580053469114283738081945263166662375350912017670745402832693859738710397441678639800575017914926527957313811951949084080917756184081166332996132080108460362577822396251991076601172821719531792779003269246688176674993060701227886316417104048005968943526267326649132131155750984033423153741585653569722114310109016864180062999897734986299972772549429014028464335964157611808623635894354704691523464385430659274710364865920809947083954546870427298917757484324086317978092638530783987023301750208152985961659957176715230909577302665415898978202203785532477485468487251334653653437053518460483070020903271810645189818675081210189445279443052867111749868218825320008229275105897929048468691227941489966909168276113753587785646972171023590180797498217373506745267475333037527159030371174523560829999423730090252307530694377834026513253563868629947622686927875364680108395636821568488107583441882884720356954133557173938924282678112713581266858575242458169091377241604325812700855436021844558157326483724655090150395562347699551912873766813098279717628054711551934268232926471461806036567802762709858612280201414745628532726018794089045617567250996769971347008918733362759722599425581369220911594645888796054582011388923108972948198111989179363082827415734452432785620032478670952633830152094404659635995907309003319768203974600578375289487775154171202653076048671741044450478459165594862312232689486866775755704509744931577674850331788890711266605749702884660270089982980508955131800084851341812039472708394132069849743069601294274907857735362623488048985536507765111610533109756086679720406240431844511634256059283942591737081423581283590699506891757867581257400477353855134688997678905502969911116988992199639361515810132384298099780677019092696939370734443772719045413495981869793704648434104272617751246896276225306185670444284584845763121131475833129466714972019890440946264725797671787519965581237569148493724787852961955515582815936675852935954092437984245270096670136380845934348621452169096472956161201148472095520544712929496424821535827127485289845991699948182903295829265951244920820146357927309238792186620287080813159639821992483494986695029662910869796191051743344980958309299779128210543714341149063473573045869243345859565128)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8511596051213531626219505734991631494633929061409101789858727102441197450761929601831244824426623,9780049302123488751419500021063507929902503288158565006414114764762442082834460623723394543739636465778407554,200601493106978071275697255293291165884733757077637,1633829685685033891208933355537636726895288384524096073689631192544332829507419046914799286411,6770979117944514928186103006427169863356473256140868790904592236205854661660740178211146941885412915890206860,4679299420636255572522553069663964088699555202864767330640332921191446446266938352524321292936249831965440141,4679299414620781960362269143853741942758753053949140600700222730607013069612862324588904079143343841060436110,571203542558079628563767870253937744284243736796543316231237378015789733653826541781243284052403780958354,9112358713289977472011631702483497185065649910845140023993297728776791766332644055641510614513817,40988224106426935040323937142941135661894694146451896659276644124249034520423493849439293756188491281459565263255746218408100,39748572687414252116775619463963124734094480100701572984360455940886495569336866955412757365696697368495313152298736743987369,74648442579271495450571068507956968140970339543515874264748752229760555776443477992575168254933317814,22149282682604647735483952634837176,13364980504385576015721542045759506945040971022011119319226,40972864334215018659286595281172667,38332820804573445018272193531021575062403803440031831340943179360812203703505633454460577909134366885173411297468,2754041431522052120456443212620828900779584936394132598609869935047530733823749689940292514576584936925904006678635985286,40290715636462367521159,4679299418448537592418833831589614288347957811847708444441106203610452266349205076842996662087741132366789069,5009572180864140007268992558835167092824711344459628667194766122868702295204581375245695469459768491863292366,611520041609461350952076912578785615372043407996459575969177694102281512538532488773724246229079082252766,41038415305643683381554538159359465730725803196108424333244083177324251226521159967139479094221075486907335555576,5084140634181785130138896961823660519898699950548179091978639015695117429159891883916722313554241441272482506813210737151]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 187951247960040221937477070640861258895470481470391244100713642192741174396951231098951176574900205327977908706204853978491343056180955947988878257646578076827355921311823803023926242363237809065787195743682803678927882583285955914889711903334850667087371308076882928021503852545596754906394454419199929758469967793191406132019419044908822121530632932440372644547474830649370986139576493912924401454222020480737312197882776314033004017900584875888357284039131818688654640277073750112490979275055430886998439840665654636138929984096417633386278839350661743713263029151662592068062602143684101651999396260177952000571115706242493528700513808119564491264591356837623172309712551796357190583375674764884445961344927893033698447655492052304474589563438845275427744589848127041413977463868696444873536044802880367481079825269219459239115240321390673367590827047882279501668834440090229860019279463895644736622919096250662596538503781264603263008850075978865269134895473169012211071060027452157615703194833043629550984233735689383169641764760710981753444480484811116580465699087417840285336810192286900327523419882208769680119408509310412197274232588360771244498816379749497796415545204761995484356737561379202630368542452405340902133135233890571490914721793156895801887214252301960315253448028565951942176773977617872148849385760474446726126005251120672475455412942585581301045981269406032293846570508964243513239229866737871205259884089824590631267676474932714500176698454884946063343334264104071218014556316914340394310362551144908614990452264149471526588141335536874638483949661681926359964051311092751415686767314300090253932769472214600819250417397022455745371292903201004122774556801932296241564655273475774864599029865519468674984747687966287000400666656211116020027951392648081571598159099606690505821278198503178083530996180474898153838717283785350276504400746797041452032500514002440153579585461947110776735940984281222908976057321701270824307587228670525571544557433827102979802720906465201411201493708379190052184179911045026107983554998562868150551921085301872224939710307385658606977003562172236166246003465305179872787532842659476641727794521256981715698660215060518306829927828324704908910436536468114547339305603555628256744241481559954447147053975288330475734314839736546645260535265087712413839980668406488807243225467101074918395263510789795278930960507772001708561764688837499789648578881780303281122893345514554956842652160598469522822947767114550359357039428673311591915467848902865234916047130642085431203835393045861905440262883484309971535883874846610216403605736939182143191813531038111033861144783009112694474714067630271124427647778396469777728522166514572463051357839941549864438499313386029317226618951427164299210664220317933571520386247083364200560957526219459226640903988583819210970918378829997623441836218398358311981859154828297)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [74648442579279950067392201242527540938970142577692819331550574274689917990795290622083584585355082397,74648442579271495450571068507956968140970339543515874264748752229760555776443480058664560900339514035,79967857157698094525043617414357739390199349264517587415034557093163168160850584214800285157742847497299269106403,817224592962509953997627059524219368111170897948982137,611520041609449131720280126287349511561506221915498202998864841535997733212946968471734618094659866573823]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 444955783756040172925347337805582918446635004004254838083936792131207685886298482091427441047894857828296307522843655988071606812771972675689466295650388225381358766710436330365505086255376578854717840556060534488422784400809570853991895061716397588869747713346896988415913156403629024458033694030694130887258820919087842355325386126991825877975532042131358666080357452943574968999516410022435813716865474410499439285537536309963668499437422224064696323566733324296825238353357627778536792980737187989447417682023937145319956046551654536450698179849971043712565033049819558081523851990390146031606679632000632983389391434186441145027294937211690116560429006330325860128003529771639135220176004315631504227622974407201832348982436837628061494252868062137689030650150938051314108537326457753478106605244230342430101577400821996363739350961127235052099316631759758051944269814865859106898349972040608210509893820063288031538172996185013002346464337427002611700396257806576981809534959008942792348715277679109022999957518865025288664831898385778668160253873052500205793572701061625060077573417966036004225400628201036702061184770525242085730070460457098559012736128048110839260545832435710945297742232087395871666310787510441049399874654962884578413773444487525197420787579546341423020058034227778119587432916336723638424325964846697851997561275525875980357472365160488801281841187030592147538548448474994092834118285535290408945098839514297404649589967353632287678700955960831163050516190938691880888637286973588530189736131987373114090038205750126018966324546580960535061235675491862840030789061100737488052230727706251425784709632236985362365356512632816037449351988208183845523663176798703291861216009176200695198874068572656197361881966996940810201876640629250974631248093421962611069932280568612707382783132364138827723907748797570703692116006135698236792912435028271567473292045204654862518628386482563692229202369616839302893185281270065718014014885726590267447647410973392394404785305531676926462714972116378706354873270791872031725574139619164741361596348809293386640019719130863397044971706673955462172673371738628387597932596094079631188429270215213579989647489673793862165068971600726193706222124895536789491118986154551974801308942151773646835142919044724247308340738452509814486441073806183767628108254837589364529488890580019299048089438761359424889487177333359487507595058803213863313397928396695784454348323326921925847224450206831761774019415337041324461728685636288642478938788539988579465024777212005570803748513977811345047411481397864189206202304034195581509663018852198224799478176176608068084779485678405686117261009851519980178560787394161268855136301662840866211127946157678823087929339112479753005483439902006544593387411489334213020224669)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1039000258166148938030961655304792518535854710772986022949461758358593640802029679091460619292,21073691100041133258692248786165814574519487349883283222199461340165103986153028178640902279284337143302821846126273323187325,36030122771129214383921640444144617572537557631599713927792925538906748731527119189887792572656446788465031625600858637581439,4679299414620782005177060623249491120901537609567274885924117904229733604067341182322598609830352637548149888,314022468031065671159174802052052783154886016864724403374799979998890773307143739560817189488254511713341130995252353,38332820804573445018272193531021671406850023966454965784166860483201917032548333822402603188832853892854597139586,38332820804573446186422705328619687450932981154091217626629839368368748469786076891420651945394580360705962261635,38332820804573446186422705328619687450932981154091217626629839368368748469786076891420651945394580360704351648901,4679299414620781862582054874392293872906497066217647190450057307588505819664523987600918999869506362437385350,314022468031065671159174802052052783154886016864697428616382077482981837588036569140119322576532874280905715841350791,4679299414620781862582054874392293872906497066217647190450057307588505819664523987583992857641124859031436426,3046561925523681042521580407299258188419777895964989035329651810330912383606798405162005962857049967551157961820389620875,4679299414620781862582054874392293872906497066217647190450057307588505819664523987590037929569155360204373132,4679299414620781862582054874392293872906497066217647190450056211328359012762247781055005272074322984967453838,4679299414620782005178552896560020440787676986116524863228520812998945211494672758568112855571555776758660241,2572472058110489899742706150655013127494986926761566928339114392539556832386416359469069036882709081052618721021978066066,8511596051213531603987424601426921973308299939741022857593678971116594081696863722737534368857268,571203542291081249072439845546139135243249256048453818418652930623481840875807466122836583877433551338681,571203541823825911954673606588550955466793686125425993256752933596069103866956083314428478100306124717244,4679299414620781870732686185136354148493214828749201363468250390519747600750317899258078950486351702311157067,4679299414620781862582054874392293872906497066217647190450057307588505828304911628206821096275416345340919118,38332820853852205650104748778383398077012119956313671700870598177345594282174056409223846324272284888999460453712,312758719854158410195991496141180465205652167367800536357717319829385203912050032915057041488445755150541106223396374463998180693,4697656369089957581846309654113991194764407005859893896983160100889955797009692770895996186987617407496994134,38483200975584932510501264974312491758914599163961816169537947384224010839268287562426126971858531481212904652119,4697656369089957573695679011043768003118676372050940429845513918209317973270449102710173533412375370565533016,573444380992426462627419789566619169610349492008902064420409657718209636089722676930601777167592081964377,4697656369089957557399391200367879312971110864775915141433766768881827968181325507875123135305681721098354010,571203542291117916717817465096662796717724521828563216009995433448225059007348513866583825034780868722011,69726994908581740775147313135407497527559442927625893087434318908454611160168748493472638593235271004,4697656369089957569621607058382209238722379682026820525568211177268603053034544332831027266444405214862753117,69726994908581740775147282377581478914755835906742883275543087392612424817613554140156814860407127390,69726994908579254037415035193461381616946730657228085269452621616292094848007464234336466480442490209,8511596058176178471335192015954983306358702781413773859940343921454952160156797101377456521198946,4679299420636255609192683970751352470959727408807121068071370554097025483518528514112368912535161156483005796,38483200975587119861321921791360841568200601022387193416715894524617212093633366915800914655552594062829707967845,656327998529500117824541033861548089015921811027130127894354705160899521177357189455803846118615767192426322986122601,2262671106080298394187659982169210717985744654960252562345776256709260760873178178164471996854006162763271639590403266944562555370867,8807605888944432684214117219939035357782347869693931292107177607811865387706819042298838049741455241460694390,4697656369089957537028035758255381771339298180031905471846152294541259615296142719708271216954399478406823288,4679299417081505889435420654024049352259087279108592720965995985438360545279985588505013581097191657609215353,1414231471002365781997730799246081510733893858975825213944415581651859208197959651223059896820359576943837434759511836646914966797714,4679299414620782005193970038342594819713569278541053277089294550378621596767010296106264435867716986905673196,69726994851541249078612895873268340826574783498497553172418211899112071787446310707537452255873711598,13720495152549590729967847175275686204250589247016338572056584995499711227486081956078214618646600981434975446924771464613695959244848624,8807608129782866974004706268267020688117319518483565699161524242622769563333681556129705552406370537665838577,94907467452017709024991555374388067868205211819805563260485030693643392195037321835513494808631534994812997762925754075090420812739854319094,52175932013132865212823395457173732800840937341807365629636732707241833176966238396244513715793995283469208289868466351415160580722320298223134568463863,1039013189845401783607103040836520115782004502598186546600637592531628764341798574009285197304,360820133009067404452422452050608337237565087657345005991531809114937426417630144334080152349840902835193666242554596527616146937,19959713518990767920715481780796922,976598434584463812606057515472718372849489983682395737028344336986492506426421796940499332405350677724667,18725530870985580933637441649966362964502039931855862321365810839191693964534597383342465678589439]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 13456567117859165077659402520927778522956526019155976861394480143704665230085877561034748801700710832150855688252878939848618802001183789242835668323552949540086031566991963649061274097564160984130584069655333539698919151792962694286134361311558707800749564611644523093605321106646641457271915862222270466368497162335589551680899961518432386094928179973173650361580582244854351944946266311724632322542163205276362149971463220671684672061183816488382079288929515400054687869788056143373637168658764326616115110276502716077113746199812628182168758478267895866954977549480834178147488449465464525661281334886496875576973650306164678719040368155437448039384338795112982561276497697898676577625406259067360743824068960515739970046953586381630503129366185631199191202052041802925090078627548305118506842278175483079945179499537145038287726670487557385218908801295246680496001300558411457380697112229868482750542360678412720275749097710318338343717232876790708458744680072362545060468140103247023880063814255352449634654090223727495947438247424736080954320605352672956444382241309105671914626961687636852739176325488749512725487255429835387361124128617926312051908978066411175365612399187210201265764855259102693051251461629685612077188922929893689457867388432319661569072351810753012019795513299294601506594929204077596136759155613814607173913450726433249130012478244894715806716214737981756548689368361028582542379872026491060167164229283011634164518741266061107655454540698929368666832823935094718138411190204216852985275787981084361634668956366608390836393102751829001949880693456952227754830050195630152710651548767233682224255705052256842198208462164210064281336718249578499591020023484622551380573045355632188765390384066853153023944264705413206705120487221719931863340099847064098770069958113627987723348832578344706195801616366059736841358990516713487222475893086727788356195182225328531792907782861275468460526246117887748287454956233187216346526354502751643123679268534655650139841028185967444459354865509187343865761283841700821155376959469976623462651155337358424055337286532108706268968120122028787535177969993391155947486737745911427154918829894152388813330240075236879951997383659482317597632284281259088275550757299646495532783214885445003572830166894201140411173794911232239931974083707387757854726918282197407887570765612335347701653702052786174012553311830212706394542242206801348859879895088980103872488105603577631579991879419584473350311456833615386141510117130328706948435011185860918926521022347899660381044902398811979560854647761619163797863079108669543590821566297255843092644657547446964150981134624309343946750812897697910918607754867592177294792397618909418111512427048430425675797515628362383078331535259514848217970327439717283877280640616184661790886208795783597942560540784967039728893372744760673930250504431057011217975654072559510614103858811384988600207817450837109270202384207716231658990345124228626183248834682462534647928089438213602154238015905585863317416490181700499754633607725886521332967820452320167541363270940888662141)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2572472058110489899742706150655013127494986926761566928339114392441468130631877693180234953961997848015467796039909621285,8511596058176178471351475278503980896340142451180620596982210013048557864474845824128569305054764,8511596051213531729969217691626942594153531629193466601951422287333527756626715123347019417108030,19960139371573945726835836705259076,38483200975587119861330069935266179540589071417303347008506198329983478521849735888808156284057781036570902642246,2572472061417403115870471708521733288465968766520270698011630041475341222068644374411781578901006577229769337411937091169,38332820804573445051667367792737058392950953872816881317453326505578623442619816241743908151314646356967852981861,38332820804573445018272193531021575062403803440031831340943146431718322286525659830683766240695431448589089488486,164834413870679574980989630409136717418,21454710843069239714800091975871149594115849849,72151925799181246251046556733583103903887126804520315951035648524148364731912790113199770563139516350948903599740,168821191800840131848027118312841257573973732998781,315254382391980565394478547254611553495830858313391943123187736235889124567768672203163469526803657734375209171009151,8511596058176178471363235412567145822437848879345565462623557745866161984260103235004372982284271,2572472058110489899742706150655006661928648358139828338615205110284248071140044948097676372990411241316025794609912332273,7542921979536258970011758448623038689944301634058453199502738382683290605762095561912571941185320520998822612936891679843618182582751276577247576052,52175931976545778334277291458240347746108497618297430779688697634403619846867585519349353701666289901146307205281984963988890444574776934192586164387839]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1748281035488538744280551800032187450406754533097906322619721057493571748516360205474478582653843576646240554309081100127104771442162903702657386872502926059921718391254795134569044334235794253504041078911021496619104868729781068294241797676786534765457053942430505747988956631787141219866940159885964010073246061256817678203462103762649692852254076931687218301089342675315710932199078050875696289092964422976285174010673178869685699643272228567118893660766934081512419123652520029068735865908794161043918145336260342074922722962891409086993647147189664199990121833661268789242761723718455584372550535671309963090554646255656636396547623471470093512372938731469074508704120267058232995618431913889273697624892433732057878072755736737704490492522702995607058169186061981784719559477229514556768913237530687758286792343747857045419082337158730094865203866323694739919492209819547395105762052504162446766385155131228472166152871766364035666826743636199814791346282004325919912971320648222793327873366237721663751729968276477500082358258999717094794718218682828046250483977269036543445075763899964197853653197503300741861860662311220632557522049320925116171967962933394241523142368694701121839056635468369597602983803240604259903222578888096171881059447145285482433045504859925719197393001388833493265318351517331664780308982421963189471418969582602953411009752875633604446772963197623610758349342311554248463556761582892756201347918904349493048687940304517660636114918957561352843358073606725935193707587937761203565757592313528878386145035136265307034924218868553395604174579074477172779485391712380627579484923226572978667404939012940387334157021703956501478938351310441924076448981983435558198966159693807437206711468787725032917532319643665587553369053175108087072393489249537445136192159391789991022132051899683444411116359397478605526177627357396926490500717962607425393193123151659391529192479683828315607803808866522948786976870651082707493552650994923605655393690502903703656919642678847168870413549371538898459847842180803702008781341462648679332757700864773306804205356166741764375753776020867760171189864535010171340740258758180104475433435565450990792098412402012318620616135235864652528046369334105365925751735720108232008438527058106287441890957315572889875256715751485039778428116256426541752680487681201758624043876320185117263753583524301086485477595956931408891473557606958924724091094061667301205522737352180396784165507032297858509420519585134446182691793677671334139038657794337830984614158204173882014992076035046529172945552726553127656361723731135520917450991492638762045820390841831896316549609960773618229949400025861257271116062297057054800588513567609286167225788882208982292472149513812196958133228169432274631513177141520930997036775554175244908995614962983853183007386512522302010386005051963467470971791091172259731987893196)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1039013190695334286051438258330773870702549553423287361909214819085754539295129089449117466991,3712298222218365823542095163289032987345895101797573551281769490570804543479202936663382564844132384357621157986748711288,976598434584463807632703645608196783871901770579615039886110973190494166902539198793773717182682465681788,1075147203240197562319443790533574018984184143666825536315578502373610756563316328416005279197878181544317,20121388411947747295182044766978430,4398208346085109177724809624529368283383158495299690628659701981149060950532912179895538845051172276994431839416914919807,571203541823825910959723495409215671247249065458079751084260874528446160396191224842703836706363909718400,571203541823825910959723525053800650845033659341519211040880659825507581530201696875906569405359785623937,21073691100041134084409992382152386905851206637968335280325551716766327223124538852621508935039502870398855351462083487187330,8807605888944432684214116916397020947512180538528008350932348444311359574734497231629659818288086288582164867,4842032543881149807660497768268582394402324903465752803224101828729642811449432441451936122063110911181153730270240817540,20121418122510461446139063028957574,1075147203240287192897230809517316265400131157974697623295576369659185569567018611583670729754275674702215,72151925799181246251046557228781257183985571726579294069288269927971907074310840648308091046424519601726934860168,4679299414620782005178055573323610654145494629110964623275732620945978734811422393756116471873404603662975369,571203541823825928366340408111510146594407874970513716571805909908543779402267320790610394953963515527562,69726994851541251689103867101000608881346720590891636582437423928402667936292794316840416408705810827,8511596057678855234923595570090317300648465101543114497798662088441998681981741223318325771223436,131243555083031928994005995907637026498716046243519391954999006873146516444611444435434575747212231107,38332820804573445018272193531021575062403803440031831340943179360812382142139647539630695460904005550195519635923,571203542558079628563889227769627598769238236460476521228004350794849337468665312056727861215839293391343,69726994851541250050014042754097646475589091712453351797296611729700964786446215207187960477677371900,69726994851541250110722445636151679941822276300688317629871825450080324825565353011528719390340137471]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 59353263275337190003807902026807043658753857959272792795511238405029233633250053788801082936988982516793129429921478108727760845252189070821200294915211701515629260167555093685490091887474957792473423654056976995231007768825651300892388246314439768341622839192856989543877398213546778507983609980971799220690141353447896024670052342490513699618599242074478206284009430199106901777157106594569400054130320464419924128272667733550609511374942629520703676977304169166104038782755859280419401835210473220654794649177341728959221349470850930683800670171754226721131856349399949018134768412277969736065385451265822556328660650056764542897047008287089587530089206988780411807546119741715329777128552810509500805462763457596292613063625738473092675608297010125229115832489370708457300341225051568582423941004147759350767546280905610389341516148463474095824703370715320316661211725284990504000697988174062603356454423650704238686176289382592733541220973135251516284547566692040545780690174641108164594772897756144166204745026105337324317695612922859531294209454648510179617336742720444976082438862266201355284375472676166898999962763253152726445260520078406586289643900129641977391950458727297138593591982975145609418571425767458929510018917598761603637618516482420562891726468238628559530261689691002497584029879857149649087649670867410196648177148197564121173638006182877886099763273151246886634807683217960556574723725491262892539055754836757930053744513540295260342701472477604118594588776075349999543023711397859667857446978315537841383347373302543267864651216047062120650822396699838265082261609745364817910466759415185193660503660280823315833974647783639153810803945070783070405293566542412932659342462831227040974880566119424410332792038628434996266767970178394525523785689043163005456292846308491143937429055195127106630731386225453576172711087141049541873188981246218272578607855416499499438308206724849530850476379085001905508546480318708959614955608240353966047794530762484327764117154602799836904640850592536427011651312608390746317584173870020299018971799389710146023576101796440678639255207162566472246214647695821596901830081122358705815146996498568181882041957051256455865528556259764442843908555392518580610367902767188282890890434928476342620794411270983159559376729362002412168743685838539745706957808235456693410849282086711843664408420411041639723157319122903756499505586072458472492587575655388049575726798023990042443954230745850063466428827454496742899627865203917520993373377480297169354576962186305177496265633596888203373742885110093683764380162899041351598083525386102404187736048091384653764181295291729746481190299308795769411901999793239071262314421067116191348369911601327864190128026661461905988985560544244827185984808384486182229960031894202324112810515364468085443483404973249856485436118692924661147975081454699980819708780367812833349552501977885843208)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [126832664776050021639913433315441732010732804015200679446552162119027097223008555714593484]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 205 s25 16896 (Replay.Compact.unpack 205 16896 3637289811882167472397381275297615041532975686155152009555377942242864680051262854808215185734767894342216784169049188603109156091069073693065915807313278325900932661971937850078746202635471456810327495223838402180296687731743502973674019519425396857319781519155618201559568658831858388459305847679243471857727052261735518359249213453095931048245133661494198396153025368823764624855922033591816959674009729368530382730748331985992239230292262595246846215747473784784413307259010754349172774060218642912455688225927124398489104711970425233401044404432461660296816208926067750371339697346110340687893966613873015072411678927754433790682759343450699636885678015761028422608581925804154672115062844827505707248493402571281488539896972739958879628126309359536736809862758201623825960149540055582928918440503667866758122796302040435717866877709267312758737639556288436227509829653486857348880120179776432342357099683259529119761756861136545069029471597033038094451222864841171321827230052088252092357249967326539215833755070710784543113698994766348575130038179450394103929200674569083914255271805230134550375960594749935876063954929)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496079358523999198834753872534903431529391718685474824 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17100
  rw [show get s26 17100 = 61514547676923695490278496079358523999198834753872534903431529391718685474824 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496079358523999198834753872534903431529391718685474824)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496079358523999198834753872534903431529391718685474824 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496079358523999198834753872534903431529391718685474824 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=52 ∨ z.val=73 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b26,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b26 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
