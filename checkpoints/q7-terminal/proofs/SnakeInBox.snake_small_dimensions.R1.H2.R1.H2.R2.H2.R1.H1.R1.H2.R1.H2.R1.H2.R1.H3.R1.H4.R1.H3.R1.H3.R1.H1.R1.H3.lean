import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091))) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4260103))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276487) (leaf 4309255)) (.fork (leaf 4342023) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 14844279480323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 18143082831885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 31338296188937))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (leaf 35737953378329) (.fork (leaf 4227353) (leaf 4260121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214097530891)))) (.fork (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85214231748619))) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 34636696870927)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 18143888220177))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 713101823203226734181224775696)))) (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4325665))) (.fork (leaf 4342049) (.fork (leaf 4374817) (leaf 54428308889603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 30239724216359))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284660587363893002246))) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358439) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4309293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96214716899367) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 65424767508519) (leaf 34638307680295)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (leaf 32439015923739) (.fork (leaf 35738222026797) (leaf 33539064504365))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956079) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 70922862583841) (leaf 70922862534689)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (.fork (leaf 44535388905541) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 47834057990151) (leaf 44535523123271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232641437767) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 57729259970569))) (.fork (leaf 57730333810761) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4342089) (leaf 4391241))) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 58829979623499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 51132458639373)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4391247))) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 50033618231379))) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (.fork (leaf 4391251) (leaf 64327135158293)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588))) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 51133398212635))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605909))) (.fork (leaf 68725718605901) (.fork (leaf 68725987057741) (leaf 68725718556749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 52232909938767) (.fork (leaf 52232641437727) (leaf 4366867)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328209031237)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4260199) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410734484999266664488) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 59930564993069))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856700463))) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169006) (leaf 906244044492249402425136169038))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913457) (.fork (leaf 70926084153393) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 65428660183123))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 63228563054643) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 65428660084791))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901563) (leaf 70926889607285)) (.fork (leaf 70926889607261) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)))) (.fork (.fork (leaf 4227457) (.fork (leaf 74225961426947) (leaf 89619124215811))) (.fork (leaf 107211310260227) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 970605443289509498214958530568) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (.fork (leaf 114908697059465) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525670533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4407703) (leaf 4473239)))) (.fork (.fork (leaf 4522391) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (leaf 87421577486363) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4571549))) (.fork (leaf 105014032031895) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456871) (leaf 4571559)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 105015105872015))) (.fork (leaf 131403384938639) (.fork (leaf 105015105675311) (leaf 131403384741935))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 97318524526737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 132503030833297) (.fork (leaf 133603213615283) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4522421)))) (.fork (.fork (leaf 4571573) (.fork (leaf 136901614280873) (leaf 138001528610971))) (.fork (leaf 103916399665325) (.fork (leaf 103915996946589) (leaf 139100905971885))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551768223)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020))) (.fork (leaf 4473285) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124114240803434059977488121926) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4587975)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4587979) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (.fork (leaf 140203773386959) (leaf 4407759))) (.fork (leaf 4587983) (.fork (leaf 123709085573321) (leaf 132505178595529))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776))) (.fork (leaf 141303419248849) (.fork (leaf 4587985) (leaf 133605092925651))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 134705007206549)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641107669) (leaf 4473301)) (.fork (leaf 119311441649751) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351))) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 141303956119769) (leaf 122610379350171)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4440541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))) (.fork (leaf 4588007) (.fork (leaf 136905372803303) (leaf 132506789404841))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 141303419363565)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 135805995344051) (.fork (leaf 136905641320661) (leaf 136905641320629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204310323415) (.fork (leaf 141304358969591) (leaf 136905775456473))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204310388959))) (.fork (leaf 140204310388927) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4555263) (.fork (leaf 141304358969585) (leaf 141304358969569)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 118207231483921))) (.fork (leaf 137998441078801) (.fork (leaf 138000722780211) (leaf 138000856997941))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211794886741) (leaf 138003138699351)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1204363) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 41 42 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14362001419))))) :=
  ⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11678146606))))) :=
  ⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) :=
  ⟨⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13825064995))))) :=
  ⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))) :=
  ⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 131952670539816) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766))))) :=
  ⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 131953475846196) (.fork (leaf 105565330604086) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13825065027))))) :=
  ⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 117661971955796))))) :=
  ⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))) :=
  ⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2727947) (leaf 3022859)))) (.fork (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4136971)))) (.fork (.fork (leaf 4137099) (.fork (leaf 17650810896) (leaf 18858770448))) (.fork (leaf 19932512272) (.fork (leaf 20200947728) (leaf 20335165456))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 2 0 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376)))) (.fork (.fork (leaf 22885302288) (.fork (leaf 23019520016) (leaf 24764350480))) (.fork (leaf 25569656848) (.fork (leaf 26106527760) (leaf 28522446864))))) :=
  ⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 1 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475236880) (leaf 31609454608)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2302099))) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))))) :=
  ⟨⟨⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 62 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 2793619) (leaf 2810003)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20201013272))) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 20872101912))))) :=
  ⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22348496920) (.fork (leaf 22482714648) (leaf 23019585560)))) (.fork (.fork (leaf 24764416024) (.fork (leaf 25569722392) (leaf 26911899672))) (.fork (leaf 28522512408) (.fork (leaf 28925165592) (leaf 31072649240))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 37 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34293874712) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059))) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2531363))))) :=
  ⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531491) (leaf 2547747)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2728099))) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3285027))))) :=
  ⟨⟨⟨(endpointC h 16 1 25 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 1 37 0 (by decide))⟩⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))) (.fork (leaf 18322096168) (.fork (leaf 18858967080) (leaf 19932708904))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩,⟨(endpointC h 19 0 7 0 (by decide)),⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22482845736) (leaf 22885498920)))) (.fork (.fork (leaf 23019716648) (.fork (leaf 26106724392) (leaf 26912030760))) (.fork (leaf 28925296680) (.fork (leaf 29327949864) (leaf 31072780328))))) :=
  ⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 42 0 (by decide)),⟨(endpointC h 19 0 1 1 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨(endpointC h 19 0 22 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475433512) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 18322145326)))) (.fork (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22348677166))))) :=
  ⟨⟨⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22482894894) (leaf 24764596270)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (leaf 33891401774) (.fork (leaf 34294054958) (leaf 18322194484))))) :=
  ⟨⟨⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22348726324) (leaf 24764645428)))) (.fork (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28925394996))) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 22348742710) (.fork (leaf 24764661814) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 31072895030))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34294120502) (leaf 17516986432)))) (.fork (.fork (leaf 17651204160) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (leaf 19932905536) (.fork (leaf 20201340992) (leaf 20335558720))))) :=
  ⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 26 0 62 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 2 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23019913280))) (.fork (leaf 23959437376) (.fork (leaf 24093655104) (leaf 24764743744))))) :=
  ⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩,⟨(endpointC h 31 0 49 0 (by decide)),⟨(endpointC h 31 0 50 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))) :=
  ⟨⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2531523))) (.fork (leaf 2547907) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 1 25 0 (by decide))⟩⟩,⟨(endpointC h 32 1 26 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2728131) (leaf 2744387)))) (.fork (.fork (leaf 2744515) (.fork (leaf 3022915) (leaf 3121219))) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 38 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322407502))) (.fork (leaf 18859278414) (.fork (leaf 19933020238) (leaf 20335673422))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨(endpointC h 38 0 11 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 22885810254) (leaf 24764858446)))) (.fork (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (leaf 29328261198) (.fork (leaf 32281051214) (leaf 33354793038))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 41 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 20335722580) (leaf 20872593492)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 23020077140) (leaf 26912391252))) (.fork (leaf 28523003988) (.fork (leaf 28925657172) (leaf 32281100372))))) :=
  ⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 42 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (leaf 34294366292)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 20335738966)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886))) (.fork (leaf 26912407638) (.fork (leaf 28925673558) (leaf 32281116758))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 62 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354858582) (leaf 17517379696)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 20872822896))) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 28523233392)))) (.fork (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 32281329776))) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))) :=
  ⟨⟨⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091))) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4309255)) (.fork (leaf 4342023) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 18143082831885)))))) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 31338296188937)))))) (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (leaf 35737953378329) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214097530891)))) (.fork (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85214231748619))) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 34636696870927)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 713101823203226734181224775696)))) (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4325665))) (.fork (leaf 4342049) (.fork (leaf 4374817) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 30239724216359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284660587363893002246))) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4309293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96214716899367) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 65424767508519) (leaf 34638307680295)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (leaf 32439015923739) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 70922862583841) (leaf 70922862534689)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (.fork (leaf 44535388905541) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 47834057990151) (leaf 44535523123271)))))) (.fork (.fork (.fork (.fork (leaf 52232641437767) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 57729259970569))) (.fork (leaf 57730333810761) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4342089) (leaf 4391241))) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 58829979623499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 51132458639373)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4391247))) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 50033618231379))) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (.fork (leaf 4391251) (leaf 64327135158293)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588))) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 51133398212635)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605909))) (.fork (leaf 68725718605901) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 52232909938767) (.fork (leaf 52232641437727) (leaf 4366867)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328209031237)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4260199) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664488) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856700463))) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169006) (leaf 906244044492249402425136169038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913457) (.fork (leaf 70926084153393) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 65428660183123)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 63228563054643) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70926889607285)) (.fork (leaf 70926889607261) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)))) (.fork (.fork (leaf 4227457) (.fork (leaf 74225961426947) (leaf 89619124215811))) (.fork (leaf 107211310260227) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 970605443289509498214958530568) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (.fork (leaf 114908697059465) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525670533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4407703) (leaf 4473239)))) (.fork (.fork (leaf 4522391) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (leaf 87421577486363) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4571549))) (.fork (leaf 105014032031895) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4571559)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 105015105872015))) (.fork (leaf 131403384938639) (.fork (leaf 105015105675311) (leaf 131403384741935)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 132503030833297) (.fork (leaf 133603213615283) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4522421)))) (.fork (.fork (leaf 4571573) (.fork (leaf 136901614280873) (leaf 138001528610971))) (.fork (leaf 103916399665325) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551768223)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020))) (.fork (leaf 4473285) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))))) (.fork (.fork (.fork (.fork (leaf 1124114240803434059977488121926) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4587975)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4587979) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (.fork (leaf 140203773386959) (leaf 4407759))) (.fork (leaf 4587983) (.fork (leaf 123709085573321) (leaf 132505178595529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776))) (.fork (leaf 141303419248849) (.fork (leaf 4587985) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 134705007206549)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)))))) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4473301)) (.fork (leaf 119311441649751) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351))) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 141303956119769) (leaf 122610379350171)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4440541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))) (.fork (leaf 4588007) (.fork (leaf 136905372803303) (leaf 132506789404841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 141303419363565)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 135805995344051) (.fork (leaf 136905641320661) (leaf 136905641320629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204310323415) (.fork (leaf 141304358969591) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204310388959))) (.fork (leaf 140204310388927) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4555263) (.fork (leaf 141304358969585) (leaf 141304358969569)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 118207231483921))) (.fork (leaf 137998441078801) (.fork (leaf 138000722780211) (leaf 138000856997941))))) (.fork (.fork (.fork (leaf 118211794886741) (leaf 138003138699351)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1204363) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13825064995)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 131952670539816) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 131953475846196) (.fork (leaf 105565330604086) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13825065027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))))) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2727947) (leaf 3022859)))) (.fork (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4136971)))) (.fork (.fork (leaf 4137099) (.fork (leaf 17650810896) (leaf 18858770448))) (.fork (leaf 19932512272) (.fork (leaf 20200947728) (leaf 20335165456)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376)))) (.fork (.fork (leaf 22885302288) (.fork (leaf 23019520016) (leaf 24764350480))) (.fork (leaf 25569656848) (.fork (leaf 26106527760) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 31475236880) (leaf 31609454608)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2302099))) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475)))))) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 2793619) (leaf 2810003)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20201013272))) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 20872101912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22348496920) (.fork (leaf 22482714648) (leaf 23019585560)))) (.fork (.fork (leaf 24764416024) (.fork (leaf 25569722392) (leaf 26911899672))) (.fork (leaf 28522512408) (.fork (leaf 28925165592) (leaf 31072649240))))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34293874712) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059))) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2531363)))))) (.fork (.fork (.fork (.fork (leaf 2531491) (leaf 2547747)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2728099))) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))) (.fork (leaf 18322096168) (.fork (leaf 18858967080) (leaf 19932708904))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22482845736) (leaf 22885498920)))) (.fork (.fork (leaf 23019716648) (.fork (leaf 26106724392) (leaf 26912030760))) (.fork (leaf 28925296680) (.fork (leaf 29327949864) (leaf 31072780328))))) (.fork (.fork (.fork (leaf 31475433512) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 18322145326)))) (.fork (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22348677166)))))) (.fork (.fork (.fork (.fork (leaf 22482894894) (leaf 24764596270)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (leaf 33891401774) (.fork (leaf 34294054958) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22348726324) (leaf 24764645428)))) (.fork (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28925394996))) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 22348742710) (.fork (leaf 24764661814) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 31072895030))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34294120502) (leaf 17516986432)))) (.fork (.fork (leaf 17651204160) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (leaf 19932905536) (.fork (leaf 20201340992) (leaf 20335558720)))))) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23019913280))) (.fork (leaf 23959437376) (.fork (leaf 24093655104) (leaf 24764743744))))) (.fork (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2531523))) (.fork (leaf 2547907) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2728131) (leaf 2744387)))) (.fork (.fork (leaf 2744515) (.fork (leaf 3022915) (leaf 3121219))) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667)))))) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322407502))) (.fork (leaf 18859278414) (.fork (leaf 19933020238) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 22885810254) (leaf 24764858446)))) (.fork (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (leaf 29328261198) (.fork (leaf 32281051214) (leaf 33354793038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 20335722580) (leaf 20872593492)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 23020077140) (leaf 26912391252))) (.fork (leaf 28523003988) (.fork (leaf 28925657172) (leaf 32281100372))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 34294366292)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 20335738966)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886))) (.fork (leaf 26912407638) (.fork (leaf 28925673558) (leaf 32281116758)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 17517379696)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 20872822896))) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))))) (.fork (.fork (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 28523233392)))) (.fork (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 32281329776))) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,329669314667782341886561420658827857929,20690524044323148489539790337413147,186104251986542214890497126556064026652,26611551472501694385986224773140513,20771693305280312827445610525757475,2535586541190792238241093783588,186104251986539797038821883895200616486,43974660955555465882030788471492647,4476666847251496850742612987944,204715715923834479875035254791665913899,26611551468874179003327384360587308,180786690887054981592196098807461842989,22717804197570936019325552790081583,2795589178279578608743152335584827031729545696354209435699,43567507215594198805125342282715189,42512821916204311943080085215842364,38944762048520955777485351886524479,180786690887057399296261342489443831873,1851276983629407728684592083897777163898947,2466242550864079988654623821897,16227383606804815303860664960028746,206045106109574001498458168018311352395,180786690887057399296261375476134842445,32886730854116157514563312765433374896712696565841,4496476306026850073976747790418,29856974738307891843248747082846294,25151990491887668129870123727786072,329669314529127012267222960764056244313,22717804196366732980586534314741855,180786690887054981592196065821307703392,204715716399240931661029344854877540467,180781498580256658232740009300354928757,43567269502090665129625028923592823,1481004571746774251303190768474697601945721,252573765581478272060221599536183152764,18905008394421788279857775110262913,186104251986542214742670987781759832195,196739373710084838569004015051107209348,4753999269073820604872522731653,22717804196366732980586532435136647,145237708936,110339657866,3644650234838908657026756776075,281815159004971260743622292214492958861,3644650234838908665822849798286,24989711405599679413259709092335760,147387617425,42269670743487100654289191162679444,29856974738307892383682901658996885,2951377208353343733151826251927,129667010713,139865002138,133428187292,129667797150,146311647391,139864215712,142013272225,25963385923326578785330459764068515,3644632100508856551023087980708,42918648374063510722972253082226854,101030090274871637800221066389944144039,3288099320137791868688260272296,3288099321908733349556975440041,1484759985806680735895459857299617038740705919328587947,3268289863133344097525284802732,232140323415797669238149294,28337441763843861024944,1393966071032206892330924618769496099524786,212692057929625910616795628322530791604,212692057483891333409445156183183167669,2700651025758472944737219356782598322393276,69726928158986868246707224722587641113096644491476304278407031132193225303806848274048016614305141004,126832543462995784482452669336541634179425979979741685761984382144133622492759019042738460,26611640623527778859129845882032413,220668398984603230484223859161219600672,28336847139157318603041,289791906223162394432705172794662064418,196739374274607258476056057037340283171,212692057483891333409445140783845380388,212692057483891333409445134186775613733,212692057483963869696491774885640048934,24015492156778941549673108508283176,19229546761166655046053559698624833,3624840776063483376198047175000,27720770212353082725085419213537627502703719305483621005190686492986544539,24015492156778941693797094019338652,168167544569223673920842429370067947933,1644360053834124851057981014944967000494494,947461101360763281642352238234189933482406,196739374185455023761037313553412002216,24016036828635119678110564402598314,2613538739826554217584541490826308621898180,220668398816224041590374481765507568069,212692056859957463318255550433474908625,90987041401024845605828176366594276238335977886179,228898022153345140577700495934590006724866717384095169960491869688893500658155,28162481978542656880866707845755318933520384619135139259655154155471540722,126832543344393018455490275466697211732064288293010784566264176423365690388233670758011391]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 433358272835618542159428216110618858409465079108120303528396427510011530757020685709132609204098214186841661288344196222902313739541825404555223004498486440760302876318211829155564337358048944197988684606377928254650371636139373411220367759892369856460966001168849608985527464219184618760528993421967087778224830146063484100376840398374416633453431734542642488552724301326474334011418943879078346042500341893781474672309770082617118453568678240054439428554977777311864690367831072521145694889269894614908009243611005318935294273946544178532210931631651555610273414252327566389289287547748989113443008967339267193676220878716620312067337566035242959696293183540811612036275991030947755165572712395119772766695281641262258679024598966658367419540277036060518725143145265719297743530038837859364354169263031873519834397694502022909368228315987703322521291739443114866275283415570030781082266065826432234416573484535034750539296100205457044637071616882053483080805331504845956210725397517173014553084316133206089095486212455390467080889575080008349092217591232632998222157634288169850194524280094967921614380332820456049359693123425500537163606955153244634396493593986976414136153132088665811991199105320869856607430349692061704556178161041856959745278017327320052133242706621213001840991505059380286448507856576451821415307025282259075805595189336635687188591874944414819276697762939066542421013062797680534450809473657412791513130194569861300466327515691004148898267592656071603087643562886831769479068275972867297016109272720749860035749907386111753299353086177255990118922176318665074586734429651882360196057872029949475863395812128715477548777017242496419445493829347254179374474590251314524188428530820723490781819315817197827285994463615080669516070546827153117254016249934755178018620246657516214461351085015300354529020070390531672854268984413845128887074826200801250013350892580825467495413522582975974477450491791521255363669178609914166543393945701650301197334330710245648482445604789310166449048340379669995297924123371257297588195320879470406857897551626242135104791191888897413937068844884150533746659000707065422932368826619618275934827348935757915408717055737360018106262554237519782262830590730431939660800034497417625745360178461297806277396852933989560979747937008773966941438458027519093097650800929166683965836238973217233929204255253992243534300271213912138541930126532456533925744686093025186048577946926308597266149841697420315737299095151884844960159651533830057085701709443973960844117613403766596680130633813407471769248003301481079116142647499424888531514280617199889742364637417063242068409426056390244049842267859875952212114417257847477211900954228282406423289677431192249527499893842408284648463333810138773400670236753247878980697724780065930419182892001484212378184699774575890668840305139115747242823474001340859598186832843376472109242582847170094545429610973916671748094832365964759865843801921703986892425092944591569755736376917724515048833919233763194948925381105714633888529729683359930197758512253258761794097337765734498900512298052934860720043840376316384301235449817114648567940340145710454116957921716952282994167903230406346515698711499375181447213049448590)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [329669314608361220000863099292069925382,25963385847162776283964542435725846,2177964678688214697677821434983189379027479,165508114913033589042080036710906237600,265862476172014914599720371987679810412,69726994941171829658655660310272035890561520559754702152268792449780730556249454861659370464835900276,2341300876828104719811334990829858818790261,43162096766047774152942870219264886,24989711368122979023220606944547704,8511596062154764362628864783968754381172060615204431415071874078342374335479670035123380800295802,69726994941178294860728987536620055859787429230676008082229070857821524827724183075387419532627907469,4679299420635788317193889130592243859582811966877782180097113684937816448845354277432451114245601847184299005,10397647098710562999643889638483394786240169297539261535231]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 508708530347381656923964183170927869883826432262252906175207633271511200327434098683009800251275445311382647920946807403063280276469577456161256297764666079097619066748911319815957904088831487397000718022116029818174090356010396460957977411023600180875332608403659867405418288189970427920396657712385370832940864761291615291451964310093310889210924102526948161083477646793715247212502923972824442177240504083399830674168133324384687038467456770130272394690620116302028795675055829816551630638465434594997825664575198276259042778315247817153794380316215396075654550016219484857614334434361493272811926853799076455658058885198757074521917518092369685013763709803136864722501822700474848906111965025672567283729150344087859946856043400041591556409376429848636814467247713212959475027001240997386739900760085530713645349750983945317343435721773924278292531623470408540867500754583371893807708704163693635956247049612578864604963578482327627519428675115367031369500426587424188031036152219088197604505656629718743026124378741846111500266166708502467126068673655820627098981747185964642236043317619962051326896328264526873353972200369926964373923803766230833536246170766909639210208539872218522798041575352608522611768001622181068340370064012258035130987645296027257338932460322282045891349546385069501986602864863136863232507812175642127912451760674295702823865493211176752904084657626020790581049464234381874025943161858649042871866399772469114751896825711954661251633929378340792847369949319543168893629768757695537168756522217390816943384511868878344938336518963525117472880424789480877833308198493778817165675646586631498519210219164370825086590963849360342437008224151594389794099627456043939981018922280122165057498228148345387043971908720086088819349399617263338762855858731368490965186311073081254992493668505844962712804646370586393450524048311142908216377948783636059647281071451422491638477175696344966631998293914551263917625024457206319397997313519748468215452703816905574326628840781004992077703435735348547620317433476636291018354303642869904766466029315682601704637627271253012254034510037745189344040150482221031920497101952705672423951070887700625707599143161336434694835404507704832206946878910149287030721015053697227178306397052776131221327185192269605340081925425439880993785112117920216512191169120849776228274786092600805127489831728821500558543599776121427753097586685212495629711788730181350689157507308826259366551279666252675696404181493307162220460276984559982600585561373002489024269157357748704282133761651020000075073981006165263120913789435421613014557836284053033267798394217068255263439620167337750970065362846249290525233074135630371751814612092848640757272988677860703649522861150192926902541414562587052091115304939607981393857676463230653582178066013032586619652738636079962576783544)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [220668398865760987745790957904384791576,43242750948432238402841872903017498,180786690857339584946068513693184037915,40242836255903469238386607994999904,285804709538530755002259443106014762081,4199373111202938668743448073314,34401432955729768821830085427598436,204715715329584574506237204186199102572,265862476172014914599720371986606068845,22068687928586473165191941049422958,1414231471828746273086999965950646788281549925539361369310290599817335363339306392241026453123761865574126503973873247631274886141041,2911758290802637286683556648051,2341300877963929563555027474510490168104052,10544766670267242479508822560052658959946198951089966421110,22717804197572706780649241734026359,21073691127132568852409719913462501577743092685209110809964599181722962260122425507208895712838123390475134420463138589742203,172635677713470004038940425531084812924871415277233040278579405617241682520200299053954909447617694167315739189827768947910481020,4912455596463784758257670165630,2911758289621937579575088452735,148459852930,21073691127130314086371470448388588057019268333388943869717509168956051750657734172997901727192171891048453592733918911632516,38944752137747086360565000124241029,180786691213871151963536491380830639238,34888101785837554388561591848637575,40891863459700451058728490971698313,334986145461866095073265998020944336010,2341300881777161219535163002771723456517259,22068687848796335998934887491474581,41657524977320113908159717963498964063937754141849,32453915510862602248077773164221595,285803329997958016003047179914728379548,827662427258572401453511522205702636180638,42594189297145527381072347183256736,10571685798811832135266496494737955437580620965,47610640322985808444191878832159737917989753253670794126169258,1312278361954264338717196443522416666481839,4575714140242945341170752361651,159519692466975041696094689461447201975,4912455596463820795857493038264,29856974723800339286011030179058875,212692057454238801643915383324452230333,2177964678688214697677821434996383518561470,256314706386364248303080639,258732558061622304208327872,11106996269626630678731362891016902063950140612,1508725689655709113839715823289162686991541515308504263,220046931581717402281055432,44542568424457712653901311507502282,113278777098418822272698911679437475072252835992782,19310735824332138836455026089268432,127620898381083098406565152044679435479,23447356888771741744569669006988508,478950532729006328413018994343735838682428207727449311,41945152189828673927506035142104288,909406092319129681315980221571098648953283570514223855596460733725155807961191739683428337540462773638375,24016036850396227171037260188620011,204715715923870748239973569215937516782,30830530399281991810323858977592561,2750177871313424771401128614691819050581946780747612319514528101962999,4912454387537965143628763895034,209169109764028522096760060,82523071487762040083441985133174361594129697356573718440205775418964748499848989896494296893676783509880073983230,38944762048520955687408959950427392,2572472061417274668741596074588546298884868989441446305882263287358429366131101958482311439756069602329563298422224688387,26611551472501694331934218119288072,29856974723799453788243500499113226,2674044785497858175912212894987,24502874109260193320881697697502477,24502874146735860711267074377717006,21073691127130765043259019093404715352274491776783864906828139437079275695182285310557895803289065176429050572859020719265043,47611228759372615092384043643709208577239555273195817930593563,220668398984582678007402633110841857310,3451292825471924991159280736175303690763932222084598039012925027947820,220668398984575424452448907742681634093,22392612138036380899976930207601966,200734117808355358642840545602935657776,40242836263157024156072184019195188,26936099741556029352577140663915832,1312278361954264374989103517026549001622843,265862475865002157194043504385235359037,172635677713451532995334910046064132966204886702941300765147129865292416945203705753450779073073658767375265177886387113895761217,180786690887057403723516010550748517698,2613538739826554217584541490837301052052803,17841728735527874296977162124257494840061203780,32453915510862602248077773164025158,42837340469862738669863241236419917,41864517720168846701602688316085583,5268800961895575607762986800464,43486615319706200879726026239841619,82372764762464514756857070310737547510174756137424337373857135246019581443519344774638747910582018417269577717080,82973991663654616063196777343515617789182930869944867260758201734731826953948684536165454854168519205245753070937,45110475893359959425771834543510875,45434994447018386152554990564087132,138791064925,138791327070,138792375647,138792113505,138792244578,138793162083,41944676733798531495709248820712804,41944914447302065171209562179835237,139867362662,139863954792,139865789801,42269195287456958222492404841289066,42269433000960491897992718200411499,145238496620,145237448045,145239020910,145240331631,145236923760,145238627697,145238758770,145238889843,81320617685381837470762571067618221036113347891532658666403642441540257478990310373440883006503781933927723275636,81320617685381837470762583003375924521910450355513410071780268890773151800268000191967010759305642038311270847861,146312959351,81921844586571938777102278100396291315121522624053188553304708930252502989419650134967589950090282721903898629496,44218049870799285927118155486926201,140937827708,140938351997,140939728254,140940449151,42593713841115384949275560861865344,142011307394,142012093827,142013207940,142014387589,142014453126,42918232394773811676058716882441607,42918707850803954107855503203833224,143085311369,143087342986,143086884235,143085049228,143085180303,143085573520,143087015313,143087080850,143087211923,43242988661935772078342186262140308,144159053205,144159970710,144159905175,144158791064,144159315353,5318318563466990818758951769498,147385980315,147386439068,147384997277,147385914782,147383948703,147384407456,148457952673,148461098402,148458739107,148457690532,83124298388952141389781692165952431873137872089094248327106841907676994010278329658021003837263284297856249337253,149531694502,149534315943,150606157225,150606615978,150605436331,150606222764,150606419373,150605370798,84326752191332344002461106231508572431154221554135308100908974885101485031137009181074417724436285873808600044976,84326752191332344002461118167266275916951324018116059506285601334334379352414698999600545477238145978192147617201,42269848960903835281478738002482610,42594367514562262008261894023058867,43243404621879115461828206064211380,159518069715737120298897820064782914997,127616597381139409817474135336864093622,42188739131948003989034980151104951,41945350216704183943947613135672760,42594387324021037397513925176825273,42918905877679464124297081197401530,43243424431337890851080237217977787,95715287761353864572294872056528606652,127616759660223279954587549687678735805,42837994143311386508185462827783614,42270086674409139736314939791775167,42838013952770161861408697499456960,41863963074673623860926996015355329,8762595218031459531729805416699330,95713178291731974308605838146675283395,127614650230198544068040666104337929668,151547569558994949788781544544769545669,42189689927937241304551167257417158,152876797574589324141926698456850830791,43811946032154885476094455557789128,45191149885203199064922868645238217,130277650313516863535089566612413617610,130277974990531682693623483478663370187,44461220852975272587126889360790988,44217831937731452542039522345358797,45515906152365159449172146427663822,45435034065935641765066899723589071,34401264526974030852492955592594896,40242836246231619887554211526120913,7963598398260086429053409795616923575760158722827102421429713861872983481639090768921362138199672253759722962,26936753373896771997326899487872467,70047613288067438477523189309497026165285517160718859498813535327624308498551583445039855257256754145550498108884,36672854840490146402280107889759701,30830976061325863755319075576124886,2931508511770125558515583161815,2931578632419250345192301827544,2931520601028285667213412931033,37159692081219339868212979138926042,26936753373896771997313700248065499,32291636424574613711617968346076636,3763492480381300689683561190877,3644650234838872628229737813470,3624840776211147409582806472159,3624840776211147409582807520736,4753961791930654664802058638817,4753999269073784576075503769058,4912455596463784758257938601443,3941850147122770305940413683172,3307908780684068547398021354981,3307889435804919377075756275174,3307908778618033211142551573991,2733473164185317259833700914664,2931567749578026538715247285737,2931509719957967308410813945322,3882421770796710636236935665131,3248480404358026903089242707436,3248480404358026903088705836525,3347527697054273456135469602286,3684254645279851767947855533551,5051104882929962842485103203824,3565412400770423373424913290737,4575694797429831507103957063154,4575714142308998702820923479539,3288099321908733349558586054132,3288099321908679299764377228789,4753999269073820613670764811766,4753999269073820613670763238903,4575714142308998702820921644536,4575714142308998702819847902713,4575714142308980677426222142970,4753999269073820613668615755259,4199315081582879438439014733308,4199373110022220940639400629757,4199373111202938668743985862142,4912455596463820795851050587647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1482056351160974629930145329749386023592869452263064392270756815273055265349296568014770762698720486000822036228950751570931838637318224789801128729073522317284605563729183504833993728885468388646779230951905408617596916188711939041058778092656801388899764180907495643719589654751162044611296928706764519838959170063487957396761868890829833152108183609907289037524530194084861185433092014237592251701485693344554486889693431937708351256530399167818315566976576933794715202957070333136400058086258264915989053534455628492273328462413193676831190331827252701882903264327234200235421661774847555658250646892244552310412104403760827203434667643761958483071115960145905682247230218333545987229007584911682556125115939263883806445258643427161727213254905611156695238675825388912701452829688939470528680400126310005715383237625391539745362538797361639098908695954235290333680867402021584741793836964602467087482442021174126159969376375871573551883140163991725330711643760317646815989639543788967471644660406584655649116772144575305176324036944327876774806032969450896840237440343170315614271108153661132127116514556313661658293952696489748739497091250305328330498470070644986333984602921034309407698223671845719885771462822275679160206746442092186829343258101887777991502380378241044641775160354246419998414416790049165628249001682818053261337518272658267720482316465944556241380606931732221061963616912852141758091093400381692691667053521690042261142643170744288101125979031565112873107403540969286969674814176161348995824613210226724076826260282857927672820860144196291798477586060244234991323268500460179628824410981404051246866657165126709613689754738329552327023272524565576322497381162484973056867430746287324569255300684133294555750432051540444762521069787168027000982250385441708512088703531815647125931816590492959037629193061323575750363192610245148393693265273491950856609492061236207166443885078391542581994453574921100595447407380715278897401396896145005491351765689549750277422655775872680090131903942372381331064788906956388188556600165543544474105976416086196951966910209725784272181419520071644899520968454752038963174289421763017039852401698628833276997665294718820424736008944968854844079395770887017945752751690964892358899157753751381972183221366420025503596121031432574278516420767524239704502805822943636596961042143746634167174230177927393352327476136035995040825163496891827650449522719449163619254438779058005815028881527302761008779025867990660927717890283647516970279805042445814846414787404753835892680052837715599140602919369327862162379962728464072390722826843692904408396792918697284295219556818010463942175693058004065022957432178587386353569251746415155671775541714143429661842773605042455620639492937835646352422693840144808354497783772645428106836784832866533416000518702250199196874164928542606279214174929684222115360157366938950544666763302752315297655961593437788386284190586488139438418899397621375022229606071525501858039127132329079777584557989807285353066361140440606771318874778598923140182051830373403460987022768796846630208097205943651460697444668897418792347463780484590150061670634749308981699280364045770071451213753202491661524834526750965469630284556451898356651301858998178604053814525162573654348276327717542009988440383676873908533692933754370351091846958593755576989652308895227966829806969694278710704366181783141982576319783645711508532171690783897195085856956257586499024734229360982848554778097285415964604992916334614155731143654752314985692358376971926647695380079413162040733224741112184132620086413243265074341539194862210365369212927584649604035480693654132532088195169661120005119170173734091303430076569158920613486903002566907997888474080852782832792699242812779698553130216026901011199775683109001489621327171869902701565665941980595835030718178279675121173610687380715432873452257879266236985316273769156953587179249848647625462871073632168971377073291601143975700050689228430882269839365630968614118936200128460700886381120214535032)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4912437462133768681051288770048,280485769175771770241790212776003835393,3882421773158037992859834127874,4714380351523042100809141458435,4595523598870706597417238140420,3803107770711898492090389108229,3644650234838908665829293299206,3644650234838908665829292250631,3307908780684086572791647114760,3307908780684086572792722691593,2674006099871630507778622297610,2931567749577900431328611145227,2931567749578026538715785074188,2931567749578026538715784156685,2931567748397308810611199841806,3248480404358026903089244673551,3248461060364195340917863093776,3248480403177309174984658392593,3248480404357900795702069696018,4496456963213736239909952493075,4496476307207441694694159095316,24014927634359034497631122274653718,24015492156778941549673108507727383,34401432955729768767786889899152921,4753998063689829875798022034970,2931530272877618485211369182747,26936277996459205673996728802874909,26936278003712760627722096963098142,40891863459700451058748290502497823,170161873905298692911489821609418298912,21073691127130314086344593511482438106226182458855139253557999251134230154680019971058305128262098549823290675586836413388321,181245115454917082018488752111769658049384592709154,265862475865004575045682733644121642533,4549711394572603867728902718383357571207632423,26611551472501989533895802172479016,26611551472501989515868194491078185,2341300877963929563555027906908830953805358,265862476172014914599450145013847561775,24709468019660255065066400352870991453941553796553841949611568,314022468434732631766967415608063219894826736319473569226807419591186913880721284449352936116703740904914646984660532,24015403025096113002293316307949110,34238985495089327314007140776121911,10544766670267242386942714080437423178983288814222006818360,26936753373896771997313699174061627,252563705030931376126233574522846287421,3000315644748718280170608350733211147575106810901818459747277971341538175758617977079292207944942401255285877572838920803670032488002,34887794776707811614198458733532742,1227449845708377879215137025411817736446557231322484907865211388060980795268073356319265922560750681953864,265863855375867962913309200399693518409,372203474579307724337596985681841821259,220660853759851483169012821968204207692,3288214172222996153545508918861,7963598398260086367941333855687758525538090109302102122822733870804433039038127272825827537231664680687212111,244591987919657472651178308204752180816,40242836263157024156074383848740433,1484762178059136712309388905867018780776934723655472723,29856974723799453788243505062516308,38944762012251852933385782236812885,40242836246231324307301269732038230,4753999269073712500876392699479,2874788520043643710325391624171279861749336,212692057483963869696599885472127686233,212692057483963869696599885471321462362,329669314667782341296265610299314706011,4575714142308998702819845707358,690804753951394562068161410768017147662375179058647756849893202581343065406203819687289382852624319476540565646055009,265862475864986437616253218924920280675,110356576607101797108096341828201692331500465591908,101033011130056508903720690379796518502,712440403252966455397998297409037011897371061100746348,3288214172222996160144994604653,220661827315512460072524664324437186158,212692057483963869696491781488079017583,6253327184635156474004504107382263963200945731143796659850,3763633938869511260075741550220,175397146440018657051985400766827420561547909273229,829430722490879618731146630074117024735892011835123750618359797391,11106996269622736188692412989505409056604821136,409775835226922247111138936395870051465903046690454903212777150175,3644650234838800511252675729153,41378641290188386404914592797890361,30830530399283615249887734573471602,8511596062155553571880806601959241515180761824795498271390885205509835252544278757815066990581628,127620654695033222084155085998789498750,1355812570711271175772848061483787263678339,314022468434725911711587239776360891412977582215464683947005069703511178266320743802737711191544132097278518264698758,2572472061417329717194704479175380292025694796970686634134294364877841271384556312323961890049934713919561813315532461959,11106996269626630678731362891088970653104347017,127620492435756392427979764662692222862,127621385158947439955560429196692690832,766340951198792179646674693281892823566601570704693141,38944762048524497642419495325669271,1388501613280369568504978614305522044049307,26611551471292768566371595600467869,4575714142308980545451806922655,1742373334908651885624056963307226669684641,41378651200962255605644569186604962,41378651200962698327502338215843747,26936109645077081523396694264649636,26611551471292768566375994720819109,26611383109028836191610010159290279,41378651200962255317304222540076969,334986226650931676194744017943636219819,38944762048524497642430492320995245,8141604095638547892120304075643675190909192072249525737395,690804753951394562068161382248518225356021715572279897595375549872640559608760485698412006591767958950154275741865909,5620408538847735341439116704470729969573631927,232136190858736398542575544,69726928093787789828293658267985617449260962854115390903877494245612054738269119218801467155177543664,28162481990067817842939361512553112005326443488726500197184334105152329722,3735423892739580216629653097333948394687963173055580589094232840195839113493747711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 293696340214445131317834205331494661959710569676010711467824475956731077044482763074872674070908404306105961420124599772844957081627358105630658691469424310773681275967478527270253612355918781008386763931097641395619295953998988417476314031332545048660096145397383234217022409608602008970246088916998373137217192281827474552025098100146207808227387931204831490933116943078229142072847770620997078866756762481307281607429185423641810141780376058428085769724516875093262458242151563291172785086966395026099655793463882946264886425257164478110259547139895840708058000389501463932234181686289454877928802446133725082101358080520620897073936173509857857371594839811234890681656479014281485051593533855742904934540072420796802112229819153741218685408575197225638630535366890875207288656274140264942756214219498152857030360785109029629148101057637127834002307327347892764508295980339610927697772876760592393198781534223838805081491100082142354818788040184124382602761762156770669536710094282839561236749787453764842036523117595474047502858254003734902346028085026026088497411989154064919493427238547689068990528458675611085812164020211886062747867449622127377064787180832488454387295158958283969479767753293763611371346028431073635387472759641912158392245865471931424672946183736115147556206667360130878829758225308644284222819324700805288310995036046409933934253970474592347744474800214482604991956933415824446861386713773198881050694073586044471959683774754864754297979794401012442647185745260286336494366707248392704069303225478782215391372430504867982955705105870395988253538307816371364707843278879229311159703605400986789500496586881133440479678115989343818805199473349140462804564323634274116052409814453187034105911410344367448630864974956427299546235067647918059627707847981647145151113954252086791774312230518057906588693201324742130032744419650419671430367761466322621500338356685541891716157774807245615740427934618595808614052725210235683869246037084340145178936509779568114913014418134564452864175246327580502927765351434523578493257065554790378413620149157007974610628398308671597223072049842771865888844544117553268421373796214761387527736784715009444196721916166385594617609204757943191023430812099038897944845514845067056462946916695157353898600143153864861259876244353074192144474663450019797007245873046025705453081193221822743348003718135169018307866285762065486101340991066606227255163732955361841400079077083304023797735671430118752545094665781497277264824060939719464206375809356114621042882067475319924694089732833471552828348231615972984110858847020594795463604196447756942322650718703094710667536700549912916456405840630664580373040455290308114804301618479644604295206761908186741458598501540370702856088394050916662601473433384724275549426132541278329614282921934718125303510385923653136545321116413428609341179938089963388650104295972277653925328797089633887385262553856575929963073157658043791424043592606541730531556076019309764688987869972526851833422822002978050246376934452928929351667639615336303889300868787614111598327973605924182302337242709707115578620899493869470559957882210283049260349257383571937281410838376887256918239469986810685659931691820544542985960139299342432192649497169537664742)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6277847115846370865028600203414356251575057596923335415942,200727544564406592507241439458740344982,68995466210984760690798588831425483802242868338842547390308405872172118836466535080669518415782375884799676094615,4728248030571272513877362856824835262816524441,204715715834672574343773432228915320986,2852979875018706573924323388516237779998878,766340951198813989620279044680796958845116478222768287,12358966026938541789860325809543446170778965261523203791010,204715715923870747649659740058528389287,11106816579267788325619432574989982368172611756,1382959088455466400200887752803755396470429144409610477,34238985495089327422093531833014513,680954252402295942265091622223482321904751780754663535928388476521579129165886183045558440028046730039952618744289523,34401264526974473646414915732412660,30830530399282434370021246505752821,419653683752832088400871435182126030313794787482934052418224920825,829430722490882611886499883763293505882429414782748005968207812858,212692057483891333409445156183183169790,265862476172013705378482625205320030463,27748455804794756830026510030838017,751327671079381300143742187551609514912241527158020354,29856974723799896564089489206974724,34401264547527393225536329593559301,11374605215997168921651294691252623602323331335,5659072544369824252462378043379861302237976348840222711109360668777680803488314123583968280553440939246804202195544807688,41378651200962255605622576806566153,1045474387221820100523634497212863010838796,212692057454238801643789262742871120143,34887794776707664004217072038156560,2931567749430452586125570873618,2373973971095984761285114265297955621312787,24015403004543931401038843735185684,126832664939098858414088658785876861401970797835408358199242745767096797116889847711242517,1045474387221820024360569865627484639992089,29856826164950110498593756398721306,38944762048520955777469957113125147,212692057483891333261871203593506691357,1677031148742581783494218562261638558914846,29856974723799896564157659196332320,329669314608361220295993045049566206242,4199393671353677495840956225828,196739779526644011828361524457514408229,14274088631969260120979044229685797069526145322,2931567749430542671314674817323,2931530272730134617810258925870,4697656369090224555777885635501357858997160430420499895835462653653024847391627932505735410540911054112790837,8511596062154642701261161839290410303804476715782348937868389560570279604433743457637757106624831,107672989922924603427946649144337168615704443799778809363175746,1355834505569657065274676961675938170673475,3049099504547007381474554782094345973373252,5392515954350279102359676094395498026501576472919517346281985112578377,2931567750906282192812317612362,265862475864986437616253205729169938764,3248480404210543035688134416768,24015403015424558925480083706878350,180786690857339584945564070951157766554,314022468434750552185495019377420095420824692216610496771954302102703173364039124357331152564242096478388515906886051,1039013191181045973272235975118353488803660885146537862074275698100099178664234720107788605894,69726994941177300639459550077434189550805080269025567080784614993952862126266716757977703819147057644,8511596062154642701261160955691630033150272708443023561811885018839871097923944522114774924892668,3557364593711310134348818411233646576962646073796792839102951779334755783874648574,238730696717787568393201094109994113313699801076900171477891470074829975418487201090771455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 50277698960759439586124095288529008649052367425417036137139463393691687815022401822510902497283714669229461751118286625574509946328270792113348866775661481279223763022852505505575321404443796870665771795442784444983724086855190996556881168290529980907156278463202276303773000958415169287850677305129277221054053562587864551178641750228288024537805840571711525528828755741560231875081265288909149559459740516586132471757890614716095109344321912946334939299295320825067820910008927783920156456867999538112855889312429332109871602771056814889678744742887353560380108096746153029270886544626348146787128775222719595487224964057893459734398005683426253081747568255129026542316259155634246021235031118854695078284501530713859371174180257040800089489763379040991239049267651360753081335997539553290860289448712477505144362715879861677697472735796266052033896028304430265869426598784347653113174758325938811971335756995822235372510054810338002671526881630839512794405073861685812844865936463816427115968222751258437083726260473174934111792061417271468351746852252528756594382071680864284442941901856660540655458072317610599561335874333290650250564000654848467922666434580900394822780770123464697835732155569882634851710090675241288606590551800534895519500247741856473403078846007971183865965192583763770389246680030611817020399735544098137629850356823702273818588076424601629928275818884534631480587767778751628575186305154321489847090201933832728695688418341438926429261353848091824981803434129263207257684222455446769130376567823825619272371132343872364841222350331295502111623683123206095346849278483832999397923859107834210764508481084391555282128689993917545089182512825096466474372380078869706722842634980364115894949500229075249060146996851888239210962212395475499144802424953685499422763760510081563155912987974247759712007941051371156427645722514400996276849624221424191364405978687868322044778523810123814202114214079377895291158793858286584713184531678331089751280430561856003713932154472958015266791327832224772839474970627201926495692607433263881632117709328293050911457040502243935240560744991671323179021756784766591872810153806791241329888766734643137570443591982931354680446700324401192386049829623245742397084694586284896390205921348441179663673783053480890765394022710816671066290805277886929452128438574736246465335215453497193389076418044850052808331780371086902853121708651482579335024873840798881952469805835596911109086394114710605858288495988776222222415065711345182278287423931686325215762365831024448735517879740840423581295209637831020396565798156692391031777201839418281492795406314224543287277035024532326409931309642125234032742587880667069436799196891644350429182432119319296991462604099423140373252947999283395528577197483418573138899158327086932708606540977688657360289957199122177408414402659640841665626417212627500666870988229776504105439173348154693111076349210835134900641541307944474435981176121817614347268779386880761657145047738441614849465767081821859214486843656019402728)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22068687851214777970012093631699615,38332820853847829980362084407322036858441256701645858787358621788345955428116233429894018841527177765554269297333,8511596062154764362628864783968754381172060567313215012194181804969819563490160339712967346068257,200727545010072261828227523482348886832,8511596062154764362628864783968754381172060567311753421337522595638070834016988055512494144330734,314022468434757271693194777432149125085499953853204132808471513321125316774291419807397268287807949188776934605167615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 782441758922861463230089253705446543486237236172544698803211291122533129289491197883709739762016010160975058510001897618209298553274241273508425956200397476628104750929842815802066318116960715012931401148561750697976638004327993786863809239686608587623046529359297286455286888552357432789515361411959479318158686850531074905295565026084694112326421517231046469130498048097491531462541149750309117984292938497227673626622436732481976954748358710056824464461104193385979167219071204241874974601255250706578812399956610436256606320570356554873267323466976197188619918547607657083568481379586598509259314259846385356131111817281857205682545413924237542365051139046586400481890502468820177103619093763186438317160178860077037672702692972808812991818200154868950515872699262805705216543038024876733837470543308162688183921018681284295235879514130129933971520526153061944958496977932384313400000329969412140748988123130760136122261447706185959715296960815771832112483440508888733606683865599297739469613042158573388561219147292562726415554223160164929935666298915460187104875725951510910259219064282410786674132639442490235898653974436315193472375466502502129476293427395604771973674267204458865682714051919904741501393476987898189450292767173591972658992584029258956804171467947878278985991704089402638597186631103521727136591894532658862391560658684820546358130010775202814159291908678138144871472736613504804531004273308491857585364219521398277350362705046727142701854688176538061415528343507066997579804095855006918243685263835946541461537191011764016733824312594199563442224290419139121504491590359290474402526858001652471406483657562694406245841046225990681459107748214245736914972552604822142800434704402596957885974823381041873195145507285724153882363070776395000640435751420308826913384174736047264571460747358684029249865169601754431450294818632620533288019424694743904002687440520980629085190013016850436688934430980283507624936269969633289940018494168715915939766108604032047999923190668402181391962924510424208171495057170797440627311606801462488315303131319873838571618433819534613878681996454375339101240008674683648138722284493675368987438704585481680504464824274550264570543394868843966192409992389905485856747192122850627799718656616124682877584278365261811941087838984865465901941532320537276315799525772934152446633436870155776249000732863914631790417055154161931947262280812297657009522469222538886476997544126896418758484728301979085284280854075162570880899421895902412521612263188573563654987631211737681428017548907285027683995978743278193341188506322484721167354974019676668500412010793994542057190304989180647021771651952695362010542275195344631179431925934927610860162950844893666695321961962988083467017277001808866461192609959248236)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1039013191181001509109968845699310837545417549720673025065615551225350443310117191293973142690,40242836263157024156074383580241059,212692056859965926241804784798297758885,40242836246231324307301269463538854,3049094187148236516265884678856758157974699,26611393006504373730557868005104812,204715715527663444600999124053932514477,3248480404358008888690196356271,2814859607345103689718300023759741516881072,397739251164516792961965235,446096283949101959950212278,1030085803425866628615685381305,11683460271360928952060639893888188,81323296500724840389934252260373303592510446892654796958822417935828452383493689601735884363916780217862895803581,138253991962742876746046859520825105599,4575734691981878789866722368705,137187073219,354245183993966258135752028319805185221,2814898825899734948486219871193763530480838,289791500574969112473386972039515610311,289791500535351403996074101564446776521,40242836255903469112283620210810060,180786690877151461277913056608269049038,269408099157023010857464874322448136472502234062626000,362234832558000212017263669949102103762,3307889435804919377075757358292,212692056859965925798992848436161453270,285803329829580036330057194135986019544,29856826164950110480566163481205978,269415772397458143863466829732639541073837354066746588,3044678359854651317923863051075944163660074506689582525123838762609097260736143427288643696414320049780383018331150969237559291518176,29856945013239396436858044321012961,200727545634048443732645679314963471587,3644650234838908665820970753253,41378651200962255659665772335013094,22124680549787531966599505094049096421189524713,42090562382727727232096686183595511774431814088377640587085029988177750364703139463046754578233120127000600747246,26611551471292030570492455897832689,25963385847163809301628271050366195,180786690857339584946068513695331818740,329669314667782341296247521126498344184,1851276984359812158903595012172658842049785,22068687852419423748623281525497083,212692057483891333704665103561531366652,42090562382727727232096686183595511774431814088377640587085029988177794966193536524293037649669701452520631672064,24016086405474498940258565040119042,24015403015424706445376282910924035,42090562382727727232096686183595511774431814088377640587085029988177794966193537254459777335762832849730403409156,29856974738307892383735682780536070,30830530399283615249872344632401159,329669314529122173022133540928552869128,1287202962679106736687261877917840783126101621098421514,24014927634359181999515119844039948,27098388727737259745465289083919631,3644650234838872628229469379857,29856974723800044570455812294876434,196739779833647096794409754901029821716,24014927625896258540359344638303510,40242836263157024156127160138374424,24015095995414188626730668753362201,252563705030939839788697532302248221978,212692057929549747847329938333034880284,186104251956814728986137381747525164317,334986226650931677965451300636611845407,40242836263157024156133766066609440,269408099157033899893044085076450046244453651451059490,42090562382727727232096686183595511774431814088377640587085029988177794966193536443163399235062983727934607564069,26611551472501694331934220267068710,3288119872614595078127415237931,24989711416483701102559725712350509,26936099727048771907200412662766895,344805887039305541485336053216014432456145421011989631689400565663152496809094144549164752061276638207883452606422322,354245183993957794326849152608494525748,180789044280397931634582743388680101174,42090562382727727232096686183595511774431814088377640587085029988177750364703139381996360042914353622722359172409,41378651200962255605622568215616826,57868744179562830861597193530148325863003932300853175597429772981887114556,27098200556015585089220392424807742,206045106109574001941288112178397486399,212692057483949362586764518720271719744,348267877318712142683245419468543040834,29856826167367962137818615895334217,334986226650931677965451300632585313613,289791500574969112473224703885473127759,314022468434732631766967415608063219894826736319473569226807419591186913880721284449352936116703740904914646984662352,34401432944848993723449451261205841,42090562382727727232096686183595511774431814088377640587085029988177750364703139463145805497411605539171801865556,265862476172014913714006429475520650582,1742373334908632020553660800057733929147735,1742373334908037798454323831012733081787736,4199393661761154389335370636634,84326752191332344002461118167266312970420100990424636692635803104072393267616984519719551774279781998068957814108,359053624936848659371367776,41468604950067456089445,212692056859962299464381969707792604519,2703702151933648721566110948712,4199393671353677495840957209963,117846644393746922189931186350745819812783175149948113789904194501261474625501328150922381665264311664,7798466497908801219105354872687278191513217852592442864523270088817550201789554532800667750722962601866796402,212692057483891332376283350872844180852,196739779833645886687998519554443844982,42090562382727727232096686183595511774431814088377640587085029988177750408261942264221361374846055989195361590647,204715715834672573900997489475398573432,29857420400348812579478538015907193,37971087502988172222401559665483130,40242836246231324739686423089126780,22068687851210498055109441380162941,344805887039305541485336053216014432456145421011989631689400565663152130987648117817314181471554385003464349836221822,22124680549787531966617639276617321827729317247,29858074032691326201685171250830720,24015403025095965428340726094667139,2572472061417274668743236512632133557888938288434465240912841705460721454428713375373328262727306951882725912547220888964,334986226650931673685770576366206197125,40242836246230734389795478748700038,329669314529129429971270148265547832712,334986226591490001536878406972133350793,40891873363221060489669272447753611,24015403025095670316473141196266893,285803329681024809187524107456795090318,366235503505424212410556863289665454467185462908765905345426536375567057139038035402750325716291693174324691723685449450536410512,40242836263157024156111775565618578,227315350190566762419493051415436926356,4912455596463658604682418625941,27748455833809861944499745350950295,24015403025097441311990608369851800,40242836246231324739686415571918234,2896650335486922270927977336381814061735323,329669314667782341886867595063940652446,3644646608061341673967591005599,40242826342710420034693485685022113,4753998062509238274873430646178,65041908008317137881781279712488734027491754712486,30830530399281401352353118770601384,4912447133983083493446827646378,11770703287353832675223974678889524558792222358777036709296,22124517209599111930889837118966118070140542389,172635677713470004038940425531084812924871415277233042088162110743127975834985588710674842313934342908134717355103312624367017398,265862475835275876673440246468148993464,372204529363633854591404245344308796857,26611551471292030678585444024491450,319035490701512684686790588708388576700,24015403025097441221909818387504574,25963385922126507492925610729971140,5797046794722860128326353770939874973328542862633225148048680883330501,1774708996085217089361640037174874724802851046750196836520151548235873294104724009151898199709815662632631695502361909754393329245642,38944752128075679929761952311549387,4753998060147964961446329064909,334986226650931677965631449019753176527,379785911426032944995535340022922746489305398959280877289399357243835230561712205838121518041469653375646139197685545559799209428,3248491284542811467755845098966,281816538129596146542946794053580529111,1287211731689061390533749889876116159907812948879777240,3383679019506195164679838232448158383390542095068301686511282872753627,110356576607101794592691302802657426512433333411293,4753999269073820598275452968415,351586728002387962581041538487933836769,334986226591506929155026502343768940002,37484418617267437644061476641086949,212692056859963508390201584337504181734,212692056859963508242483509958655385064,3248491284690277327364642053612,204715716399240931513455381269547982318,42269383506330724808859309045882351,42269383506330724898931301593292272,1617090934604280951630382024084050654895610,41732154157242035508620232802524112582799911658935981905983530267994445853301009603882800118467835942485529413310713956507135]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 182736869691332842235666616474590417423940251454134759912186243533256458868853907676918548358734629951095247227485208896269818350545664242412811183934525906950632925443725133699075087466677010946238690874569876329044459059026245288626532972557324387713450289120685962354365944104643791912068164386420927996225005006291830524762915374082508156342511945296407312844751062056688462341539756897965528566480895455152414340479872901511566420691285670234904406726434991249302005374716531011816052320455425544378461201074520809128431844959742971622622743450484602350094148358835074966024838079349827780164498661616998903509003711308828899805390248679509610984388204266580933249113173336671477425959106636750662841321356420218053180809443447614121480764930161699391815677214304217598070891048286476175211938899158851229983993504593141637209885851989914267835207402833523913869528219126086451089175459361441462756790395107631603404925019130362821975168262248507379092554402722712915321315882651851994752805103366079538568160810459406834399107049464509959118670428449029014322651069701884415970032348267835189768394033822631822368537014042299290417444797505830109529029577159859127927802101477580052565963074443823057520362310967122086822014901659993020855253267066492296346362019873733744503549859788787880179863163813806881226379367123764373976200839981233892457176000856840276907041927782087192558742027016921037940923919584222412136305697875518834880719370256229582308824070971354948169855610164620774715831459054066365377430070210952860448786699808231808269305649061212196245570176401880885694976996477455466009742470692398270818075074534638414287013350522961013829707392145360084196613724982570801642679035183346800447802876604513225261561842401829430064726832444839490934473520754724501535759614413092833075878771630766098334233606545652303730119755803290868297084547604918735919673347792400053917600914947156475081716310325650237926228862258907510664886397752725353809124388855196935753809314138815113808898406800629727938861115226090082887610905444990224854077472936491993156181960090999971472654917639677135528042667400138019104304836746342243913710367003678308020538931354833552797243111270227113587022327324293299607370209895441829528724414735190714119230862609267063798591364870178067699658159899298397743530781890505403118467675566276409020337257722253741982081115529302386205742061756243731619438064632762539840341787744522200426025659982080402267138508613602641636402758981153038025651526639205909396741456012107252295004798342953114440477564755283477980699505775679800411507279133361847050729177696912217017323067887538738797719058398173021869996406721364029743705890749265094645518756817391976036409431118233822340593514489367239562818987265610166965425576825707226428961806582074143972237701707747067560364056086915145347713457011279002084300066523167570265072757622653069703462506455588873326915786967409757474997240215207111326052936733505502320301548384829468172811966566012711349835775451172662279673347879222616859410386563157973093712722836690452156266358474640770668244253266847978259235064976369786462887154699812437296375465877192914877337890572682519638894528028520128768201328709306214856448106377957557424142096697312560073767050207496482164141843019046491719513586120921430712162300338095448815318004957402181183414555233473756146857137048883171643628751533234550683856141010295729783211468050748496599481098412569248591267814614759523860199030612644466532)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [42090562382727727232096686183595511774431814088377640587085029988177661161722345259503793900041263029276335250947,54455112777958980427269,1426203646406363384273394834952,21905774882800077508576728058011145,32291636405231357677767748917239306,36835104198083304975548885372083725,36835133924361464071286379633548814,36835133924360283479665662222245391,25963385919706884966298264565882385,3644650234838854561045811731988,3644646608061449760358647897621,24016086405474351366305971874012694,3644646608061449813135206030871,3644632100508784434046025899544,42090562382727727232096686183595511774431814088377640587085029988177794966193536524293037649669701456921362538009,42090562382727727232096686183595511774431814088377640587085029988177304328009798037124916047165863885762111577626,42090562382727727232096686183595511774431814088377640587085029988177794966193536280904122405849656365153616240155,42090562382727727232096686183595511774431814088377640587085029988177750408261942264221361374845965897408920526364,32453915507237153225034192329907741,5149973232908904978650550705695,5239046876671308893378708741664,5199432795414176724581936766497,5546268806876909395149768039970,5159845313771883211573554454051,5229169955971864506967905410596,5427395123654208079483262869029,5556140887739887628072771788326,5516497788721093635854842371624,5229172374118651645804191096362,5278660957928441062175480716843,5149915193842761513585971797548,5120204632899912386988392816173,5397684562711358952885683887662,5159816296010221388152397012527,5278658539781617894542712938032,4753998063689829893392087129649,40891863459698680045194426265116210,5051103673118555368540612795956,4753998063689829904389082455605,24015403015424558907461287150886454,24502874092334789106400322591858231,212692057483891333704665096964461600312,24502874146737336648951355551456825,2931508511032147689380639907386,212692057483963869696491796881779105339,24015403025097441167866622859058749,4912454387537965128235332673086,197398795728060430382278419822793563711,265862475855098636879760462186579238464,265863855375866753692341680591165988417,15577564092362419610404890259660354,19472222495993072064118043697126979,15578039514540277747539672810266180,15578059323998757988886524611206725,15903073118961387047561460385586758,15903033485536726505748238111874631,11683361224067790037721606395240008,15577583899403343360427663064014409,314022468434732631493494199118088414553917821895808802593553597784230603012477075256304512384906024801449719504150090,42090562382727727232096686183595511774431814088377640587085029988177661161722345340633432314647944725065340395083,265862476172011286936547585587996532300,38944752137747086576750978258148941,13471261792859105785240637401434445707944926799,366249468353115024434888714689112688912976905627655973696214504287155002675040353712883105691660492687394937853585657416091016784,216639281748683726728715824850448574805035528167748637270526312040511876721768067523425073206764607225244525792994912604008848979,48552154674371923910230,116206206350159663246651809680407603788768298076778204462584866546454009876101796208504746782497021527,43829788191502278696536,27422946905149825990960749471702618,26773830569670458164952863059582556,8762595218031459423623622881812061,41863883893659806767287302736682591,4679299420635788317197371000397850096766593933841573870740065343994314490252376511786219786395238637305437792,25963385923326578695254068902141537,4728297049178066305686955455784187424462184034,1604372926958157698836743419768482128931013011853155940,707647313808942886758588106803519180170626963419207819733783551590,336450965775610769281486702959503066551505980435461948217192842812365728838161751546758894649600203428742148822506364049113063022,42269383506331905562609613042523761,180781498560450826529993539531680521842,180784175838518508550489500568850275955,341869806856126754886616947118277597060485319470518652864149067298534326394990048635991950248981925074230616894515596366652218998,2814891514334461750929629542156324503101047,24989711405600417246976269611572858,26936159162678652884555691091959423,212692056859965926094230832208621346432,36835133924361464071286388491918977,26611551472500956498200064340237954,29207858387111308239065901912301187,43242770778445114142980012639428228,40242836246231324613532849448197766,69726994941171829658655660310272035890561520167417884027596985103467076450530532693350870353117814407,180786690887057399443330880924664700552,690804753951394562068161492261393233666237254926099680932159824656840057975379333266690229128556292734488018700836489,1269252068551100783196499670836183197638786271361998474,37159692092101738279995128829877901,4714380351523042100796253970062,4595523598870706588606110539407,36672854840489556052283616873848464,40242766921589124758391021220961937,2177945402042579981707936028535229224820371,24015095994204524811236907124825750,329669314667792014030970073047151058583,34401264526974473574346326309707417,40242826342711010330506043954994843,3288119873500074831258585702045,9809162813379557668365207738423880430771185112591521816222,24015403004543193477223899436588704,329669233399483760924227053562556227234,29856974723799896546138862640340648,29856974723800044570458016686972585,38944762048520955777467745472913066,40242836263157024156133772509060779,334986226650931673685770582966497189549,40242836263157024138059985339195054,41378641290187648300942468996112047,344805887039305541485336053216014432456145421011989631689400565663152130987648118482090438640841534818759455570763442,379787894593939315741423940197623839808661638827590641305536955620152463592706352174832376074357048877703444029411155531947679412,281816538129591310101384230427399659189,1644360053834124854685791491456983064059576,43243523518530599723453031593025209,265863855375867962913309200400767262394,1617090934604280949211939098245918508555967,348928596598719402675954264545849155265,38944762012251852897356972601286338,301056916409315745814027973,26611551472500808888218682208198343,42090562382727727232096686183595511774431814088377640587085029988177794966193536524392088569586146699632493829833,73348740552325189607117,44706482361501978833842707702784900601015362784970175795887758024800584969768625795462167425685343130258306834720343401275087,68704889768535201986064597818635665707381624148831894268649170,446097317110909466358947540,368966821544823440081992134250106286570728320902694703783742993854613585791487609858031029868998020245281784101321107962285104854,40288013329350044786391,2941563158437869562961677033180,46359122283477600367916233536352020469203632805537956023296023068293870190448525356772116842370574396634773834921462888242914,112498021908509621698800235128068180631269600057280823090224868,44715231907040337174245,5051103673118429267748898938599,11525384230023843872052219589949090487547455396440048803562,43242790587903889496203246774230764,344805887039305541485336053216014432456145421011989631689400565663152130987648117816665104750156274417729238607175408,2297891166231496493352251137777,45600675622578395651829,42269215117471162128203851665415926,850780496270947030184693009000118460968403774504092543313112047354,4753999269073784573876480515835,38944762041267400769710189517479676,3248480404210434936088977514238,289791500822561956476607513468725763839,316837683117942509971087894712918842365551980272410782936404565949751753782049082022704161664968266168974348664807296359578312458,232140616978426982589832971,47371563053654512606994,3773350051625434138254670110484,350926332983410195683655685715863609111,338973829469033928835085290077565067032,206045106079863440555609041424758808346,2941454345225658593522458631964,117293223019939310667490138593108784160215018872605,39025881766491910105069208336801573,15578158362829268591996952490024743,127620654972331790884080276376581578537,3773490297352181487535102893867,127620492198068284896796341233463500590,19262640425305411244956106344478360933864122701421837481568213822525259999376946919440275750242471300826542770676884976479482348161834801,48253138119926265622078694212503326059117619244094042730231649406593401719625759567917435796381358156441467330355,34401432944848993723449451257044788,2572472061417513197083984352392257882920914959613321020395160597903623695248628367789132790158757692798012126518722010934,338973910638288843731310175021873176375,38944762048520955777487551446654776,11463938866548280968041886031634095326540865339,310730685608763657932775228,47375869029320257707837,206045106109574001941161993796645068606,281815158925743098524559968990955740991,344805887039305541485336142860518241888533120907334544502748921014623315867443421285154241572794882932070503608852289,26123742508572972949318,344805887039305541485336053216014432456145421011989631689400565663152131344481831028582541828193387915404852873764682,73524821064174516113362475346274931413321849449878716512935758,2703769857682865580741826781008,25111423198109535113332885581654124277511383157483258131881811,1529978646076055321957495859084146369470294,2902094853357657266989951594485163613298519,460617562613519507898081114,4496472679249391230081975820124,25963385919706884966285067473133406,3248457433439234608620227501920,3248491284247627533779473309537,4912454388718646845140989648738,40242826342711010330433475649773411,212692056859963508242483509961071533924,5538029581334500423522622082627593177295405912322048216009972698102423747475637199385288701012038922700059615235250691941,1481069051069654847481852208435033685630822,344805887039305541485336053216014432456145421011989631689400565663152496363057457189345970594171141830523360748085095,5659072544369824252462378510635178527499732560142467505001864297348568411822553591109393344586157103984410840500711563112,4549891071638355204385110300131858758770990953,904041079178468957027499746278451503659484231619583850,1436853428632059652737301596544131415868191205905309547,413046755310814839438456815484394333870361783832884797891529514860,105258708695825956097131514980273238888610954925605628286410605,106874228849822230102756094723715308847542575178617524737875822,131516961423640746717259325270230953346240484093030691517565260791323680870497427671069339021658398575,2060145019929749903983484870512,14604483842678171126063670352781171,28337225423931683938165,204715715834671364975213941032007901046,41378651200960041708103350944767864,220665883629064880959728941110247464826,37484418636612759533123763828105084,350926333013140101358080030046031257469,170161873746808509400434311102721367937,38944762048520955651366955906539395,980554908393378670689491459974,31584536980831462465417,43811946043038317049765481429507979,142244596270373913730397472127357165453,140912934385429305659331146477365239695,37484418636612316811265995874443152,329669233399483760923632574006180618130,1862167348761360615526361766260890915250067,4575734694490635975088954449812,1023782637246374174374468139226923248000974142375567255,341258444614200913996833975057638725687079334980984728,2874788522477691342063081152862347763982233,26936109643867417779956117622103963,140911798570491501165787385638741745565,140913745681813451726148126357649235871,8762912169371864912962428359253921,74707121772290723101025807136365479254891754547931637401580978305689232430044842259766658242132608063643962154914,37484418632985982074279877377728419,4179560028158991884237173530532,4753999269073658457680864321445,8032388858218151860399957738626983,43243335325048703648575686997057448,1393956764245112159151953978554347924397996,1069699889406013868998261841839,1486409877147907927196495103754901710282673,22068044119972070678404813124018099,197412426675927059110840112562265399220,41657524977320113908159746981851300024278524731319,319700023431096891877448496178315829177,314022468434732631493494199118088414553917821895808802593553720395846493696600500629991270559252504797600893584383930,9119521700719082409793187708381280269412012318178579909504698107202052337944733602545693611853782660528840636,18956123469228625498762482120811265660186369982,63579335717406743266675053165328803386976068804543,39025891686938661836466681323134913,4753999269073784576062616739778,12721091906644949179571462317108804114910688830215180465827920921876791020328553050470425997440640186876352677410836552854811876018724807,42090562382727727232096686183595511774431814088377640587085029988177794966193536524392088568848150835894545391561,24015393153007870083274670648598475,285804709201811064316636008327815831500,40891863459698680045194425459810254,14318020388172696730525442357800960131483148243,169496124003323447108306287448609431508,26611551471291883068604057329115105,1785944100680332035586742506786070125354978,3288099321908715335158465961961,571203542558136666567694459101925722584428509156841126437799405690146691638163666395395311515391657877482,21905626349338176376777806958403563,23853213104339695100575195242536940,5138008103360318265636802512645936495902321055710161204478153074728729292566301194081680547448341165357768686,212692057454238801643879352328409587695,27748455833808976500777612638625777,314022468434741590472463008118128671151845176990459190996660096237322467458626118067942938673081067357164863500689395,180786690857339587454879779502661607413,101244698732537841961689140817086671829292559395091924025384953,265864828594789900267209424349298171899,3307908780684068553995091124220,204715715527662235232439632857025093629,354246563187936337726579457820912328702,3248480403915251002112605724671]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 78171812860929178500622508205761515836615768578654043362066708693648557729907608647434942394604629582541312425223821356534579472896899739553841236630015146499728881809512277320172324449587781837636765412890353732202381997443649908336376151870522664431661603613583618141114950785454766908897903150125107322201201427673005871578150076085026976838880824798706929459790284329755946551858400890212008135521506273198925757254736646808188990762031100306782446633585607049500937578435167651795634751209555168571456143006064167921525019811466619294554702249916848968519230932823164040126930288800951352922174232772076616632617405107901388648407960143837877555890650726460684320948259604051162241285088056046936473198049474060256678351125176307678787338303815506429163558191210257367718005392998153908043883009829657446394509872606648874981568420980948228211899806249624786105790384064455765525361300333038291254161301528203237761207324914134312668774952189744648711870908011555985353710591104920918190977774980603483376954963220274053496343984837026772967547574546254733278551579880029243317061961438358906677860135226463036605260677780731200562206121911500449326818550382694283067495657773714367551565611916000360600474766364910745315772639278227936816893468539729401180352756802601286151003093918621753354971928001869828758479566765181402559264774444630720846285570923327973213055693759359109504584598544522077755945583169521464558681252016014855041205932834255312748587801712239392805775082793523644313269374602315627271866727693439781686361003851101048677908268291724254280720517015108623515167987660429582419435567176271431640530751431865700437282770167051736643930782960743601134623686716004401813835452505436606224828479074882557234122340821433475528240285212903423667296242608271487866889634632554446888926212722235248437497315638790411385774850471888873719721807426129662666140558622764647712266933911373464284718799080075430272180451256196119235326889021438384583782740287218060622850848345675013268709650242124428663677496439378056755985091839964866787529752323768221028021092260179248664877821599437040141995115790559606866189469844358473475280025360396055744798768323887113072537182424409316954588858908421357880094170296404313595181399760235307189262675446005352563003367676984441268609557464536684491697495355687715962228924809620715764114389389002410719010073710829032058550571407757948949041989525275274998236827809646176354723886737509990661819578276655245813012748466917775276653502756124177754255898216520065267322585167803691303190445600093096035919173506563779277246619602908060578993054113547855464790205151691457762220435211491081419502742435656200809291047636019131534591456905173532584390083009381782514303551271371412745897008599798511817935904466018246066851474313920247278535657861705131428237039827316919370337042386025015950226472821262783098921455884836154605321680516598042677662248708950689574081624643688549871858191182956269551537849720018631543727690046707336113195376860258142818562158125016381613660889973637375117236898272822678818324392333452996575725570377998438624323566336349639600280369881246418812439464757492903639907482676911125650151958788299213850936124282766369571222317822638368477068225784824842708564092634124301533125873757841249646607741904984338449587335906507197953557312667145980609136077536138550979651262890255658956536518573675045822820369687869754008164116494941391772909106073200798769677246935749877085251472483862628475660026292884580937937494065500451052673863606092444958297229498499507718009214791133391316253791178464699032208337425132158205617984052872782319807645059586006764030452297496181720112332560032475338861601852524328980519756664327095332509361391868466871441845560855192625026613653049093889988821940131830519280375065546964222926801587905033249645258092285596992027649170652228917331276788364806644701905743359432035576688110865838079777944270874110147446729547044654562422042766458609400267187504257387423534047252761083621956179286671886369682622867021901063591432040742525816668143963665706433501227687012351338594378851843241544088431858274969849115792905588151103258980780876)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3248459852176353591022632312833,2177945404801116462586411520497713007828996,36221578165440658308990960698291124298590244091928930247868070854951804935,344805887039305541485336053216014432456145421011989631689400565663152496363057457189345970605052212238969548520398857,172635677713451532995555085913199480253389791895833246960991732490502688376021617835626438053710254688694003965439496925598556170,30830530399282434243902862874025996,4753999269073784576075235336205,278644593320595867425281739901218278747926050733860478624069801983688388485135,220671320513212979390765695513290907664,101244649692680533718027787256018990484492120471460200922095634,3387302585072822131430645243925,19472222506878865271443247440502810,27423036036831769076487460338376732,26611551490636024528170818059116575,3763492480381030438511077400610,2572472061417274668741596074588546298884913455413517009795198774397493463855210720389867459346646718818687449687757267053,40891873363221060489675868712214639,69726994941178294982390355240448332984135450969489033193673732788452641922664287465810569532962611381,37971087498152026167936525294280886,334986226650931677818183599426451022007,21073691127132568852409719639989285087768287336885883951494019925066009803226610448039444684555707212475278580732314083500216,68704889768535201986064597818635665702545920870373377569824953,26936753373896624423361110571655355,26936753373896624423361109497651389,134470283023916752339606839867814281903061489426625,344805887039305541485336053216014432456145421011989631689400565663152130987648124463616419672962962885891226832314562,40242826352383154955397185897144515,40242766921589124632175881371558084,26936109630568790988305223232168133,61846441990025262051576792303910200922375582437207864677431658577259143368,22068687848796336359231651895091401,526623734744713747084046100533599048389941773634815397773569204431,2933674095420884788642567786293735517929940908376409667306943020054668337645638012193381899008753817512772248395254965109630410268883,265859879706664532434231938141869580501,8386743555976108187566702747909014020436760605295679054038,334986226591490001536878400371842359511,38944762048520955651369154930254040,1287211732447286754534100815122849225521768033678696666,175401428183101427229613827673078337083423846736094,105260302682750399229780314955974853603950566366635089505624287,112543654968936352920353586962009383450412436824289,42188501488573532540896981462229218,13070103765463135331502226614322835946057890073998031692004,27098388731365070221992709853749477,112498021908509621475820009055347863115289884623480265897681128,289791501060241607873256039778228805866,26611551471292030678585439728967915,5538029581334500412322256832192220120507324934929247068937379347218828608129320315674717375599215910155149009125516615916,40242826342709386692691415841284334,7549614500735505621528542875798604100841877822919458419154095506366704,329669314529122175530890734953051889906,343615579333458902830439810956124037363,898207368608240660263193010168256427562670405911433547821187254748899670553165363279502575251822869586165,91204278293473875996579984984403817572757013207816773668610297,374372524097609599218809849994219379450387347664747249557157112689264531350898489629832426062434901264231976820502164180719214850,7358114763638707488876077139298356655587314843970298769019505179091738332630818835243608387876424452115898630,252563705030939839641123597313348870407,9913353851761654352623507574038777092665721091611062433560555577987246585485338613707828604543339,29856826164950110480574959574229356,10397712945570617615945725303490017591498085356463049515373,1508709613137665801482099936108461378678161753276817775,379100479028485395117565730861025092318829402665852094549154969851527970611207995545875000924163107443389238471425241625258991994,3268310416200443119517873316220,180786690857339584503274565343962734979,206045105961021196784194516233860358544,354259625654010887994886139119634030993,218001829652820687655492902081750344085,1383005125757107670486143091706626482599553496129118614,109484816916096976484705549560174126169676122761612103188029847,1287211000938215508474949881725170113487281145943368088,80356661767205336419247791762621884832238187176470805066391962,43242859928264339102089824987947419,43242859934308968200162970861478300,204715715834672573900997509266607874461,26937981548237418871522410986086814,26936109645076196025629157068284320,38945168092856202655531130962780577,24098196540760351985177561047802275,665273915421749025349280092815561903847437111101914520195297381137591975424803814180086560856915830743463,23238993575174954861783429500150674535808606632,3123726961590968908745703973152367779742409901305018246061590496281942653922319571859812680150189795267553073898745426338021765547873854079024512283492875339251490867043462382771946842063079822611933314957096526244751712767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 132856464272205912148650611772910935422649080728161333865648742519793253597199333113542405492829927740743731744590737229756398315837264360061017787824911333122574854097804677354947850105168450268208616378729159738794494891458521196002196380255784506751262749029814627933125757256527708399838827098565376311138153447876603940419294015658742788864089522002678250844865949478833003091381116727044947109560536654147074166319935826169269294677408999684796591969768974306500428058494460509188415347163663785824162886521465318037144823774691624373238834470704327130970805573053455642014587878026907992990998441634824977866476254037998176344575423060931239534586946024201837072370706291120711526096046036815314782901751579514801266969390174523557940640165472428003519799846896033619895379577083124719072524847800581980114427829298993662864565712608927288451245260583414141551485957406745149972527304090824213308884723816730381635327857434049718834264682990501722846769945463424748054218798904508687589377683100140991217796762413219089773618833089616353029112924163944894993338450284812363860608265718198697905433160440585168071393433513315349232385587740842851333269232558460357450022554189557791474868250146434904384997927954271770275708170440838111641748362550777450951907745878019868468746406277753549364089909658362026194072197926519402872865356428987797760001499459262424111470342009240012777775811408735140648210174456436460435092627023802338798877523151859075118376653054938730645867641701652822839959747968270918650909809227715255565065160978619112926971515717209096202433333460880315801139203827087132821829589820537187264383872100036100054533151481613001990724357328483527259558377506267154600304054076177093445540783058840966076391678568835475674044677274238220281703584227537012027473919534140000845931564450124010284070015882937780021234873978044305658349927284044028382433228323412615408713505225680857388473826847014433231248966044303157035068806695560707098429535292046989233733129759070940941958082948226964732779352196609625197853417655164619810297378116090720707193515727873745135632967679176174253134204128888172773147240974350010131444338093233548786150041420738831043456076978535313195790263065642728498376293604257364115575672218970636220720878012676129210255203689193832635615208444982483694842189090509290079876168399853103201960014679478013394075542721555018536770675125953183698700273907364439606541888271670654615754427738227174959407309806185121394421511424718506083917120207002353265432124689461667652870694918356259581397020383715009883698348743573193527206236331812389136316606077816244085659557490521218500535512064933505010444612594204375306583257228571685664896247792207438214257570213651014241399339780155005545860446263213971315447258270888353053842396138821773155965521881144142664512559941011721367538801762206361037512685340556947612966041371748388087252208900696668599312064580462548425524295424417279903458501372399837922675424987116973848159244025137873300512494324609911501670742918565884158481203690632338231949888623798320788604274858881678509661723089243658190486501434552458032133201566)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9913353851761654352623507574038777092665721091611062433560555576851213765394095277734590534493023,9913353851761654352623507574038777092665721091615812581501714424990257436727169920320978496365412,9913353851761654352623509451448597965187237294243639122910465064311036669515351291984030013170553,9913353851761654352623507574038777092665721091611062433560555576851213765394095169628407999865849,139720553399366648323646203264712103489026363119395555439129658040012599126762053855292322375371170813,1742443124571272219603972605497527558251519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 694366623868571349461757125534479755479732199503665649174324671943273468101247899737238586909658583010161908460883858068797397828320180443617019038734167872771041937580613600245328645672233678184550320657988878615223427896246364865604058160808380913014743811135023679132548824493293271335820722566155574624642065988683729568919435670865762439373544691393954056856713280622564573694628108649059591960046439407040020571234793227860708970006745264753387260174371579332662682050662230270608551733793470588633270949330210768599692446192132500131868993184288453018795771512184014538497986976611657688265759430214494790914012584701425373057658474409573667901034183903811559922353743384499066354438930560291238578972346909572174878491187598146338932973028340182512185487497810496997983901881542372644405407624796404409298547667929348887208590480564130881137781785785756761252625460943632930696969660211357578009058138117125766548490748455237964258514122273508627335858511603802899466677220307769345827125211790884520433273711167003912553998849897039451442331356779173849275413293593638395798261398026720296330995685487472981086614046262899054421042095888954418810698071155598332237425119964090446106852655441242440506838902570667619665513169721266852069183548623212009832158177023209934054865324351247948479889639527952273756021293611814702224594502031697609311709645147093978269678048987975199203592035118043630942404848962215803647169212866247063347889362394222217062883062711608900509297734907574627073004772150686558851045842953838792673527291820725970598370380711204565676214753433121564614320998990712726292858617486016643928196789085865360623502453270251215507050426188366597579096414749867178254865419487256456452856089643132241814093777831721354006448091338397034343348092213615564266308973275104751854239570478387052940632530655194789889933269703756307307449288857813534785871585539379772970431534520063518713306097523516465489419051053406975371814231530526713201356221542372614728852179802952355281866699171444303762301020084542642345687201107202499046832982309043648020232860742476920847496581531298891695383476809501995157093113825418356921058920719957451387264814958135947298911846213085035246027504245239976410812219123381516548549905238953137169866894750548303403350486527023950901902093022766057811769218335172468739251844195691214284102119805773680822171113128786507011562190214329536965029295020396323405148939947672686192312829864597021384273857171317497420812688394403971840396749012088638418566778325895841640900768076609062725881490651482348992671466076453371704453495756259978600158832816369431565117638743338128165128444194891431638298491024822474301239352516196093897008555525260844466467965090944644)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [344805887039305541485336053216014432456145421011989631689400565663151400236829459011995058553717391380989820855755845,353595011656118440685056017081438381126,3111206186402061885403425505467786693589607939742306043464041681740951862319254512212015941006982682617748956448115484533968903185482,26611640622318853075550610796061771,204715716399240931513455381263373739085,181244044981035926398163225265158865411997170148432,329669233478722805689761647648499475539,345251025504492777689438021412182616220129704962458334781550127554564137460229715620609136305242575805486415607045943043547046998,38332820853848377894452339757811661697702395416973344852998390972226758227964222808045194090823738300421336310871,38332820853848377894452339757811661697702395416973344852998375998411554455674665149300173533015734678939032986712,4679299420635788317193889130592243859582811940548504010375780147976899197749538887282307267778414852964459609,38332820853848377894452339757811661697702395416973344852998375998411554455679317609584315275818852407912320574554,4679299420635788317193889130592243859582811940548504010375778320118597955350765443219423210840286518195627099,4679299420635788317193889130592243859582811940548504010375783436355583192281104845573180584267303899459855452,571203542558079628563707169261748518015479973211487305954075126508249901401472345783439384279860159554653,4679299420635788317193889130592243859582811940548504010375783436355583192281104845573180584267319295306998878,4679299420635788317193889130592243859582811940548504010375778320118597961996905402332125800792921135483298911,4679299420635788317193889130592243859582811940548504010375778320118597956014973773107931339479459799675020384,38332820853848377894452339757811661697702395416973344852998390972226758227970204901953506991568291608579100746849,571203542558079628563707169261748518015479973211487305954074501967602289471528984767995997417027162711138,4679299420635788317193889130592243859582811940548504010375780147976899197750269133261037388178330833282770019,38332820853848377894452339757811661697702395416973344852998390972226758227963558194047301632887286396891196138597,4679299420635788317193889130592243859582811940548504010375780147976899197749457757643891037747211780231373927,38332820853848377894452339757811661697702395416973344852998375998411554455674665149300173531687533076834121000041,38332820853848377894452339757811661697702395416973344852998375998411554450230147278565155698421900128668017075306,38332820853848377894452339757811661697702395416973344852998390972226758227963558112917663216952403098998084314219,4679299420635788317193889130592243859582811940548504010375780147976899197749538887282307267778414855380378732,4679299420635788317193889130592243859582811940548504010375780147976899197749457757643892365948813887022408813,160038985923259675024308791765962242050152931673810783597076260075504452283676195379234746001808690369866345538962274287005420397238002230382,4679299420635788317193889130592243859582811940548504010375780147976899197750269054028038432765787170505073775,3046561925524084702771428501789599561743435083939577149214520884904157451121690765268355167806351442284822214316325446768,4679299420635788317193889130592243859582811940548504010375780147976899197750269133261037388178330835698689137,38332820853848377894452339757811661697702395416973344852998375998411554450230147278565158117601740975426588746866,24957435293893302142006753274596008722370341680181947341879099949509484551349612932217418852857729826846974917968314599842931,38332820853848377894452339757811661697702395416973344852998390972226758227964222808045194089495536698316424324212,4679299420635788317193889130592243859582811940548504010375780147976899197749295518178940222299743565910221941,38332820853848377894452339757811661697702395416973344852998387979071404974275046326898656687876114045071488296054,4679299420635788317193889130592243859582811940548504010375780147976899197749457777455769435663135143920510071,354246563187936337726579473214343554169,221990000487332983556174780021484921978,571203542558079628563707169261748518015479973211487305954074501967602290282825366495620825292104630641788,225985959915697976704623765983443854470,3644632099622890358545768162439,11419337376152437161584805543813892080467977354,42090562382727727232096686183595511774431814088377640587085029988177661161722345340653239354538514945725509510284,38332820853848377894452339757811661697702395416973344852998390973689241119873231643707487298157107293398132434061,162266383193863562340457703743324538513444116836840055515409645945359678623394450766484063466484360549700437703919257391064388903947452130446,27098200556015585089220392423728290,571203542558136669551755538928348961906832270001432492218547505944238237520373496428070224540027200840867,148112887547411795972980754703655199046873712032893758155765425322,360820133009094493633250073035625753020907086820653040618136297096554576563522151986683811503050293600270576098836917081776170156,194748527886597060954438363504550474099199276328110,4610503037946189583395686409600532285510245267214982939833153150362800,909406092319129681315980273455001878269321330830946143757160921892586021928262383908549177761851143988404,4679299420635788317193889130592243859582811961941268508133495558472908901172491396765781482482171539598976389,1400916559340927482950281747250274092035948564862739847,38332820853848377894550122458454553097189894164878183574817464389389728832787835571569609727264996557597001754094,165507790107230682324656245217744659953,78084736757594750023219736241337349596626404553305103686990073071295665895475765376913920481429633373550999643442431979866028281228784261121591693736702161816560767795037580410123840931961391325378618879]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 89926780474640882572794037146479812643490693964316170438929493430287448549403760437985164679876506217158390170921940739083547735352445277230565941156785651408280722000443771586891988474435077257378531325953803714797326164082062407362483193585454050991141357701939401065604095856808728910692000531304277226255365764190105424118355233317281877814649283394184236873624290480560136327210018818398814579358837701986393114854097820217933114110077530528832634017937773931595161088067834904115460458926807574795373800244552956671187539660139074643621425922947674295486514374357892095963532736068634821791241561649420945476424629849414374241778401302895037980935313622121617905886216703335499696395668143810333162220108814597212811281670587458972914269323884026128410949078661887437077119929872838136848641615990792814175835190292153524963857353006513335206830731653526682655610974912582270276810447288537072352989205116887124145432674689516690148110060911876534796720151442625332379278694796877478040787425576766431448807577290861801585156583049904749711080031274887651053547655512414727739328361442616930489928966755343223703784945560717893865387483073931805336779601801924527544764923436411438977356391208412468018375980531103670723571754948877115709039240594201860852951477243319104353649871702798615712318563152252254772053133563630388785412911635307264484110614082393492683623431828710371343876649539694424387151073706371048987978318502337093157685317748611222799699990536738566430667556502551781816129272390316393514699262728520776503798649948356820188427600138551807990403584506112305712858596847039247379799751245161749082173200016249602826144766280888033380667391740054040617289141641337254678410782496546856028421483481812253905524576766388020012143006006960168056270564252685826904991847978189187379171323736049069265768993413482783232492367314491265916992251431616265567838329925202525987974487533108529242155852655787801239543889042544886462097712060207706208123152468994817516709962852045474489113958048644175687929819209129384953862570027339148742609942906216074976694111965294758622471967368512561288426605590516430792147825740954777571111879993241676363619917208989296369420397753314783734138130567798777911518050006662853199387246418848071362430772477559779103635303973437159403866053340635973449637510033854844796688198684390093536342785954941010414078870973801850575475376356303669185398217358844220933780934982299353740309901317483459961695758383470213405917368251370479804415170284536032094643162964439268133602892210769682304824334559019841109808582050288669175770027065792672496015993542280669574274272665611337399055496548312657428022418243580353345315867121080102848233733358299284727294402053518128535872577536798022267426888223114225461948845047772097301164701891976664721685241623826962737295297879647362033125975973129198147369887540022902979352997327232275905131835220551830290711990176185716074866816294652063411648136042547729148005134374780664958589557464523135654468211206091435575080016808440368996)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2923872924840597328651607569360796778833680,29856974723795764439373782738970415,220665883797433188340466011341791078192,22717774487010435892056724240344925,329669314667782341148691582941773866853,42144900574278903526542727223166823269057891167730180810442466018681703375595371081147268067113561840839340143708872372234086,3644646608061449744965485111144,25963385919706884966282868449879925,13732644744761057487684876910507345079902993519765057775496,29856945013238510939116907483539337,4753998062509238268276360882060,40891863459700450932625502382073741,225985960004826032312846309133898262506,27586176758401172406582488152713195,8511596062154764362628864783968754381172060606224965355310806550683826392144837596529148660131825,1742373334908651885624056963305024961423346,22896839594830684622980577574443272464435513247928003054785267603220767419965376462654235665707651884035640780006239534429695348081534966,289791906470754029510015992413751486455,94907467507465010367350398410696822049484218276587553651861356955636656056725880314993376896322555351047385091519294162785396235151406639103]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 700480080173712692556523293624871889308178813278117683906056652254900351710572428109895732935053434735594974250571159169335409385533258019292518636009787127570872497264842863330296046277085590902115095151209313708450448253664918439675023004508011948662302526610655028452438560905048923624238280531337401067637168512821539829158509985769954402492602096307439378548182504798891254529918964996478434238531257215628476585294194571062548778644637247751760081458019486863951239677806705477847643214997127701658868412144440176896782357916006412703508018863978575262079650409666078969998298506032849747296262990364375529858379016657145861484543061420060078491006081651065026913826502799161722337717516554498883120872239731477226622203395925095874893189610832398615289761495175654160610642338697964675367476497749973497068160602050567506057898653517922313791594720429744691519512717420331124430796895512983794957311618360495898882411610713998715573319694704371253532709125974510996223480950301533840874315300789541558552617496449104048968095018114781004509177699513444048232470012682051474330064835891205675447437946878361769287810575675302863039350929258924695508093987042102461720143336594500612066630029758574420779011410025751992132555697183324776074596261711948151227842990808972058603734583496104466870466706993699613217381263137957776736910385066012210212868314110131279948778963582129950247831252602745567370617501319716828145978081714660740743269967290531752830099646114634480654166582431398945932413610437579146185516228695649100530586650405271572012946196841048894987312504363391903115413044626589652265178052062205605423921944224942339391728342468193823625279111694132932616944534112013555880536854093601090028332908031939049183008225391656299944937014511976704384547256088444957713826404850765297103591486625293843389343557623457588353199202612443413311878640904461755809762827633733312567394637238581744767066720385700349722449325383113164417625304912655454567240079050464391792205408392535813688706303877822898459632045061657289612299196890067920382871526830413765267338969471528225233860523407845447069790315539120413183278685663572079036500643687314708059355137668423999448065660266903402748447382802380560703549898110852040758604196834296675442185839364500117241890171581968759835941776295739742406489042395807412307311298805062478873815047188059418101126798653755199321038025823960903275434082804863365298081203102014711712552450211065909954379725891720374004109202038603818802676042621890547324542649932032987128247145623416110438717103320847596216965384564701480918093422725725904593155553770637383695578750598468766363956541210996938281759464893936075131306163385870080606861953752697518720983277929907601481304592705187521271571381185485936851764851481177850004605686221590497733939920000400961375124649961377747727496)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4679299420636222197725116744742934477259060136692719099533216383585242507736786196001809204943527570101610506,980516218044207988565208049675,571203542558079628563707169261748518015479973211487305954075126508249901401502056344382233391061086087181,212692056859965926832136617351583410197,4991224191936953688893709975346602931691340896406002634006427579100484328380893000951854222753332480576694294,4679299420635788317193889130592243859582811940548504010375780147976899197749538887282305644302795784822302744,109644454175810627473534302999054739692708789784098567153307554727224150878503668438834207251427862555,898207368608240660263193010168256427683998394039343111452210672756153419639441589536539260131440542722076,1782773906576925186282236258333,1069691426925276478632840243230,7339766774710786916783191543544501152110346413848578090859551384371157418558897537229047196357130821520435231,40888108580347524619417272118039371216415464623357973577780654727991167634432489803663701606984643819861027432480,609280296867303917101282955974927115684978136768310868408987741589414590866808227655255732517728736618529,7339766774710786916783191543544501152110467741836705902301561790549679425274390269705834319349357151655143458,4991224191936953688893709975346602931691340896406002634006427579100484329710445792596253533720077046183471139,7339766774710786957524906748749891445682139872496572953563539323770110373165708117295802184410791527206463524,3763492480380742175149576857637,1747805223165612392653747998189517231204390,609280296867303917101282955974927115684978136768310868408987741589414590866808251834362330544280342472743,40242826352383154432911458860181544,5159836853800137316764074813481,5278669425574825219746456315946,6770979117945249181903706990101022397749475328000588786026796518464812718097580251745323120636748618824525867,334955385490206921682266293190978529004875486194548519549179123531703645261270956471856561231472065232650337601562668,60127369418430766422287905124716553440803270544392087678148389442245369917694455289629460321866229591690256164909,492563410275784838531382518781678005787060392299659982259793438916621402459469173733136150488471231842373007432591406,60127369418430766422287905124716553440803270544392087678197441272174491375918628319084419827532526264999523493935,60127369418430766422287897166937642388518875872050206874145505021572265853098581777509822924778275662323708438576,7339766774710786916783191482836098270277344078594153656553076945657265626164256431597202808791527270918498354,40888108580347524619417272118039371216415464623357973577780654727991167628987971932958412469287186119062257248307,492563410275784838531382518789138461461700175733373676099524298617162947750912792740590084441947798357507754969638964,334955385490206921682266293190978529004875486194548519549179123531703645216669466074795314948400628687353614589601845,60127369418430766422287897166937642388518875872050206874145505021572265853098581777509822924778275662323708438582,4575734696852143495494330951735,60127369418430766422287905125627253596398947233077841320742697266301863369764897791273495568028720679093801166904,4991224191936953688893709975346602931691340896406002634006427579100484328380893030667251606912834321762068537,334955385490206921682266293190978529004875486194548519549179123531703645261270956471856561225427140986676411495458874,212692057474045842272445436725990041659,690804753951394562068161439286520816345182197283016052856672887832992442134858111784087912120758210054520618895910972,74559475514347272773097493259040251546602415386841570503690133426568425806964249370183169032029207596555256834109,285804709201811064169026026941120456766,2572472061417549908741420854490879527315464762803452630794317840609512634256560002296315419433521350135178049310930610239,42090562382727727232096686183595511774431814088377640587085029988177750364703140193312551229609736665010796603456,26611551471291587848570910898628674,291109219548633836937931445304519693808526041570628503146801775830275323025315554542175235239923500255632784119911401890695456835,41657524977319447509379147341180510025884494833732,157130338433506683903088477199329891199830707316806,270801414923405202415777036700581374083844567437243149876168034867997021365049350927060769723274869810133814438002211928645150791,44045426392711730179840096806106659304309947121661748122331090954169259834414325193681539538456295242592219183625546007423048,1676260545301552901382340618968583327043327390255229001,19536009023835409548865819307368437750262809042213230419564973153748102062371422763675320002424806278646643622088689383822704110620223562,12358966026938541713626438874025755674376461530938479880268,358114513601182225176094700475309511466057239792042195716179567877767131060258546410324938843842018739352081102936381712798689357,1552867664385369772896907021131445814808433695094626521707509878158787966348700323543753173515696501590847158695421318206088898783312,69726994941171829658781659293348909553763483192228404377081409046324640638881065548183109333164337233,2313979915028008040275751801677381080557650,60127369418430766422287897166937634977826158602692442797008970505766824934344903817120241948911292474861906143315,7761149374248367142910912776146210475001096276,3712319155135421304552066076047520547877956952678203348213622004150712665410796774447659928719673863622147006750995359829,34014232583082358616608751840467900200392389016911309017167114818950375510,921533980223490310388024151605154321805061816319459314676545628247,1269252068551100783196661989536552886299556817265600600,45039895208108330088124845924637652186310837245338396765741992571719628534643089592743137840777776438222481378869508801931354,60127369418430766422287905124716553440803270544392087678148386449090016664005278808482922918918605336340408150108,2009098880077712182611919666799948358330465,41944716373270625256885196192720994,139213606577682076026877718164925830325994923632741,4679299420635788317193889130592243859582811940548504010375780147976899197749538986322346556609153130354026598,5120321914200544736655003854951,397747368002151592428152937,957909103716947148875330903180857513886662430120224877,29856945013234526370321794627577966,212692057483963869696599867879135684721,314022468434725911711353567295993132627578023255845641035762696178987454502300270476618238130107827523661846399789170,204715715824816203021845010916611598453,343611360027686931152521571837562431607,42269779647145509667787327188379770,40888108580347524619417272118039371216415464623357973577780654727991167628987971932958412468549154204535178242173,30830530399283614961624373072930942,379773929746248501462399424590293098635811280292069381699736630330874597708946394882781352128009213197131026999970392803370969215,388075961733464935182215303,3111309755362804191231920499942926803893959935560795423337562047040458725346437821056337457660328941776204921962099969614446120249481,13070103765463135331502226938910752933639117512372444571786,44707944968897540733520521791310009227736776251485889190802069503203945659700386690334503063340007784804738226597521822689420,24978582482752677773676609474927615419144906899,26936109630568790988305232090540186,46359788024699846348963921021461790980816986896726290007067536691606282642358271488811119823391305985719229943341194483443872,2341300877963919657615828588600906279725217,307072357441421165152500755487147993252,42269215117471162128214846781696322,10714348990231995633521640713852359135641735287494807222290696180920578982653078819966439387146582,45698066314687351768964318228085617694204058710593985061435053460014929313676727162312664334787891984973412962040528704219479,121319355060043456867103959883122723962839407634776,3307948675236133855555488000348,204715715527669489230079178401102571869,46362088193163469463103561969424504128348162627526339952323548398280621303453534200122532358727443144340423702208410015607144,38332820853848377894452339757811661697702395416973344852998375998411554455679317609584315274490524683027609659753,75910786550899694987109458039997692575325032978033792751735695622995661434215221409315970889892578253214020905330,2218353068111508244670319041470579215753773479104559903436192369060703070062411915162848966328776358621165351350678277332988489476480,5528023934987267135700178046142291616924737067378869602536589409866075568352961572096856002818093112462875995217542097285,94907467507474488423020893482681347062075699626710331273902413113243846356032803088904176190371544811629114703916695094877426773569887644039,10714348990231995633521640713852359135641735287499557370231855027923589833894910126579589278968203,5890275649405061721445153284089208144013218536792885445019944906546903181474294422229629092244313631241644430,5890275649405061721445153284089208144013218536792885445019944906546903181474294422229629092154221847216499087,719027789234016323418597627724591130733993650989551073586590684002158928203306308274870318052539401087402,689609666462926608181931067241085902055469783854725065211048211381342339540123766737740132144603015594942485101652402,395289707478435967976068671127024202018817092646025776855759942355107390181407602648622864931973213599137217565010431]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19536254808505092679630245396952910801229921011413992497538124107171428603642138428735727498215162603609346395448840545898413542827914934794807204351073507050575068378800575424555286313934553937425050652396596483880470240258442055516221566307164731442439530051334447026270930372509815613458224904236575874366104044741973320982307569005522937912413503657803698548771200034398750217109987595194083189188214345068942103317789283266485492739021537867971896007614514157371361467225053303047467710621828401256637252969627239363988661801111650724609056714042157921470367335898931602039712528923068241247346640444276334371900652573254437761430378604111517261718296417474661079886599654858619586447884146373988629619043863522640306747399194003143228319273452935609805157324423886840700602546699636813278070169048118820253044743852302060447360561565564039206824506034284305487978931924923708046038266524246729111371419490329020721825954427199630507027843206667898821840181310760529199834184205281480425957029428562382026977067793844592767837559590925167316786596274814693225961611509076450044837873413918155135167489184491782961036666715438644405559816116561726292973042641565658764757338371124488512452122984146897093943285953235106098674333592472145201333536633932373107694621303092640051180842670548700315502294998396062884534523698962927251643212523139298527340477774582477034365856313080862182522673945380064279036697500762548817355505615479297044913525266314382237300630982589153930862359978920472490832234744994614350844250729639146283996888572924294799683308554202442038285327401938396053644442336450250117944097352565046453823809083013233573020633401779376502899952285756286759733419386194218846755814237336725930520398286591519828128983821832893583632084467331542938881816270784241914983805339655613088377187592258970060627338590239920600397928054265528856335174372717241385457808503565515295661432155547249043299365931837261258552257850431282578735452515470739121762894542293230188427442305863843504669609568654479921876467105681130417705765121317806520279761981911766529290989363024774153801229000732224939414473005291287022208789811320722532422718832757141879051904466252448165583304496489919589959863873912388116718940459384958347890668657359199586094408458721240808975980282195148444300198727353645009130292926835354783570932482239348241132043773132498259603315533907388124605668382101898609788508733340867282987431623793846423508941387522893523801551392687620450145963995729670971453798732317469120662174379655009051375534491402400945388502610932187530332247318643800780180439799228478091450475802671319372272660756900813740489218646331715498999536613813524122073201401732939060166605457920409598535112029424051714796409663212443211838921165760390753131207544274359585238037789170597500012667644053613525114475904607559889529194817804706656361966651931752183854516859271573345056713212004987362774922462924286354170909682961090837681176199426964768398857909108675190918745542481934664517494752947701268989995939457933003470377977927964530398380035265317256950937464520110750243653435655106326281821898100476900348432683225888954560303196075494695399342688052270909755996402108106066016581261751860849131461625120394327013739450103840)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [26527443219770142307614341143238226748857223023120961233642843516560781728804736757319817230592305510888818343946342012922389,26045099865821509456430980313721386,10714348990231995633521640713879333894461298748695121311941604077848180058647786204111637481368320,344805887039305541485336053216014432456145421011989631689400565663151400236829453030631416042303726596577400151190429,10714348990231995633521640713852359137449663195916579764360960384849416768341353432520367315987428,87771946927980508229809280727878526039177095475157460765005383104795002163716229462316668696265862124,4991224191936953745931713962762433948795221238631194367546867830380955141290038760644382125316526320465849325,719027789234016323418597798192258609196186740183999510686092818434823329181849354030577852345148172774394,48253138119926265622078697196685696709512318320423725157232620331787828955569513255390179122363223694085523090431]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 87309932807584816564270089332300204546853871058595145871147494851216949027819140887661152105853236174852680761927878962799869191517841038440505908198010362831483577995984916822202242304113584281231243035114963544987652577527488311472569785103718881152054355123888135799666944663913675483704400451447766994298380986811877838682153380734933789846574994050179596558674813604224631154721767174531522233679236772866031981805075999521764102235215812776206332694155940634125483615422568558421835620225580838653854680474252490143534696114856186857334004912193478697491215726456200761510511613815018849116505324050230269894490544795465541933061845891398139045011313936744548765778868939029599590423647052641133278486423277493870635714042702860675333847142524726009556295890972994182551728832043917776943339289472917608685210440116650307549163470037467373561105426879987908595216475956500627733430041225116230243831705931782878227627392250872884436253938460874464366354327552173181599408104784982279801174646894866333276766864761030334069500396036113171733912033558269377458907004358852252929066314194982400798225280460092394874160524526383270998348643045865947360828355056144992782712715990150357477995565797089153301124528227973575141179903656549129309952401298907842925175593767589055351761215734374453263116811926083406031923923784848220266751385546220876829535611406664645042866068455762353607883208232158644362314216824667096867834265249333803680851908052226678386647806992767641919441378700394104332624281866454223401160859212118215136654620491412393975198433623589062540985283155076249566915835231627378386816543133544159512640301120025925340014338731592404522238041206417952851405514532273781661484908904472376912071913377562564481450023654587541734232665109011682926816991199684156071525908630577287620225048024950161941448299604024551058179273028882300048021782160605836584745240718454815483102802959927117937808464958796129929721693411812993812698525525132810718089454567622067494796011625778125529504601800553977894691839870713145171063151945104582928363600215790191806315172836571384978632585102422861448357134969343904762462428331672522341527806516753302387738935515850103835329464689513967078208597007795320909386638399293079611516272425985612869510821211290641594441452564717735562975948158092314675935049651778726459165725849781809394037470374202751666242321694750883469242313922481783830235261698323983414881231486190149369672990635613903924556682100801338895087844866220187614084484611361040290119253705810568902139233019665559441358079649948984065881856003446114018720328102562064222039176297577868344761491408198292612259348215220885517050543063626438378273439106703583482351485478754309315683053887393615899372254135342684426372814864195192964990843313359009482324)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1307903929471679154482622157452680558550016514586768459752282248508855732734599044908082900100,4679299420635788317193889130592243859582811940548504010375780147976899197750269153068078016744415231400324229,34401264526974473646414918148336775,38332820853848377894452339757811661697702395416973344852998390972226758227964222726915555674888728879748157123736,11419370059213562200979112585139980305546554521,40242836255903469112285819234069665,329669314608361219262993334145736158371,1340496505093030931862917288467230609126840008885423439762460495698525833530812432207017258239,11374692334266168799627486669565117960050617600,42090562382727727232096686183595511774431814088377640587085029988177661161722345340653249028601529110162648968449,27098388713229707026021020586585347,402582038136814802204470536,4679299420635788317193889130592243859582811940548504010375780147976959092100118957409191997042391934096747787,38944762048520955777485351886531852,1069676919372557115727129193741,592299738460408364037463839042626983905810980080663931758822599158224180772848480549721527342168973298024055891406098,44045426392711730179840096806106659304309947121661748122331090954169259867341592287276620731861844953786088241760793167768854,4287430837577995123134490945414407855252064007385719178610188228970344441628368208180921706030915505173827358914437557528,160032398925138033782209659296140571530231639739152441115207001544380446614591776889008826800807723654641946776202182487814081514777950137644,7339766774710786916783191543544501152441805486375987265386998872028911753782834214271066798014886570356747666,1039013191181001509109968845699310837545417549720673025065615551225350446557068414037094673878,30831689114788491701978873265040855,38944762041267400769707977877269976,60127369418430766422287904627393317031016849420140818291530529663112201900498895597553930227789804407828208791001,80118163883001634858083156006808456921698865920301155933577485399226832862663544111715259896273934910442455543258,12359480894966119806932607741258271276365461969278984924636,571203542558079628563707169261748518015479973211487305954074725094841645086955561866648408084288133770717,38332820853848377894452339757811661697702395416973344852998375998411554504684631798978947797252927679743865761246,4679299420635788317193889130592243859582811940549106661191219889104981292143118281543398401054538822550924767,4679299420635788317193889130592243859582811940548504010375780147976959095423432375434659335795550777476492768,4679299420635788317193889130592243859582811940548504010375780147976959092100118957439417798899933075464105441,4714342874379803979978128141794,4679299420635788317193889130592243859582811940548504010375780147976959092100118957439421193425121605085933027,4679299420635788317193889130592243859582811940548504010375778320609252475966665071652256759027293683716304356,4679299420635788317193889130592243859582811940548504010375780147976915533962986535372083456379332206763552229,4679299420635788317193889130592243859582811940548504010375780147976959090105952415495406768329083473094618598,38332820853848377894452339757811661697702395416978281768478473331548006745236424800144242871487512851017426382311,4679299420635788317193889130592243859582811940548504010375778320118597961997067740844372116446097996261731816,571203542558079628563707169261748518015479973211487305954075126508249901401591208581163647787362808868329,77713256278241229632724327875696175805666166990219036385973219449859775562080845275657233262107315981141795778026,78314483179431330939064034908474246084674341722739566272874285938572021072510185037183940205693816769117971131883,79967857157704109531498229248613939351946822237171023461852218782530696226190869381382384300556693936052453354988,79516936981811533551743448974030386642690691187780626046676418915996512093368864560237354092866818345070321839597,78915710080621432245403741941252316363682516455260096159775352427284266582939524798710647149280317557094146485742,9853441257835905293508650273387027246180058673440147194882635728508188277964790779878353160516252260085378543,9706657346412540716765557736087693681969078514133377202963430042787425213895127752161871973117204216145882608,9633265390700858428394011467438026899863588434479992207003827199927043681860296238303631379417680194176134641,9780049302124223005137104004737360464074568593786762198923032885647806745929959266020112566816728238115630578,9486481479277493851650918930138693335652608275173222215084621514206280617790633210587150192018632150236638707,9559873434989176140022465198788360117758098354826607211044224357066662149825464724445390785718156172206386676,571203542558079628563707169261748518015479973211487305954074725094842974964047913913675453505875986198005,4679299420635788317193889130592243859582811940548504010375778320564678210153124042390273423021441104530746870,4679299420635788317193889130592243859582811940548504010375783436355583192281835111361370070568470447598448119,38332820853848377894452339757811661697702395416973344852998384986282408384496700600127634244645448374991500455416,5406899704712899585503792119948602105010449081759442575630228790821051674273431302800703127360130720137853320375537085945,38332820853848377894452339757811661697702395416978281768478473331548006745236424719014616549238440613665040346618,9780049302124223005137104004737360464074568593786762198923032885647806745929959335353218575845023329288302075,21073691127130314086313233803581650882438096212065382329261817916760361167485428090177751115031969788726788139302154483641852,38332820853848377894452339757811661697702395416973344852998375998411554504684631230992247103795881167683374394877,38332820853848377894452339757811661697702395416978281768478473331548006745236424962443133784024079791838128614910,9780049302124223005137104004737360464074568593786762198923032885647806745929959266020113599978520351361576447]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 171072609095929599106521695078882839517618982667092881673210664239788718741876934676219667821105336462220031992488480684992967900117320285885967907613513235742278126919522034574776140404201083778484595278254207663536854138477607390132214517802898966630059626387121981449640637484402893489471542385051266705684068400834075690361839836997794845746298423062710662088219319817390884297706977409892324869733252761866481107156797347861593318586017325707417416619433195992863230587313545360227338636510205828819505325520645625101439649771278867855353374990987657160970531413024385637156522302424413113337739553065612312593810909746627536992513814857472324573456334368454159824906461111843064742591054722779489850950876928663274429957833811885065344524370033399292839251364308576175767388288080674835115008686671713252645779724262511777859841000543289937401548967017968504646083501962787067203626116448763318739431695740838537490866132296431279816253746305261907329712818976270097321210613497076394064543485483664686654378037937589744872898750022574839466040906158168900400554058557537713075981116683250778192291630015186869725327240630451547852509118386192478010296506181503412890919760973789810508734244832707167889607304288425647365024211157115689487610100096380499009784608078119268679839704904373959303702491836187932296918452316689760648329562313297551356490829760615582706175891375655548306332449482078556492795911311938566755439453267464344037063153513381162278100700298086906198096745546651050555068857347971480110034328321780060401588513593185710641132631200799457973834704051193510128561373481918403364495279882928573034725937555305148605882533826066510804946110567023568652885930734761107153590959936082056516084864482116334922536882099939574170376553915220878058378358072888019601043762713239719430244098132998960978044313056640275921425211529903511752487661093174303276752498952834335720069619552966968343474636753554381821465845328247002362247387300748785219208204938723217706988130697183653579271796347580259755822144398932484476339779497455344980729873164660964240930457337979910986586949157354013912651322277235672286069364102609471385422683705793221210252709075070210059526947243438160461325445618714204068634704569388729416894913222813230614860301934304236475651807635535211030380490373478368144115050952532322041673418048082275736946520006688871071330154753560030713813895269548595004489232619923878349187689392339612689817768099095297653557031344423258661682718901156955367249218527989326814381047707951261312946393375281881002242868025780648050734088983746407209935133962754986513353421718576357822626817712716283589016252037419267852765725993277105983134457337013186913539823696977717896455735002832798651762813574237886302205337743647263029743281733332471627252846095051624295147629427800451125455343073996164527300241990038421622942778061583166310154792332197235817463965901348016075315808023097134545749401286029017522851215760874461401464941455471276716439071357466444645260904992683625444197374751955744034156463755328122417637299514754759797)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4679299420635788317193889130592243859582811940549106661191219889104981292143118222108975674883257511251652096,38332820853848377894452339757811661697702395416978281768478473336664243730466709161906200015832495936033827958273,4679299420635788317193889130592243859582811940549106661191219889104981292143118222121067884918763358194347522,4679299420635788317193889130592243859582811940549106661191219889104981292143118212215129718996491900651941379,38332820853848377894452339757811661697702395416973344852998375998411554504682637632456813244702562143798231674372,38332820853848377894452339757811661697702395416978281768478473331548006745236424232157545807464382450039678676485,571203542558079628563707169261748518015479973211536351798789979897526678086129820270016793330280134979078,4679299420635788317193889130592243859582811940548504010375783436355637641449200182792194324304944170654608903,4679299420635788317193889130592243859582811940548504010375783436355643084637518373786280379965877698942840328,571203542558079628563707169261748518015479973211487305954074502011162421906446575946051058114773469212169,38332820853848377894452339757811661697702395416973344852998390972227204280995106990641476674460383677522200604170,9706657346412540716765557736087693681969078514133377202963430042787425213895127752161873006278996329391828491,38332820853848377894452339757811661697702395416973344852998375998411554504683302165245835496822057710001911344652,571203542558079628563707169261748518015479973211487305954075126508255218638172109511643387135241161387533,571203542558079628563707169261748518015479973211487305954075126508249901401591201325985182433920696823310,4679299420635788317193889130592243859582811940548504010375780147976959091435504959516734060590488403956575759,4679299420635788317193889130592243859582811940548504010375780147976953646917634224501318646596769498886417936,38332820853848377894452339757811661697702395416973344852998375998411554504683302165245835498150313359699592982033,314022468434725911711353567295993132627578023255845641035762769804624295695028555411431875548465198213845846344183314,21073691127130314086313233803581650882438096212066287175855342027253226627878288976417330263105773410143386128053113085603347,2572472061417274668739408423288775742485119166511887491364968007417036275327811002600822214763874938899008594732399046164,13993059674162261238032778980912827731797205770039696681858759411072094212769248909515179931759536000154071559390231227695900878434315797,2572472061417274668739408423288775742485119166511887491364968610264068009867648789022683789165654123216325611026856914454,571203542558079628563707169261748518015479973211487305954074502022055445494202886287547568919174029880855,175401428183083481921464366653289968014589962923544,4679299420635788317193889130592243859582811940548504010375780147976953646917634224501320712668149944806387225,38332820853848377894452339757811661697702395416973344852998390972227204280995106990641476672394312297073864715802,1191613929833533011846217948922722627996605966049000970450821798714189584387942201129339635586944704032283,4679299420635788317193889130592243859582811940548504010375780147976942758546506752362945755061235210027904540,38332820853848377894452339757811661697702395416973344852998417912087420462974823095411221153337815796253898944029,4679299420635788317193889130592243859582811940548504010375780147976953645588081432859339843762539185798491678,38332820853848377894452339757811661697702395416976636263921152130622088761284151811381404193085560456568562101792,38332820853848377894452339757811661697702395416973344852998375998411554504684631798969040647504728526461929106977,571203542558079628563707169261748518015479973211487305954075126508249901401591200117059362819291522117154,5376638963954068625468761817151691809608147841999725112589244501241364725880654870974979437441511164155433002223404166691,22478475410929869639033859881537504129908244339952073343169424007336968745011147904117666169127958778817415856872782292954660,4679299420635788317193889130592243859582811940549106661191219889104981292143118281533726994407545398559354405,91052823015155026116368034068554958087206849621497279419644039014409931662505619284101703442442071590,5376638963954068625468761817151691809608147841999725112589244501241364729900096714755446866474366894518202490400276590119,334986226591500881869254932034414718533,8141538270703694170221103742613520822629327571922811924038,59181641068527588355655,271466519819654171010117584679452157109381282633737076769868888736903694843453544112343677662268607081072703706602621770504711924,4045166370565506415284402798769010878232063656136861768373124230034880936875748203945697571304858589195032863163702947597,38944762048520955687408947065433949,898207368608240660263193010168256427562670405911580658411086335613743743060385021690177836535402626920320,109644487566905347530502763331064294846096866136078094154513985233996257948585385249885017787974397827,898207368608240667225839981295589992845066186463589945264577750657117561708643653185694670401144858193808,225435870600851580567897817950514244064049807749568249622738211673302785123640210878093144230030122038265720624375706844284432283,4679299420635788317193889130592243859582811940548504010375780147976899197749538916997704356627857735466200989,33138002907672628297133494223565937147141269852751108335445175364483668139614541427623010290042451750353892952899246912286657,108675438570199583424655025989298521476757013758676887536054217,33138002907672628297133500238839214947899783735848723105232088931441771256566516407401758516016968805381660304110780315447252,493794722969422169834521826009174085175539115451982384752145975428630453501340357530017933270308176160358559450771418,23170779512929511210420654541138953287609639925487825899695520994500169883205255369501865168783126472094715556383243036470435613847433215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6052468600701821193681003205939794617126518939410918838349801679754378685238833960199673020982220325696533175687421919591747745048690658236943807000887279665900929905772660266314786957884038093063196177262447540264525801722398114324004683571265652356465651673694078365809944137153854175821068302303484821420061076969824341815819141399226510538520155799868362406225266149999035421992599644606734703946574366816873944915836840805093046011774199686419523896872109217874276188723445222372968761182287106468755189465719419910911866479136896247936167011781117464499683137484038052266702649610362789677124794166265382830832744456102876897305347712935904774677957367546480517492976885668210650509784437230010561515200221901704520207241496121702399873339299208539327446992644710433987851802359924090876029266995155957949923278014847199284049966351031561511959049728762349319388111327231884385652195731337057808357948337699116510336604711988058035080912365213396665776709043473221856746144233248415910709856967059535501066118351882811852187551405522409470643172186804994081332830869392671038442226748338517091871558020679942574285699107391635673712759368626551401590975185857089925817938716137856153098624964840883297159001538301314778908009981225836738040278169427362608383649315461874006036577396929305976987572134402763592646048476845295946718831560982867321761711610422180013033742789631035935127241132494504352932241818509577200901098251004710699431251576652586207024560235015152136513422463914482716180032751715603164720277959136411542048266800946372192267060264930294568224008038184646959067742962435569702000237992149606219326001988079530417096299847664773735704963845986119385016234218902603482087856841991368389110364616292935658683141983376322977131245398404358342357879832768291017224872576689825680889961897865380343832010638186446009238505372029645930876144114951639757314273968980426082855961956202423203493548999486368898408959946296380336255104283673790714053652308469900362038963244243422735047018143935301558663859391496791581215460381568097472893510217085634862798795788814571132181008311498869688091495797584622390943434429545665718751303266909978072669666151907526985802899884096836909982915807828705835687770192225301731130438791579650959442961613695100377654038357171726089153940161128468551934509337117248042135265869293642236107275852982127892599756698062028262859264333327836439674783927088148958141082967813955580530416825646380340689655103627933244522385639546198340182935950262020290177225623511860078781026874549116832893608718490473541752851413522228208104865138390688856731032317025336254918997847422223816544813622212710093419962463675154030939499596600505877686258657019815360669167090698077417612149864862900678479705883094876537680192973681778340017155669537921068149220275956757167791240543555815186062062678192442689685484962318096569482932676549315001798220336730153104217042869156286254355150014906464293107791104666256538)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3773530191904228770289546702974,41944884762134467978513310139265227,38332820853848377894452339757811661697702395416973344852998417910625383558751847897661441707637891075101939577194,1633829685685196928285573467598181064318251457573318259854064720405556740696732917897426481515,40242836263158204837813273027326317,38332820853848377894452339757811661697702395416973344852998390972226758227964222726915555674888855002527956054382,23594858167529844208449983543747379276386775408,330047522103732358644609394,5013532239077846223387211578621699982984410225348121735085577938426258797172555107788036731020662525006922078713809056128,38332820853848377894452339757811661697702395416973344852998376002065620884677888978274882068166485364175186014594,330042799737249488999395716,169496773159288726130318943305263231377,2703754143861522418953701405074,5009572180864874260986597574625983702315069851086788787624984131620685827375588049603607454737949288248226240,611520041609481721311840524246335901161507550181492771926877945754469608645194802750902550728270365700545,5009572180864874260986596542509019628211632295061978554994296918261638442694716114504510480398921623966691817,5009572180864874318024600529798859803980516678764752431693918115410826039850670735969058984793305977152713212,605597105364947303510019914574522730838189724091050070110362939903]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 15794282349239291658467918032418529714311002000265078844433481716063336627688111135178599765261451356126145155999910009555455699823572622920993205630383239211206804068046508639635874075981732965049789801943526911512023673245074802513372826014369300729669319145967964719330459037096842766272167637760986587561680433253814573830725832293521209959295816896662546898557973231776398995078579863582259401297775231553298573158228221262640697874515328312592786180161265882597610909329390059801309478168286882085887677133904321728760849930290833711149959442488727243572138098963677240125726311093135591202451141172389419931905250465626365534243558412542465020652529715712735141573658033184773378703934938576693737691719295670571796368825135522409828891471013752716981251629224669067108381352841819848626280252935193711997192877290985461497097649389015872575295872829362816944160550131579746362508002812666380480711077341449939196362424931392626271492103962837732426855984928263766618896697150114637807724561608984318499968432938364258715283238546755838999700807890216573445193428252973316958246466230302313965368008454458503368840155132907957678656149299091360636679532490205832122160295211379097271360391156402792804157866053176067354849762987823719359191739253020204518154690320736478889574442648175525728476801512039199784705729828343404090334567185374581321204234460379275895262811501054553464574146805892557355881071736865694278930741726958188885845762376219769490475379997175460469159840849191862720563065150005986363521843666956146341346589850636180563386107063123282897870168805379547291908760579115097963860085380447709230023180013731702052456829979532378032878459011731772530597568186067744781829088889258547721939006409977141515755812839905477920567793436947453092296149473730867899042380563786037064995091138165321738609583683207411334085417635186393538432041336220040704345582048499359609435335314165766206091349508833387247922406607318397610834564358204301599014021347764828163779294648170054628839104619345802646459140154551568210429957583754744326533374298381010513233612115726680019019136986962892828604922844723551677456541887857347799107376214869076883219278856501210838607517274007097060648122174986541119200191573291201313279447203080635438947423895379045158502181217541814437118714238314349138871607529077649412987075624831150948514026809256519327954572107106285176108633781218994565869238164003324970928427111170409443293527697158564285705661652263460327175832545865017064231025479600619499826663807642522387292618101733377850821231147159526743812254179840828549309454082506774744948691535850570643382354884602013962278599334689620459888930692929325741329146137067590175049616832231634892552267891056940933649712033960829753939951817208305590915507771043105232083153459803310578320913030236074556175570364)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [529502791084904666620649706099929235186392629828476749891455957369470390550225011147683267124129184994948779796967992,4679299420635788317193889130592243859582811940548504010375783436355583192281835111368623920706120996037440373,1112348475743568490200851371365380255089075548794838579691212765370835127957318721114476753782,4679299420635788317193889130592243859582811940549106661191219889104981292143118212205455360600215312058659703,38332820853848377894452339757811661697702395416973344852998390972226758227964222808045194090823738300423752233848,7387815280415060154270841510026186832458262745965438868915103176963012,571203542558136666567694562860684488331112679689013172206437567183125865773999250616119793470489552335829,4679299420635788317200852263052717697200259430064526837127623626202058753344822497012100473865059166043878361,4679299420635788317200852263052717697200259430064526763561850256869885305189175244920955421582502903196791798,121427358792244473556840729771152345138064536597356864477913996478183219999111667065979576896163466618393709464904199302998968710499720635251995903058045854556670537458469560699553217526215679]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 764652652044325512228006923191710392913076414880321607566967293236520517245413092026784134513054750857639104238191250345489739547785140566048812804159240226504584269151931891645367823326597525265734375267880095079316802488349891677752731524432706434751959799936111610287074080809976955145548761496045231057765472657880757217107937533781163174361548125896501609104172083913385749331872722052718317230801364782642345056829115691362851152270548432874797341031729919389772264320550530491798242927843837573563810406101057492083010488002855877166195834826211468827665727089007863181066350886948179091162255876329279622014407257266078721872807833615223573784225745271852041837520603540705616798584372756558394095347248740709974212796432310916853034730772390410159228375899153173443451918208949383207985845876616280385885897290796869326701967521758448232714363086238488545601323781488885048253129790903032994835268154291642976649913537550773762420698673452586188747646130665914207957124321415989981525142378379750784779175937440669991361330312926754389016075717078634763165054861540024240655313004004925565848143183074808599076185268487591110344990441204663354992373218231526166799445061375257655532444423541048919269401293298117005519877588820530635592792321768589752750155270562673515142209541820800997382155927734984402622952453715985672484166844442026323048863723054576729160605534040606506321618425118392144599966580845308791372309251640756936249636076100998192042303596179890678464837164385358074583318950821967787125096228373486225767332819046377744084660339215114342220458244193413680644611047534423186963840505543184947394040794800114144662886599464931195962809884023425045073216250972115757065741951059980131074104963322738935157108450292378020431851921398819808814074675162269551356351271454279517089143927484245698531810105226997632056547300247057211172874339785808709037299400980084213691666660037109996339905114154606700105091345674357556416411844018699812115286065840791876548734391830247303979013362235900719994816540879580798397369482595557594560386394827384546508567524537829168973323843144742291396038245168628630867283551913699125605401425186099883213498184537243893374993023703404534262625556496128061377185161887955495863096521684409911783101366896896859945565857809835825705889204403144395061287124716301640840564177273459010150386546610456616194472047780639125804450003509523115169005787639750421852007672183090696823291630438689069748849507574546102116309585856750238806535047842194510645224061865254407170262599371508726454120444813236900401622928101968818208518113946664949570727747805999342629849973875265581306708449271128910693319072282472100012005806415830784826363547980537694250937505705444232294338995062465266802275411611896324579353141980946437733908935219778298754917995918040893536165)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38332820853848377894452339757811661697702395592222871618629595615010203544666274835298064950282285793999683957824,4679299420635788317201846909525539985797292339098988041740571020818874760479136958765963216150794072720782401,571203542558079628564678577822941561338448510078494899267098333004215075746151404987826404728624545641538,4679299420635788317201846909525539985797292339098988090792400949940332984652166413725468882447467381988111427,4679299420635788317193889130592243859582811961941268508133495558472925237386019847629443102590237481103373381,314022468434725911711353567295993132627578023255845641035762696187968382420510592084739575985503821102334244150162502,69726994941171829658655660310272035890561520486194916190706127263201905804450511657054347851601130567,38332820853848377894517529882833223563651418841898911042373115179032561138506331889175017031721381311319724110920,571203542558079628564678577822941561459776498206306341277504511526221791238883881774949396954954680349769,38332820853848377894517529882833223563651418841898911042373115179032561138506331889175017031721381311318113498187,38332820853848377894517529882833223563651418841898911042373115179032561138506331889175017032901972932035524801612,4679299420635788317193889130592243859582811961941268508133495558472919792868149142340305405132536682333189197,571203542558079628563707169261748518015479975822908753434264594540151341902850235893162152443552240612431,38332820853848377894452339757811661697702395592222871618629595615010158943175877774051781878845740497276671997008,2384668572621614244316675229364474530903659966080098494434279543258071602321911821317912956776702575836697392943536073271430300677201,9101173711791161894738305007128952359280316207545767860919294478631670494954897204105801551898464036786910290,38332820853848377894517529882833201319809599033865280033281365322333045852547174765043573383739765254883471635539,38332820853852205650104762704526835503682154256072291708272918921951709207705544411925398372549502886707051213908,4679299420635788317193889130614487701402619997218184038856150347714810164605624839128566128196864706173056085,314022468434725911711353567295993132627578023255845641035762696187969113349871333401494768958379086453594432538260566,4679299420635788317193889130592243859582811940548504010375778320207822726178936040258224225531301787141780567,4679299420635788317201847820225695581473981024852630636048395077312326830921638602801209378641881476265784408,571203542558079628563707169261748518015479975822908753434264594540150012350088306891235345200827819209817,571203542558120370279883783213235133131907158073357603255037731957169682556731471742814458389330231669850,453161404079390359319103413491409370420114704005944859553024003744445926902048799378976178240385679958616924141761627,69726994941171829658655660310272035890561520486194916190706127263201905804474690763652374403206984796,4679299420635788317193889130607077008685350639454106902321634542273891410927664449547590261213677244370760797,74556815046993198241696194617489677568914133970460393115514345875939245432556397952662871801643052983572439872606,32890106919376285072526530358356170130009295073562457175888323600409274656223677063269127167489136560453992552644367221896287,571203542558079628563707169261748518015479975822908753434264594540150012350058591493851185698986633835616,38332820853848377894452339757811661697702395592222871618629595615010203544666274835298058905358039820073577854049,2572472061417274668739408423288775742485119166511887491364968007171842976562146061233014177639093999314648021988110611554,4679299420635788317193889130592243859582811961941268508133495558472919792868149142340304667100622155254183011,4679299420635788317201846909525539985797292339098988041737577865465621071302655812228560268526538722872767588,4679299420635788317201349586289130199376168087829601423880791887650857564919444883235869139725610210673407077,571203542558079628564678577822941892797521037487669426714585990758550299682828447007428062484373381952614,523346227616718025415975518860910457673593305383632267623241192631979859605675854839704894948312294410613747173405799,21073691127130765043259022921160274062116061202609192746788871421164530784560415750534476850130843149255015987176286822970472,8511596062154764362641530648129842479102552588418851452955732851241710350567109429574180611929206,54265407131827278685475753597351434924347352421918370796831626390082200655336594576115662462233785250070956979320,571203542558079628563707169261748518015479973211487305954074725094843638928949269466259621336016700421242,1113222863857309864476707469102827078262348373645959903171586208441423690186460814036066814605897152705659,69726994941177797659153945453806204583226534954364712237797503549844930263921924021618269500660102290,568904797281299145012709724421364653062658486456716636533705095900290897241701580078233652246012739846774202698937491,2572472061417274668743783258522990734814678410468031522890716628289435018215523620475140639239035674242418212447790937241,571203542558079628563707169261748518015479973211487305954074502022055445494202886287547821140547056284827,9119521700719082409793188011923294679682179649344502850688506736137882007370977237753591476430343273386718364,40323955981118827727593615576741023,38332820853848377894452339757811661697702395416973344852998390972226758227964223213723101561241144127431437825184,4679299420635788317193889130592243859582811940548504010375779782601489865023809435401138377538398216639329441,314022468434725911711353567295993132627578024691489764299813647278163587527130898931717128011965425677574737187943586,8511596062154764362628864783968754381172060606224965355310806550683826392147789399859907105240279,135891462873206770566004329724466196091757368380599295031011940813705388148638640581927469708919027048,9119521700719082409793187586890359425125157876909109646607222796056756540468118377583029811437623867760293267,8511596062154764362628864783968754381172060567311753421337522595638070855777652808562624881079700,4679299420635788317201846909525539985797292339098988041725603051710930989935940375504638439471297164887569813,612000741558605603643603293899092445949923324377497337366298457281794751541270046046211021278203603501458819412768188,1862167349166771109813520647898357708994000,9288796110331901653339421293642753894896596433960031668285807585128034769007751065610159232161171774547354238133519478748298124798712756487173309411140029704115532375799717557050706917267328745977343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 126025469923743206065417062301386684099215683948464582879592516471774075670640388161892009904297106643227322616577640709497713810307935140530884922519762823110450203282147553155952759469398889118000598096843811830433913081333214654990143347404670837875339217698814368035120644931581947557364986503323065198767181588475763294498344433348998303796380971292838878760614365784734988413058753307685327830623540212068372848940015547150200820118270617729463086521897560849624893650606624323637764690710786323453800236135556005194441607447597625812817593193945446905260198719089413301289798263511095983727310044975479555721419467929385908220978430350612796088360023786663194122834172710458891379817295650932209104405549085129050263819384523578092106676037468115244968387182344375488702513724782968522204713915747891717157509830169444694490101774663142770773653862742937294977295062857398966551321781095260992943655672778062187823206209778331871248739046631993915356849964845894912841777629372976283652459263578828118444809207672195258079706138905810231525979282926156913593363118617023976444812146787749222521995482332661969410312982923932714954894704858173132080674332569084689084128580217336268096693341619464112435643359086290176888049087763199784567054021711705266988449352528160974882488068898546608456092456017137384930286456717582406972630892774653939325551288138867813069798516632843090588544665350093607033244071476947410101677043199739256546723004194081692002819487151797723806906739500467631214097393401974829637921722299658630223868223717286427765933991370434232269720744206570678202758178129620563754084980421317181785285772673649672553682665895753839275250980237973287958645200454604292449736796801631040492101987081876472022910037820534581811801661942312558582049341872307928934274202033141552492334143373630386664741946280590961441380216180287262428327852258990144828952975535088176602090176377976063836820843260163820239121152695316409529452762309037376304996660497850801480771987240513209079360124760450971369207059276295228781277122487131550847298696779053924498195016057402353909523896834483022375882770466462045243719234666567118713511705387440845829411891691415221255648494924270337860667502398081719129433521412646892123478764804637200298624075057066493660067893812375206144048993232121747702232105415579934377537182457569621636589287359524189990130179631909896792803728257874052712299224545290801810451025492605879958781959169414655945542064989804464054525245627830268028621592832604511913529220806523487201220996362242528585840920854563706003667645032116842073738896128243716792974099049091455014674536862235749965449880450142060355019292019662970119330747582619974768230517752810707566266735881698255581510770634542484550006090374361126712387168986995440065826109142530331891432978407012671252529305682788075545336045680869342759485038362643644408999241351128848317833033791477654732853969639099764553190227267099529413265681233497586471515626544149603418141885972167971052105)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2024940593141418256849115039772781671240133389157178019976203686681597950251293565484638779091,571203542558079628563707169261748518015479973211487305954074725094842974314951346782521311891345729763030,10397712951781954973112995359402818712173626983854420113112,189813116576012425976774704077812200956478054408883909957688421299270369189828858296172167715459441113143468967934861334788269715548427892447,1131140821794732298161167007347374632514289712416719390873939223614574496944081804903939295164406803052258,571203542558136669054432302532132809609704652561850282637473350422412066261578479044844687942880598275812,69726994941178792305626778597580346621016112956906982900772498705660739222879468823477789390228535014,225986366514669102944205200688178575079,571203542558136669054432302532132809609707946182361855595709816851530858329445759015941687179867767027433,571203542558079628563707169261748518015479974416837964707648103440939828665412663060372283321710075295468,8141538270703694170221103742613520823367197334871193990893,341208008904064938890501906619264755696031231299432365691207465169843246942557671486677577887106076613922268260398122275040245721,335774044463569556820490829902948539362552169161638437032837464490991914851061109487798667607940603122450135164831425303956011007]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2662518842801925158560804044751140609077635163800782332087692825244231487824492576952894193269943746696505903132631550795655613214686151549535879980468715068074126096331251707314019943618916606978116984107627738955015999583803988705435961431019049228829300459342991296958993555070985019604707534169813011301460065263909930232856432574513633066254422462943425829003359417949073692935791825256048055110880079927341539610023488772555132702819404749050149433521826313947962690106223438465548851062446263278750445907528346057876000543020007993206214804545229625707759523697820411226992140109191020846224667923794667890287312804134480691498495972738132118068169210511418993300146679008853349572122111496784672428510723012982670135790918704713741934873503266429920225606368486290838541342353714805026028745301871803588304973976692969478099016519829136814431726232322129291411414259658834036029671684296650855361601590895324263160591981878375136580934560963877532207867449557003234528266324591986284421036788517647393874944929090381736879740497498053396685331945749212823915330305231499607669473881887285895462803921326980529257274534860300188781071638617436844395141151191523826164296735910306221243250318334609673739628094342741233890274647820568420647957614290794159429736378686426749802306440217585661590833699459967850705367591989006746638500541767617180300410389817215709884029844145058944368373898481194216930650133982204083593557216905371792510467688964157942969375057385777303853544374707345905561765376781251738607840580703523291246839625493858983992847862092427995090135384608428862835792591101491627150596434716255215484973128403601825865249069094285402417361745591197524344462957511148769998200545305332902468250520818457854224996878283851413508905256300917859481809924825949864496275052225015538509172520114608197619071929260725079528727593443408260169645323495072894341546960182365130274431986187429060591955915811176100290019106540048786345598744170190116937225486473553816748734551616629330601411861707564154373677637833487627680785637621623895661022855830025995681234035082333847536359545922078236814189768640337940888801627537896208439005742364368571198124381772809070692950113182289716502860134333005963875074151969055707192130023787281989980144893726424315661216905253901828908153531770121501121450011518628154342672296436605766807876387640568487853256954007035445840519650121591208368299381968351449022463059934776264377693908653992124216929470192696470919218260376187842665332442867511609299319592787225189204382976514821842665626374628098544015721617617574850797273162571085313454782937301344496142810369272661554393053233204237424826528329257074501013389086030429276044279171022224547058877489213576870715698374335614427017325954875814449129201184)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [993840120935509542262750361063309478922276371788773385,8511596062155614295120454715221006882469988185561559364558610167897916934190916038519170143467744,38332820853848377894452339757811661697702395416973344852998375999142483772869807256145459692740637146294194911457,5138008103360318265636802512645936495902321055710161204478153074728674844727758549453725103413801743867295973,15577653234929713199536579652270313,140913746226565104535237239343701997802,523346227616718025415975518860910457673591495690431805257743065157515019563761359841999322424666268159339096388516075,314022468434725911711353567295993132627578023255845641035762990498955996077461860217275878256183226953360229080873196,4697656369090224592450999868856516990135981777052076479267201582507520585300090527521713257037421793559820525,38483200975587119861350442781767249238848888934861912130581603659721089638568720326627312724667960250355951974638,4697656369090224592450004918826845334129596331461788875057621241018029853165240321314015479445530420164278511,4337688096481496281373580616649371866454040314608847480255657595581549916862455538458736203708571265084198692343678875888,4337688096481496281373580616649371866453981022726557143954960656942250032468869034117699316120449785631581130750756501745,4697656369090224592450005222383697415084689136525530853556287539302787997982903982091044217624325964024625394,4679299420636255617342817169034965817348457830629468840914657536643905484389912571393432968951216838965049587,571203542558136671043725248171279378231238584274202537203576575010104285441806649324445308809864617769204,69726994941178792609183630680191993360559649970928989579145242562490294481565415832957869445238339829,571203542558136666567694570271378199546330526028361928541963944360522635789485683967933157485312538163446,571203542558136671044028805023360333324035415270600568747359771940828961619227883675123855551570792003831,571203542558136669054432302533037435306874478959108503916090191131634530084646075922499949554929588353272,571203542558136671043725248157708888399960353672700689391319822281606760160264080278367910679348336769273,4697656369090224592449507595590436452113138120685543869760005443862910910468973429916735840843709799127431418,571203542558136671043725248172184003928403471546391864317914794321025399846501983495137937605063090485499,571203542558136669054432302518562319778431361085417328989495219092215890398408172705729922629214834637052,69726994941178792305626778597580346621015309487884853405634727724614568641578207721980897993810884861,4697656369090224592446523656171977732260205827196662944719402706958126824164330646055376883861634598874233086,4697656369090224592447518302644797305544516590047452029078397577104752337041861069026427337222079802276690175,571203542558079628563707169263559205040457978602499776748902518972198553714501180205792376613691719792897,656327998529549392757417214007774879102557109619107069407866760405440030014728378469095787863602798050884850978765061,43385631293045317995883124306025108755483148104145209150093019447240898632685668344345007942274894821195358194462720765573384,571203542558079628563707169261748518015479973211487305954075126508249901401591208579540010045305151142154,522114914923080697940591733666660876815389584699223060516000532897787118661070573272467469154911286549033289271851276,8807608129782867063635284602009954687274372417025579277167417245279704576569749683643339776039298153236773133,27601659169054296280911207893626713903570710192169208936589563240916102743537297233489573923292992563373379537294566447233294,38332820853848377894452339757811661697702395416973344852998375999142483772869807256145476617997385759272999172368,38841133767365602079784899190606305187972989571492235109305905583962017846772713701640470838377262156140191111220590574418200,4679299420635788317193889130592243859582811961941268508133495558472919792868149310700152076109842769938331933,8807608129782867063635284601995133299851995944011362191086305193074486018532547691446289205286285272642861342,4679299420635788317201349586289129294529439790318064596863766074977920734463628052646509978387557651604158751,28337477643101929257248,38332820853848377894452339757811661697702395592222871618629595615010203544666274835298061323504953064095865747747,308020270669879757537762702514692743536913932928683933828724729958718858778262918110761383898407812635244148160586561114704296263,2572472061417274668745150290225978624508455701348598845954187553388059080858382645888988336946961749812834647069924899186,38332820853848377894533826170643877208499746599349515785031294930118819381977884136468233930173991859116851706283,573235964937089641348279875753676773898200807900494120242514726887830330735002124602050912993143364634847174759845587123945807575940294387654176754832095661,2351396536292164458612805950253706168684585290700907895699244851382478027267693736705535715697266726993157954717320606246783670139311,69726994941171829658655660311045206729283525694117243957775141043870654342462089447170778016296057265,69726994941171829658655660311045206729283525694117243957775141043870654342462089447170778016296057267,244588093548419658467611187804770843083,38332820853848377894452339758236724283872876582641846074239115812044818299383915684881351285055615031225511688654,571203542558136671541048484567495530622742468487398128973327987446011980416226325687658359394248641591783,172635677713451532995078011320855162305856544045901057410518501108975433688688501587278376897610241591410810330833969395978582511,127620492168343216253545786357939878387,220051063652403107092478452,15578693233926778709720095972669944,4337686864567538997599388588453811741105682691011721012721520475290997208997654582913349290929872577884987437477764643327]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 138914181521388310600319370380500181083272723606704484737961593433115795257499444940091369712704290763238039404887565066901585829930182484205633548810135558266341892868240142886615851163064151648233018874858787154593965118325166983811465357576278838471255128837561777143508829239779632686467593322509259024384370994066852262161692023135249287250949504386600450889953018486708218068366723147343388349433827625385662824717697000683637905367579140310915687291480516018613331406106299422857569762916153741801787044960569951173903541792721707053950003664215469716889310776840122824000899021800908786782674872016680478797130629650222313317928120868400052252979276790934842037228203999797207946194009980582001201936952600688969298724697991971438254768208345315124811344546599714950231648107576700980628173700124097760876454146183962489392080921009132515889608243196755723166139259214520507511497118085474668353827457527168097337135208411401887027854899525804850478929917546965379352146397671654755587026817721986108799945435727261799662916846069082156046999135536728296807983663716682314683171407926500339965921313639644214076614619618235580151152732664775042036238416123035098137801090705620145961891540304890667166897573802706868516079890024087935688677550631127266800589515562040507703635986685547420531131468594393113317334041466367668688419501312128173152873382163201227749918183552241061285299202503677674587183290813376321962747871796850350354251654324321860048569672280267078488182001310283320171433641943950214706926650272398556542956140101088489095412001864738248841389510241859445183429850843333824367477511325493065136412153117649436951334374491418432494507327274019575660022950694793743177969575665840324719942863321149012894228513019702357257975202944724486713080295240597402593836923694806588484960095545462309275984140551075668389424709779976102603178865167701574488181124609949469570557679453133118449273592370020834824680047119858523778655740226892063700726829212637782500585406522339335415089142801961598999497399989558529789477604098852159087991154109848567969034168992859665248356541861954148281145305936375632715755484829686504516200368104830774961084736946738921670004659295911929894104580761081215999176510579109914196600593219402885290988295004736352828641765406654571138409830087597872381041990017195932438639407696726543560221015281037928157263190977225737770312387096016474081385363581278059113848296215017338564000070145846046816470053314612608426601716773820773011845261352455043671026878680466396734988900175100848212304120852427306184736019416136063486816609999365383365975813568428145096551051411635687161224761376486337146348658874940174502516781336312879224479659608039310185773990692097984443402425295317122598767212269049730162221611845248282560186128974470221981076091920509917053101248984293323550417414027373655549042500183951151128821196124528221945582886741633300957020535811384230785020659542950268939740968983069543892266891182114032717601678303415488730358430578200021684)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1023772406735364766994935842199919654836276911556737632,8511596062154764362628864784063135587070742882577921233623189423817823313831787743333236598749834,26936109645076196025618161952799371,571203542558079628563707169261748518015479973211487305954074591290365136666536755966829406788188970793613,11329200852627180750445670442053964461347466297735321664143,4679299420635788317193889130592243859582811940548504010375778320207822726178936040258224225657404778147330704,69726994941171829658655660310272035890561520486194916190706127263201905804450511656964256066770680473,27098388731363889594259614822677146,656327998529549392757417214007774879102557109619107069407866760405440030505377453902997233401814009434527571959200411,21073691127130314086349072453820340099601845538554113683259705013542579561318750566949459875639892579602112603631174929201824,25152634298078463539227203325344417,1408605182621595375806372610688027395117039615309206246557059925346444449154923157869006522726588940692012102747708929156017852468776476394764991,21073691127130765043259022921160274062116061202611002771246200133254907466281789180403289451527545989334896557864669331700416,8511596062154764362656909284981673536307245609865317815717495271080115737978599889950231574461129,571203542558079628565224953448880047639644608739519261816767001312472890251661629017796455188123906849482,763342680589802393109670327047021828078689175720049356,2572472061417274668739408423288775742485119166511887491364968610264068009867648789022683789155739721831796274216709503695,571203542558136666567694459101925280697414433098719559820179514168605429141046283282529992969582725413621,571203542558136666567694459101925280697414433098719559820179514168605429141046268774387067868310856121329,38944752128075679929761939426163698,4808639809138657407779594696372178102746636513570561472318538308271348606989899743786693689525752250770159346688252827278982517916344948228641719579865598877823485739570878028821411935230725704005222388239285247]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3000864506439501194799659102084408718353356952749804810498412400530870900670836397477732336611665120829394333111235153951162537385172135816270391610077003891890621037270621985660744769402587675788836802549802983791796914357703278095337516133869934968217522641621503784767717913474782162225128863870454907928490662243226889225114071684863584521660903456514452100639766707296810581398710298529572865285683891202107218162182116013713093141025011602995939801964250613532689572189195822402397935419859200089114324454728442847924569251456398737368961203530070457025887045976150674097490248313267761440095547294308727698180322297217196810141118273874099488324192685078624682740011664117948422538662088106786859080508549888831550803162540265408765063993561471557203090672749238707682110765906167140682671435873228747157072727602955036479223058768711188682091093135665534886430605537117836837978805238011245707225707605086892412563000589566467457607337339456215547232518123363764708675016712842379143245010406410934855597032926190800443008633949291190827677983781908810222461083923664304874920062236308230753638142712811531527076668677869529214176672969513330381894309589173901495069577559745875768903627664336602902616122739097303233580380000990102479730725124990680543751188796783192729346407754616946805232738776181769050004081506726580019635467774173205541822470295190371481900378253480079130803460267023185272829580219874923595574594141140181875779450999070708166447394707378602492483339285095209594634476844854968756588240026877469777326710042711007851819363516799519295795263260295011023902318123418087219381623805260773746047808237173318578070151502135399236549690738530759115534545369587918847944635923262203222866783783612745778402728208074519865318263598077679889800584279733907151558094937607558104505720057025670762489496031175728370429249396678436009076436289449246305873108365677579183975019711838455195549704257888605275679998977236567257100329174767275262807298607438962141710352163775130300723097360806075567199378337276227366335241732970502737949628627904547549714964991808098715515109176852044999428738582481479112945220667502749201292804877439647270710932284102785544146302501588510800027619406226355868378459139229197640813305072776135822471946575540196518737945107685548095118938048850368953186468450637033308063329756670309674702606836585513747074019701203349188582557352866939071433400282961472380757831425402571500554983010975699301451823796682184651099715644656179868260354604539890572820908462490553081899374823948046220853155942043903940177990124670922907953406600676447485117470878816863064881180907254721465821669474508380062447064404492555728656275919376254878935685089876407304915015617020639284287128775558765556153807057307617476567535683433623037586401170421168648584122597208531554705158455234700900726039104330176088698066765739159648414076045)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596062155614295120454715221006880662060277139786822488345962833046328412431323832913993252009,314022468434725911711353567295993132627578023255845641035763039541807555755987071863454309314660022266148193831074991,4679299420635788317193889130592243859582811961941268508133495558472919792868149310703779443936559008252542130,309419317254341560961867767201929898315530229445857983916731436948001554283724,6794666874427430964332454675952382970671750390178758981183616835140909,7002868007952571996905817136288595159260985054211567067807679614805432332423182592406318715356721659616945508331184261207223281519944722862166976311511555882379,8511596062154764362628864783968754381172060567311753421337531237404935126605870711648797369417134,29858014607940891508623277511065008,69726994941171829658655660310272143738576314673286151421728423360164400289180373690953791390982716870,4199373111202884625542819265992,571203542558079628564617869420059728336113255654060604765281032127179387029631922755229336146473335766474,7798466497908801219105355722604918540269780739670362127043091055378881297478334087671933678477546658927328715,379282642461150710796080213303640519590753908957380982371823528381124313165054780788694324363724883698050394820296140,379282642461150710796080213303640519590753908957380982371823528381124313165054780788694314460204569415008195627302349,46299150691058436376474635413042055614105701777024045699685489304336419407915704109209014280436763136897671347662,379282642461150710796080213303640519590753908957380982371823528381118100801841552326738211940537903400029228703530447,72302214167530317875666972539383176746314816904377921357278149306191139341506531667260086089382039550809203654096,314022468434725911711887604800169767433432423152835871030794303918475034934026977003198831397463955485902083146759633,408842113438283780263771515674403035283316400632856033225663229558353699084991407523914673363381223999481625924713938,5296097569951821044419326697512830658628313977556788226329714287993273756680420584638568308957662296874686565621719743955,1382959088455466400200887505133540583606527389888593364,901787925682692542945914087221927716024000228185092523421674094037,3359256246698671289800074964024338782788065191351894283633503491778713243061591043527405103446152698187066048279031692758,4679299420635788317203836202471176417053191723553407688602452993774718393484207237488998844114484532141473239,172635677713451532995078011318940884028932884169239612041313014593451557586190725803659596312090022762899946008214580989498867162,122050195353906290821442426508243037270736147627485,3288119871729151351594240884191,314022468434725911711353567295993132627578023255845641035762696178987454502365612002389031743596094446864107355356641,1708137167256135405033298215443460416479151094975548911359711842171860172509315611323208254718691380436993665053805981895321328926191,69726994941171829658655660310272035890561520167417884027596985103467076371312043356783102239698959856,38332820853852205650104761709880362685919556970285800805300376634993880534118127395459976786285791697341981507059,21073691127132418417237291324850683702887815983636223538360804967197391629631675760160934504263768318400757779507536910728702,571203542558079628563707169261748518015479973211487305954074725094842974477250271545571376058121893035519]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 41462510558213028167780711437840995345835181501701930135358614236094389263415929142621599804187269581864274144945260161937283092857147641171671147421861818113454805359292872039050433602392699279034235676888093327916882011467023598224026793065839646579231563816703616495583478361202600812121927155116312292433089811673914718383210194124379190907630098458968583596033028114742637023044401529699842380482019239679422885798404797916742707595194182062748893051087073906235380035296815314972271111007414520770943477498610942099900477463540795961061664328960104714854932618687472914177426515974058022309025084462855411750105543497789257447900508859003797752907505179868169619487921616458980551251438370841934073423454380943725837040424706609754677257838515535400788766090823339409511264389159843368268292433476282002059490220756511017366836438576770054175843939390223212934230972134384815225002166555945000662691635155619290611466386349363669452511282810293312019411946475432000209665003100772824193864120034479347974643345381688267139927954313410557654187408372027347863172991842370247563192309394434857651488872008525707302706596738482887043840721925475093151925222504553935875589862052832937768350052337524221723060737537704619557686923176435494659970603849054300952825049856038849781785543658222693731534847753600476353688677475719226978707736812252739027487272622359623716511320628455719544544438977088236080398613970483538948134034562692338504454608490011936998603497514530724948959503756139379370823414125953016921663678891778860532143516777701918283305152471741703502437503346388163662147856891364363852219233223464238940784618906549200780268867757615043790745514933719307158261590792224268143638069508919294325495305341545465501417456503340936717667556717155519431740749361236839454336815261392993152121149181640737901578246985122771255363699580193439389759368859972790327245160909315436762110805377198340821835946984659392199883802425041838916423399024366894207732401246484039125097083263722198075632599218384433853599896744067998774134360950931806725223675820987641102010609165964763916080771131047014447849363420579377590378768373350802847046073794871550112357849795956356835676454418935226486153763227339747373518618948497968758143059386676243679450175691067132203116898320988582184146624246208215319691121800094920393392060340290531903728688807953299413390169588476392810002593685818720221514272387189696565110051923805558080547552005261857989374379456787194914203776495391286821318614419328525448874140083594425385593885100447127370765392478875821767234257609945535947792646007408896441531165857244960510235578015286729846241287432727449533675193262019518095827640543716922242420828126782791286007753745043907180126275923095117336350789277043128387125168121060509436231718288697765382650996731728124284079052774403825567243313095508063299824276353787556651355282410853414797)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [571203542558079628563707169263559205040457978602377141185576667143935107468879510313986128102170258685458,4679299420635788317193889130592243859582811961941268508133495558472919792868149142340304667100641946463485704,8511596062154764362628864783968767546212929037266375905972707930762471576349170992186596436066060,2099701067581046917718372106000,8511596062155614295120454715221006880662060277139786822488345963887949510088034744269453209485073,172635677713451532995078011318940884028932884169239612041312812374100878684061580829442831437737679745348802909877337726979784471,101248867491562453458353804344990464157038286200878296024891214,571203542558079628563707169261748518015479973211560871727443834190053765952969763855421350041188833542022,172635677713467541112884649591237081200243220366702236423602646172807598213106991469580400204611600781889329958845780360526151602,11585384217220097814560963373518766744870172943024337634359148601742100732575498993551578033466083863926722900682350735648260210739494875,4679299420635788317193889130592243859582811940548504010375783070980184751250951960088756707630212055920918524,20964040000863429019155153298623397788430057471]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 504158148217281316417050691280503290025538457336522330840203409671741087565982693270040684047109297490261211674166230469549732196012896773340219928755116877917569508802186458051719112143859642831266947778238092278571397713050343299496835165031264493695889452981413297723212678105125925992475951417581680944459743729568439444136957570635370378571575002862444466713819714377349817543736927336598256511159737294646232080519845974566082147121343199982357395854391277287212310620756588708928127190645944359132999548073565477166545460505939416190284664455551799143203785888019054577807369629509617131964179349925363222472492517826437675491397797569885324523530817794247754407133277918441011714821842423295036711070967338767804129482306409031411907838473729144316250062545586411912806231176011568744135520279457437748553514997258127435137399135502294933903376289259511313440460873719160458794364870453432972930257899045886973759853054256484473618603117599474696573001000143182285171169958815841700952203686537172914465623182932275657197123539917426261402999971440656924701748757260365025874710562459895685454487190766039082151858473422206164688040535646428517871565786593360234598961327138779988161447190903599092276847964700767393271915135359719434143703776073173923705376388918973909738268777182193437913953658262467000314218326501855407830468771874895227763175999828299549298763239316254604256450715727650274261014641192855641798916553794181696407779981885084818609639464660064052378438707303796932714310843441661252152359640546504708810745550463226626670579995317919206687589511603676363913508308503992821732173159344867239578440466430084145488363598021076973689792243945420536423779818228822280107919037593198383207641507143110071360079773299966242760884995552864565321686843794800811977393517144628147502950171572407736836250876285153675459120569448988168339189121320975461702989120584024006052562914194324862803087269978501415887753018367486581991465850394852339509767337987646422958682574357366562591104446709047177133286690842289871290962142502207750532115918775350077185024535891703231963143270155482317866800679857529957224051620189374112668707833518999005605897584533277065216349801303884385620019710326366367312345274477179886042800017055336084963283135899421090827522991747244061446505084267518406428422969810272649042484419453105536603325377758657779604761007105126516888905660637777193366742815945379979869118686271570139416787862278480520795394879890958330412230594212519389089173374021737634786624204793431763759070678057134837582787625401365837288905515512880669113113818142731549857852366347257220058180383856588480196039113927254955403151106413484952213468596992799672879237417373622539875780138621070806542864066804603168111167383542860104952524500825016205)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1039013191181001509109968845699310837545417549720673025065616606128532119946879561731164717223,1154365404625772336570694114383692083019945,69726994941171829658781651150613234298329436433490805548208418327559339922861299315199099343663644844,36835133924359249272897684514324654,1142339545505621321203368825757068134321456647477250937637667956880128580808112632211364228224716567068847,4679299420635788317201846909525537271478489073306061596785174266131252381296122797596627778910995456156876977,8807608129782867063635284602047008155830313599561121992370197375792750971662754664135966202921830354721554610,72302214167530317875666972538472476590718808999260806015755461717879180286659754386172199843001112050391272505523,7002868007952571996905817136288595159260985054211566829279341875036132545519054324995285673688286057601122454153653198035276130316449862393929332364059464548533,341206521830742568419463845003242316150333046573470740511837569825173502296583393322629455467649112418669452991789247281343086775,529502791084904662792894053689416754545537620279960308408094006669667835459213054977111053799834121234953086395596984,568904797281299142005173216020671980969206272674769560100687765353311152914983847028491678037628455120254501688295610,58464347726363382975652953351218050087389963305147,9266305612142447006907636537458783614150396374385347190286855779890690543060748271223483694543031692412698820,38332820853849744993039373361009806032789478767639214754572195148418188929673639067479714181081415958120271823121,2572472061417274668739408423288775742485119166512218802154501354077841919986035989723673589385243415722423420240598778185,571203542558079628563707169261749401506417169803560152446799244242704639191817171015056422571205493637485,4679299420635788317193889130651541169958561179754329135113242082780985801468994149614452301792568253312254382,69726994941171829658655660310493067021540280591083550276859005723719601038414257574998644080062349744,314022468434725911711353599893045452412627207934469156356052806877143679796928432159598331778707299801542206725145010,4679299420635788317193889130651541169958561179754329135122222279725484353808645823091174235348901976780947960,1674865130926685626718357538823964253001526574114669330811175663066027349400043647705421153076584375220504856779943701692028656140799]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 23500605848523300159944087643712277733146429106207327367061712126926094611488547093989948587593958810558894873293165663545538637416969822203480050874668097722573906060764705280908274703851954791463393711004862169161875819494318480653234458977912167019724688537498857421154991013072088952746529762288086242943530262467639837728515191267739341432049422573134993867374305443549885853628720108598758241866462958229392187819503308464398382569609707691722207190155013368171538929797810421985908713432078667875997900915975034785487185975973816324392606630363842205531929199163756675630214330406528472782910859023627673617346167534368184706184846782717102793557547539001146564248581317552975819887111027530871471804194041457205417688337011150762602065233169992708855750670373817118570044329199807663762866375956109306875263519343330305136157967995578817930902015566163760195682206237459332064156514346910164619419970280534080502901258976936588439607885674434972542205435654238959356745082699495115353178840194816636817531536670532275643355286707313038375588753122394977264881689471669020861461353758173628525181578677570606629045101227142929584341584593397309696566292344502725898177303914954120358974770631483949393057288228706190908596225436003203224683413071619214160579220803379616700033451092871586388082525008665311181758983026456683996050227095758462797715019910094663803615062064273555773071749933368281767474942954332789452961511543407203494035309688713976565198191420375179659287648520925202327695652117935110007711015661247922866667892315984155258549523960884805524817903885393274782200611134425885946005324504818859230843962486172671909072332515619961383118218329308870257962525688929680769718013893860436558994469387304064593906153129374697578324074863997919040622548238908514302582298067519200096518894784381315833473203222424755155911922877496832760096074465186703366626779082675818892569378339773598287213811543318330816702073269023747385561850802758660287474747450488266959036627953184902806726192530029368733560373419941105308619043334740931691275951552793015702020498087580805803009614841575965226468066506123591773451119048136575551464718114242459042577998152244728396234492929854557280462114194741427129237761622512649386186472782225181430584856013165482032153419673256467254803599379555582075031583771754801540451411192251082349393371714524193989194172215776440313063194859043151920409924363264652362111071524447952967337685533413798265143344598499124172085151689174416356655373017064914883749832851418200978690609636139909473094784584600851285973916510702072069404240376720594370057720169824556317115153578236863174667006978774217502615629583988991951807187200028578455319573981039007409571331376670318182698331054345598495326329079876679011453083897968967695951116788385522306968451577141)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [30411147036412852826456843577930785132818274855921371286852411774299595623889268774317126696880261666364717620353683287032521,1045430516693890554004622632124382732272402,1414231471828594958295679068724763721965018187114410901842436105148576848974358019033695401222039731979022182973895527101330771526424,38332820853848377894541984261621094085402290761886158201353727473250366842828435279411842551870984920722252612434,766329989802707747951901604430285489774421147241562981,4679299420635788317193889130644130476247372943247220592072686056678376521785779155634349412232583762644419461,2040909653822208547015715410585984694415736952997955212148413064075834089173411864713902614276657127605363854038351916470001188586385,69726994941171829658655660310272035890561520510714844844560348996935458238867548443464144855500964758,4679299420635788317193889130592243859582811963586773065454701600895606808165281894655631214174568737826522066,4679299420635788317193889130592251097140569455030764768844179408836269085988423236379342469535082956055495636,314022468434737110982978546573392331020619552247955105249036161396652555546988631113073390254013534328061285340660714,21073691127130314086313233803581650882438096212065382329261840955632140621627834443715874993967241688171277997444752904143852,2207809761572493158313473613939539560960333713902917204275711350687302837914801971546190600531492688405553492095289952639956697189624984654453033142787504439998022910820791214294549503]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 41865563591275742809116805902876077519632549963757185296735389098229804453983691676669363508122897809810886814319274114140527496616168147859723671882028084386846700391704055579224455824469188826607242077585757602423351370629527616498236271256120761575300961212231628712638719402314398367717929606352074772525094830396302456081695868168207113194068122892770313494004892224719047151942302928389871806464562352049368344951292100621864120549324340258351189398226072877631356218815004408008087460014401428688582029061080864776343945996742725466533663254527314735113154510702528324139217834824743126921127610065320056451323833755032476195472129644214592787685857023557574665365668481510097942745033762330637249984588275425486678167562458544846791934253660187158772134410381767327633663124051616077948833510571346190599900676773510716370734603536841506607603465945797875587809804367151878172943918886813748435387137452812995210061979681840911802290155648626339324964698893619056081919803141821718507699031016112987867077678949093041125997688993729009802692411247118460465656734441255959184893145114265782218544635567783709967791150460739539278261345488803346125905839245194240310601727526031417374317524396929026471710197829035335270657117347125350445731381996114317249497224421323469831933027603016443963213120597162910008818942722219133808902846585671966970781662725035914450048602167332233762325303827949723943769729144866989647423973515257280147398242527952527837157606411683819347956990478192594832559994033050470652080279585006782989275271720452168658715299759732920771686375808402356173221474903369456296576167764114620046548571031590182092496955342163499522794138919635103635539274829281414045706842198030222170721764830481819226463494699553928929232577621416498452689995205405035783766156772535134442603653076980801993803807563758136376238822231269499845694142274612214592899656303720011525628982974680331436133950657284555176497180719678284610398934016220163680632952744430648583095153256123020362698357369100540222874653966431705633919012274410248911604679989573696305606873472171299288688601976051774554985700155923049792148003487996065120230246178769855883551731203539725256250918720573050674861600845261416525171703433179934989838058480747880665635475855408322452434499467784811434482906547837176745240325424888943961254873182481796974368511806379371613313012833969788360463259756247687539838832530265115172735139986946662926297563397379659286109192984569226755198502174314973764001595686614659810334283829637881790903446814020386958507321963422138980738084612873815401884962856875213363953546531495454284349404243617122054738780362309799090924978137057790236185252541315348661717180814782472555756408441558403696432301442949641782771740201168670948120368592980517931740832214130936090219895733860849688105524943911699049455602325274001021)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [126832664939087098280025493859779154973805853237386843880080023342938286536879538341791068]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 349 s26 17408 (Replay.Compact.unpack 349 17408 396842636201296163906260728567234553650032403392884750814415109606891024459597472659672900055730914917572886209097866959117267575383292732148758427910840516171068658752792236979704632099821850312380239472499741963261458629216728698715005912228575246362185943355425165911880325970898508245806304426935774842220401908454476387844487673212273659296494282838259146639705396610619805555922424485036558229980740771651235629810917912231488636914910186114900293804654228046086394038224836498854049401937733185188658818335756859238190053918261858120893840274871179429349415444166522197507952910742971265163576827506212355985129409999059513832447640807021324581992446917032375879305161059000557234952040065023986324497892473436180157414049649490784471672651962763853981039511120222027535461929854043786849516407957608235677317365861749838857274704802728089832494518181085919040889054210702442672888203030172814261244332463675666962072739339632803835890599542477785968338698473406413202673136115735123602099068129141751936215870188840266332424763935382659249209058138804771901876896356744483348840892710866678570891058501710590826690376698113270017332339682849313990888875530599695731116124515151260920852911593657693585632887491763428742602089423006816649963273587451180536574539907838922550352114166742249148267081836849699091661408823318302084340500393782884063261607852554839994318874558839456916536374594854631997086524873328483445179068229284854148011278600890087199240270748285886686900046110432378745930463000674986536211641497007528223892119143011884691089597711877840586169881186945253747004857081054938599104244144275434840345216782619728012451921727610124355384944310194933182221369929141355317713463111279257700158403845014957159517479398815923121461782230546946898516256000930354601231787161767581356310840166527148485258560808842641972547298750103303771407710572027260035436796039444476)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273308375744600416088420661338846025889340249059646081597448 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17756
  rw [show get s27 17756 = 62419173374090228273308375744600416088420661338846025889340249059646081597448 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273308375744600416088420661338846025889340249059646081597448)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273308375744600416088420661338846025889340249059646081597448 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273308375744600416088420661338846025889340249059646081597448 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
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
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
