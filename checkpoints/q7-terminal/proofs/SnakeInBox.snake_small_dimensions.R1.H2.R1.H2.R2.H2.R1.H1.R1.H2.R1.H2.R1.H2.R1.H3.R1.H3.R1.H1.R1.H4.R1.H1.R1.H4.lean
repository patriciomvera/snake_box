import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 4374791)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958600925356526526474) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 79716807745551)))) (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 4374805))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 65426780774423) (.fork (leaf 4260119) (leaf 4325655)))) (.fork (.fork (leaf 18143619768341) (leaf 31337759301653)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 693292364427837485998026162184)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110813211) (leaf 85216110829595)))) (.fork (.fork (leaf 85216110796811) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 18144022454287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 727958917284696619459446849542)) (.fork (leaf 34638307647527) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 57727649128487)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 95111044505643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 25841409253391)) (.fork (leaf 96211495673871) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 4260151)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558553)))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 772530199529286403885239795752) (leaf 4276537)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610801321311109234718) (leaf 4211007))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 46734412128261) (.fork (leaf 44535388905541) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 52232641437767) (leaf 4211015))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57730333745221) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4391243))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 4211023) (leaf 4391247))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 52232641470487) (.fork (leaf 52232641372183) (leaf 118203876040727)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 4325719) (leaf 48934106603593))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (.fork (leaf 52232909905947) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 68725987057755)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 70926889394269))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 52232909938767) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (.fork (leaf 4260191) (leaf 53332690051105)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010329633) (leaf 53332555800609)) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124802288099427) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 56631493189671)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 891386950410734484999266664488)))) (.fork (.fork (leaf 4227433) (leaf 4391273)) (.fork (leaf 59930565173323) (.fork (leaf 67627146567755) (leaf 59930564993069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 906244044492249402425136169006) (leaf 4358511))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 64329148555315))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 65428660084791)) (.fork (leaf 65427854778423) (leaf 926053502972490749277473914934))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4301323) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70927023841403)) (.fork (leaf 70926889607285) (leaf 70926889607261))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70927023841377) (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)))) (.fork (.fork (leaf 4292993) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 4596271) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 970605442699177659059233914888)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 114908697059465) (leaf 114908697059345)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4407703) (leaf 4522391)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4506023)) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 133602945179827) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 101717107728439) (leaf 135801968418983))) (.fork (.fork (leaf 135802505322663) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1124119076506712518494186946630) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4538823) (leaf 4587975)) (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 119311039013001)))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 4587979) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 132505178595529)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)) (.fork (leaf 120410953392339) (.fork (leaf 119311441764563) (leaf 134704470319301)))) (.fork (.fork (leaf 134704470319253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) (.fork (.fork (.fork (leaf 140204310257879) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4522455) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 1168683104938148213610415063128) (.fork (leaf 4473305) (leaf 4587993)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733439131) (leaf 138003676356763)) (.fork (leaf 122610245099727) (.fork (leaf 140202699612375) (leaf 140202699579599)))) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 4522463)) (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136905372803303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (.fork (leaf 132507057873069) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1228113899115946189564484649072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 134706483716275)))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310192311) (leaf 141304358969591)) (.fork (leaf 136905775456441) (.fork (leaf 141303956283609) (leaf 136905641238713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 140204310388927) (leaf 140203773386943))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358969585) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956250817)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 117110135758901)))) (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 11274616843) (leaf 11275427880)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16643981323) (.fork (leaf 9866182672) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 13087408144) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 136349106503696)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12885426211)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 13825064995)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 16643981347) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 113261375242286)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 113261777895476)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 136351656640566)))) (.fork (.fork (leaf 13087801408) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 13826023502)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 116562057658446)))) (.fork (.fork (leaf 123159127523406) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 2236427)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2891787))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 23690608656) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2728083))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 2891939)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 17651007528) (leaf 18858967080)))) (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 20738015272) (.fork (leaf 21543321640) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23690805288) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (leaf 28925296680) (leaf 30133256232)) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 33354481704)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 2 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 23690854446))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 25569951796)) (.fork (leaf 26912129076) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 18859081782))))) (.fork (.fork (.fork (leaf 19932823606) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 22348742710)))) (.fork (.fork (leaf 23690919990) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 29328064566) (leaf 30133370934)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 17516986432) (leaf 17651204160))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20201340992) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (.fork (leaf 23691001920) (leaf 26106921024)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 2 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2891843)) (.fork (leaf 2891971) (leaf 3285187))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22885810254) (leaf 23691116622)))) (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 41 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 23691165780) (leaf 25570213972)))) (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 33354842196) (.fork (leaf 19933085782) (leaf 20335738966))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 23691182166) (.fork (leaf 26912407638) (leaf 30133633110)))) (.fork (.fork (leaf 33354858582) (leaf 17517248608)) (.fork (leaf 17651466336) (.fork (leaf 18322554976) (leaf 18859425888)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩,⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 47 0 1 0 (by decide))⟩,⟨(endpointC h 47 0 2 0 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933167712) (leaf 20201603168)) (.fork (leaf 20335820896) (leaf 20738474080))) (.fork (.fork (leaf 20872691808) (leaf 21543780448)) (.fork (leaf 22080651360) (.fork (leaf 22349086816) (leaf 22483304544))))) (.fork (.fork (.fork (leaf 22885957728) (leaf 23020175456)) (.fork (leaf 23959699552) (.fork (leaf 26107183200) (leaf 26912489568)))) (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (.fork (leaf 30133715040) (leaf 31610110048)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 21 0 (by decide))⟩,⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 26 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩,⟨(endpointC h 47 0 35 0 (by decide)),⟨(endpointC h 47 0 37 0 (by decide)),(endpointC h 47 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 41 0 (by decide)),(endpointC h 47 0 42 0 (by decide))⟩,⟨(endpointC h 47 0 49 0 (by decide)),⟨(endpointC h 47 0 1 1 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34294464608) (.fork (leaf 17651662968) (leaf 18322751608)))) (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 23691460728) (leaf 25570508920)))) (.fork (.fork (leaf 26912686200) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 31073435768) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 47 0 62 1 (by decide)),⟨(endpointC h 59 0 2 0 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 4374791)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958600925356526526474) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 79716807745551)))) (.fork (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))))) (.fork (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 4374805))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 65426780774423) (.fork (leaf 4260119) (leaf 4325655)))) (.fork (.fork (leaf 18143619768341) (leaf 31337759301653)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 693292364427837485998026162184))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110813211) (leaf 85216110829595)))) (.fork (.fork (leaf 85216110796811) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 18144022454287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 727958917284696619459446849542)) (.fork (leaf 34638307647527) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 57727649128487)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 95111044505643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 25841409253391)) (.fork (leaf 96211495673871) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558553)))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 772530199529286403885239795752) (leaf 4276537)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 33538661785629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610801321311109234718) (leaf 4211007))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 46734412128261) (.fork (leaf 44535388905541) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 52232641437767) (leaf 4211015))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57730333745221) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))))) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4391243))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 4211023) (leaf 4391247))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 52232641470487) (.fork (leaf 52232641372183) (leaf 118203876040727)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 4325719) (leaf 48934106603593))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (.fork (leaf 52232909905947) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 68725987057755)))))) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 70926889394269))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 52232909938767) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (.fork (leaf 4260191) (leaf 53332690051105))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70925010329633) (leaf 53332555800609)) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124802288099427) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 56631493189671)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 891386950410734484999266664488)))) (.fork (.fork (leaf 4227433) (leaf 4391273)) (.fork (leaf 59930565173323) (.fork (leaf 67627146567755) (leaf 59930564993069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 906244044492249402425136169006) (leaf 4358511))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 64329148555315))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 65428660084791)) (.fork (leaf 65427854778423) (leaf 926053502972490749277473914934))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4301323) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70927023841403)) (.fork (leaf 70926889607285) (leaf 70926889607261))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70927023841377) (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)))) (.fork (.fork (leaf 4292993) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 4596271) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 970605442699177659059233914888)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 114908697059465) (leaf 114908697059345)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4407703) (leaf 4522391)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4506023)) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 133602945179827) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 101717107728439) (leaf 135801968418983))) (.fork (.fork (leaf 135802505322663) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1124119076506712518494186946630) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4538823) (leaf 4587975)) (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 119311039013001)))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 4587979) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 132505178595529)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)) (.fork (leaf 120410953392339) (.fork (leaf 119311441764563) (leaf 134704470319301)))) (.fork (.fork (leaf 134704470319253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) (.fork (.fork (.fork (leaf 140204310257879) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4522455) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 1168683104938148213610415063128) (.fork (leaf 4473305) (leaf 4587993)))))) (.fork (.fork (.fork (.fork (leaf 121510733439131) (leaf 138003676356763)) (.fork (leaf 122610245099727) (.fork (leaf 140202699612375) (leaf 140202699579599)))) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 4522463)) (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136905372803303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (.fork (leaf 132507057873069) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1228113899115946189564484649072)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 134706483716275)))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310192311) (leaf 141304358969591)) (.fork (leaf 136905775456441) (.fork (leaf 141303956283609) (leaf 136905641238713)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 140204310388927) (leaf 140203773386943))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358969585) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956250817)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 117110135758901)))) (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16643981323) (.fork (leaf 9866182672) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 13087408144) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 136349106503696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12885426211)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 13825064995)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 16643981347) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 113261375242286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 113261777895476)) (.fork (leaf 123157382692916) (.fork (leaf 136351522422836) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 136351656640566)))) (.fork (.fork (leaf 13087801408) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))))) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 13826023502)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 116562057658446)))) (.fork (.fork (leaf 123159127523406) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 2236427)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2891787))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 23690608656) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232)))))) (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2728083))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 2891939)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (.fork (leaf 3678243) (leaf 3678371)))))) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 17651007528) (leaf 18858967080)))) (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 20738015272) (.fork (leaf 21543321640) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23690805288) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (leaf 28925296680) (leaf 30133256232)) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 33354481704))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 23690854446))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))))) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 25569951796)) (.fork (leaf 26912129076) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 18859081782))))) (.fork (.fork (.fork (leaf 19932823606) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 22348742710)))) (.fork (.fork (leaf 23690919990) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 29328064566) (leaf 30133370934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 17516986432) (leaf 17651204160))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20201340992) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (.fork (leaf 23691001920) (leaf 26106921024)))))) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2891843)) (.fork (leaf 2891971) (leaf 3285187))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22885810254) (leaf 23691116622)))) (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 23691165780) (leaf 25570213972)))) (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 33354842196) (.fork (leaf 19933085782) (leaf 20335738966))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 23691182166) (.fork (leaf 26912407638) (leaf 30133633110)))) (.fork (.fork (leaf 33354858582) (leaf 17517248608)) (.fork (leaf 17651466336) (.fork (leaf 18322554976) (leaf 18859425888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933167712) (leaf 20201603168)) (.fork (leaf 20335820896) (leaf 20738474080))) (.fork (.fork (leaf 20872691808) (leaf 21543780448)) (.fork (leaf 22080651360) (.fork (leaf 22349086816) (leaf 22483304544))))) (.fork (.fork (.fork (leaf 22885957728) (leaf 23020175456)) (.fork (leaf 23959699552) (.fork (leaf 26107183200) (leaf 26912489568)))) (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (.fork (leaf 30133715040) (leaf 31610110048)))))) (.fork (.fork (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34294464608) (.fork (leaf 17651662968) (leaf 18322751608)))) (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 23691460728) (leaf 25570508920)))) (.fork (.fork (leaf 26912686200) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 31073435768) (leaf 33355137144))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,1862084285640941804983915515911,2416720113589386319141960028170,26611551472501694385986224773140500,297767842154857184562459473043582357526,186104251986542214890497141950568992799,186104251986539797038821883895200616480,43974660955555465882030788471492641,204715715923834479875035254791665913893,26611551468874179003327384360587302,180786690887054981592196098807461842986,22717804197570936019325552790081580,2795589178279578608743152335584827031729545696354209435696,43567507215594198805125342282715186,42512821916204311943080085215842355,180786690887057399296261342489443831865,225985959915699185630443369616426799162,16227383606804815303860664960028740,17525962981982469060043605337935958,17525943174941840493959206415011939,32886730854116157514563312765433374896712696565890,4496476306026850073976747790562,25151990491887668129870123727786247,329669314529127012267222960764056244488,252573765135816229811517976824885186839,24502874215652748996693369538679074,22068687851214777970012097658523942,334986226591506927531424742891830645031,15482428917482946616517072549919171560194565614638192048842522114434290823200046682420,204715716399240931661029344854877540662,180781498580256658232740009300354928952,43567269502090665129625028923593018,1039008216613030286808871276415330613856627804206603931972060241944751049571064948813685952832,1355845137446244637285237627743401414136139,252573765581478272060221599536183152973,186104251986542214742670987781759832399,196739373710084838569004015051107209552,180786691055414826934773596026428461393,180786691055414826935007800800579948883,180786691055417244786286724495748370773,3169205089899514502266808701270,285804709201814690946484862031746240857,145237709146,281815159004971260743622292214492959068,24989711405599679413259709092335966,147387617631,42269670743487100654289191162679650,2308629782568823610469485178274284269998435,149531234660,129667010917,139865002342,18174821778778030903185250628276584,3347527697054309484932488565097,146311647594,146312696171,148882298479669848091558929442999243118,3288099321908733349556975440239,1484759985806680735895459857299617038740705919328588145,3268289863133344097525284802930,28337441763843861025140,291116590919579592779886721049558716789,2341300881777161219535163002824500014649728,69726661103566390145330125788751641443833842268079055147323061615003199771727812441784400933894066561,212692057929625910616795628322530791815,233962301564951795799709967101868380553,2206991148294064896001969964121238533673771585601999573388,162180745131974368052331511499049046417,3169281252668872079474821173650,220668398984603230484223859161219600788,15482428917482946346896211506707189565476085283034558820159636716130866146239278322072,289791906223162394432705172794662064537,25962752094399687139706233443357085,2525698731155825208326818042275,36348613611995264012430942070116774,212692056859963508390201584337504178618,1039012196048861465578387147235979950010628500008073921287371880551832969185633902164160123328,291377246233548209099411908,69726928158984381448340667118520197852743884722555600079521306937182634663976704018433796618844213718,165506492359890258497954821390147686902,8511587910032273126018147841616220278900726614708180622055897027780680558322021446259111614321151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 118958399409703304239261556607488711091663919645781740279927299588896204337880186613589505947845211751184595431505362948994290236425177814088107747403729872748841498467038861879341340992812167043401851572598743945537404088171405342004693696913304589427519707426068540207243823065789044248800949992665078567215877085475605218345593829399231279934369186712033877112275102372772346433764347345093092396557404479462116883601459678180886653156039839318079615677469218388642198385908390318414425374256337080290952406393659189366348877753000582126512437343012148314655252117552540211563078893305610358916896872708117788327420791058598824256144333135500859990564423581503897218948567445732725824406620348488007593274782967704005992791331498665486169243167868462687509652281096697085575390966608513740078033025776045898757381905634132391460095140538432014233150317609544131110878506705308867824214301211529303036273122984585681916015839345637905114413868647385626079409966013416752983684314599502976525402078578037395399648403431160532729254130369511554762332400727126941933414834056191882165739945367531024018341317665734424531754934948048270590110686584452082687828661007096373161990055304206666313775467122206538535512014073732219817314942909750444488058675101939214075677601204021511606640861170022437038134322610862033128586285636285656781342280336085773117712441034533319552776084822166685798031933211156755845775545962511395378078585536521146305317188223845624035833984584369218663845083977575212673392356358872379057086003115830974375508892193619612239553045051039772426341642774515571981689879227595668887378057502529917997815180042895607605660315357683957049071748502045335490134039912140205798050530928304450904750380241120526842452446986933263697112177814729256368645204421722752299804386645688214361709235490492038331254462723566948348418270278713048715817337948198995018827818013728638613594828303849410760595091101422456178323966817559086325296475288442227483342956194224314403222300859055516115636864931275923588572807451992079216289413519613555630376877723449454049664670362202859802724924407245909472018412258954246150600904082107686501428533531954430225776065208442428346491681199543114333516094173693668677894637122415239947930700864367749479400502762732631324434267709472357133193697676171237202448961522764579875781033476997396202715261543114465400492146116831949062674296495941112058782209875667657947275696691768201233259752498141056574757926553902797984949216512820777321914819289383097927440653950869192245275419677658316257764154534309574035219170964517695040808606479118452575491423384474472713187023303089893967510616231959419319779489728951913265906227634017750872354141637815619325059511398450187708374788782419635687539113869764664999865920460785092495314572565449419416460022387931887770887078241303249606269300592586047753483039376201267231755635683776854814250465278003430241646047792356087745491636465048265919349820722731478677851086845527529058246604722781794143151687200746620106176335645410222510855979604910212568997290453971706283521915519816567750701937497467859999931166115638681065529946186425607341527704669926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [225985960004859882678661500509356691992,1644360053834124851057981014944967000494617,186104252075675106644611919399380095515,196739374185455023761037313553412002333,24016036828635119678110564402598432,291121621600898582188874762434058588707,334986226650931676194581820187061523031,3169205088866370713557492830833,34401264525765547754731697400451720,209004190203027195483829063202642501465242642108880671530757198475,43162096766047774152942870219264661,2308641084901010426155525582032168899842714,285804709201814690946484862032551547676,2341300877964058310528334680080217579885401,43242750948432238402841872903017416,180786690857339584946068513693184037833,66265298808847388578767,329669314608361220000863092695000159184,289791500574969112473387018223030506449,285803329997958015855437189731939980243,285804709538530755002259443106014761940,4199373111202938668743448073173,34401432955729768821830085427598295,111011485838048349105932494193445863213881340601260302752428125571213131508231260538605631705622615000,112105111200439855068385542042177103780756352230140656332842927948761737815752087987121113749780534233,105543359026090819295090166950406951481627684413592578694741125202001590704233511302939141582952174554,334986226591504507318584238012697940956,297767842154862020708585894520412967902,25962722349988821341376621411570657,138792768482,2911758290802637286683556647907,22717804197572706780649241734026212,38332655704031982683285931383940689794920430960479353782106911856895926585432902834816430118254853099406844072934,40242836246231324739646833957540839,334986145461866096401557601740264313833,34888101785837554388561591848637418,40891863459700451058728490971698156,2341300881777161219535163002771723456517101,36348603640774365979220955191317487,4536095224758220198756466627568,22068687848796335998934887491474418,281815158995077412869076037362729096179,41657524977320113908159717963498964063937754141687,2795589178279578608735842149644263346977369473755260228600,32453915510862602248077773164221434,285803329997958016003047179914728379387,42594189297145527381072347183256573,329669314529129430118844100839923422207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11612502032728446695829946649887390236794188043626112589972082982059338976954625275580059507596436283859364752053262684358170092690445104044735168582009117798068889054252957306251258923670822612019377968484874799742857613824219515650470095715340087403809421108950572422409711135676004134174098925986886315869916316433620290874278461874663032787358994105031551251392874246916175741037467402367019629339448237929880737478552852495293781426553681587124035460315427395779581102183132125920984344646109261432480986745787821063108031729700842215748042161534805879173323974902982933983186281874522708946338423274016859646800207042531438444016420018436311121022583501023839566727073603971479089090653013681733325365386696324289649999682325315993128714126717161432368980345606188074321640759135218537591520405859182274814356425865888444358572365406512784238268998407360305714677020916058970166689157890921209289863504311467202634481682825256672788535160753735275631255236311919093615746477579467187063903339428477692403146575255638107117903396590608897872230105163109017205819376958818440899472265580282513996908718978522984662512283127205165106370936105373623544120482724339869171127952779869453187713856397200093775604748045737507483015174018409377128225884295078159893578978281650685418323522358086012761264095090467346705758393457771146272480598961247304227993669512811554081528465523503968423481361073092564951584479246005556672456257503906220773044404245268916314459441789735982826883034000128270593893131471514534812786521241671359138568296845612790013291420178658474383756338927237065468590017966073795172680378538043424097488934268641253439191822504488177023205762361980959660870978402839563467931251243872673826916539810239197632816910052844744716106502314555730626382904176828775371048636749765329921823652964663655083479593268889788632247713353393603496487537649484988619119293350696516508927754542266594702936361179862184749198066556708584830850300334825883388151454227373039679316080497566135464856130980418921612389768852092763095159203776416946948551039528391681271924694101489731276804713942475373967375004225635783960533728818477968207674839168383743724774060544605222141108591234352476254282398245245835935279442122602420383269583942369546917684091748462075394322223447553734781137995561489309112955740389457153273136036330099456847157296776432370765272287921461856979611516551848439104832448913311570873111937797372609136455018360367721213500097921080981792443462372280526400311191283905921004315582701388035868928228457598492786827338567109966658826286586968746165800280329687518909435596839988906166908259560461295946518761401711987020365048805345010963248205609751682081549796402652334710201144607148095383856992229963233743677640686527371826667692746256558139989308839399716241986614295592151697607644004909623819525156327440895430602209333243561968342807478236606126348217869788251397522954794425046723047082021317628695977387475389837028247033107754893611478163785108717143722570029404077967320)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2177964678688214697677821434996383518561281,152295843268327699178552402055046108166051680998934994523341971914014336062120171661841735741819950082,44542568424457712653901311507502084,41945152189828673927506035142104073,38133366589275718217158620500136975,13551206767339886365470275170098371974350749585114783050833511422267227967313386296216506702337043,30830976061325863755319076650914844,4679277017173326819755387254776316474476749839361644911514098896571567095148761974841322444516673261091787808,291121621541477460303176515840265360418,24502874109260193320881697697502244,115659393628212249445312989750825950296386093031473686213210314256647623325530624947847890026683798568,1644360053834124834132871930343378427253802,200734117808355358642840545602935657522,329669314667782341886543331485206189108,26936099741556029352577140663915576,4199373112531194322840518399042,42837340469862738669863241236419657,43486615319706200879726026239841355,150928811565338316725997456573514883015775109628495177079400356212538403551541010624338472641939739729,45110475893359959425771834543510612,45434994447018386152554990564086869,138791064662,138791326807,138792375384,138790016090,138791588955,138791851100,138791982173,138792113246,138792244319,138793423968,41944676733798531495709248820712545,41944914447302065171209562179834978,139867362403,139865789541,139866051686,139867100263,42269195287456958222492404841288808,42269433000960491897992718200411241,145237447786,145239020651,145240331372,145236923501,145237972078,145238758511,147921341818761675329807397600810865435345342137148569650490430701194430063721419815394709387773842544,147921341818761675329985266011228153638414501661017009979314921628724718177641868729906142023533040753,149014967181153181291993648714369676118021926852595175868703316004399406563321107777006465976285369458,44218049870799285927118155486925939,140937696373,140937827446,140938351735,140938876024,140939400313,140939793530,42593713841115384949275560861865083,142011307133,42918232394773811676058716882441342,143087670399,143085311104,143086883969,143085048962,143084983429,143085180038,143087015047,43242988661935772078342186262140040,144159052937,144159970442,144158790795,144158921870,144159577231,144160363664,147384931473,147385390226,147384997011,147386569876,148458673301,148457952406,148461098135,148458738840,148460049561,151202217905936193216366150941487297483375096283488388305129086610809359562520483700229979153308423322,44867086978116139380684467528078491,149533463708,149531694237,150607008926,150605436063,150606222496,153389468630719205140738653168604918848728265714381600741554857217219312561719859623453492330331477153,153389468630719205140916521579022207051797425238250041070379348144749600675640308537964924966090675362,42269848960903835281478738002482339,42918886068220688735045050043634852,43243404621879115461828206064211109,43567923175537542188611362084787366,148884245591001468287138688395452257447,127616597381139409817474135336864093352,42188739131948003989034980151104681,41945350216704183943947613135672490,42594387324021037397513925176825003,43243424431337890851080237217977516,43567942984996317577863393238553773,111666023710775275260071113864121652398,164835144037384193664963945110226310319,148884407850280715647325247606230324400,127616759660223279954587549687678735537,42837994143311386508185462827783346,8762595218031459531729805416699059,8762595218031459531729811590747316,127614650230198544068040666104337929397,43811946032154885476094455557788855,148889438561396113901364264429764613304,130279922101853633253984182421229278393,34401264526974030852492955592594618,25963197756440607443559670334100667,26936753373896771997326899487872188,30830976061325863755319075576124605,2931508511770125558515583161534,37159692081219339868212979138925759,26936753373896771997313700248065216,26936753373896771997326893313594561,3169281252668908119266956416194,3169281252668872081673844430019,4437086614293784211702045217988,4437086614293820249297304687814,3763492480381300689683561190599,3624840776211147409582806471880,2674044787859293618926168249545,2674044787859293621126533813450,3307908780684068547398021354700,3307889435804919377075756274893,3307908780684086572792720856270,4674732419752592854441660257487,2753282622960706511864854680784,3466384448673483194015612343505,3704068939906147500674024936658,2733473164185317259833700914387,2931567749578026538715247285460,2931509719957967308410813945045,3248480404358026903089242707158,3248480404358026903088705836247,3149471794041146863020470637784,3347527697054273456135469602009,3684254645279851767947855533274,5051104882929962842485103203547,3565412400770423373424913290460,4575714142308998702820923479261,3704068939906147500674023888094,3288099321908733349558586053855,3288099321908679299764377228512,4575714142308998702820921644257,4575714142308998702819847902434,4575714142308980677426222142691,4199373110022220940639400629476,4199373111202938668743985861861,3882421773158037992859834127592,4595504256057592763350442841321,3090043418600422826864725464298,4437086614293820240499064181995,4437086614293820249297305212140,4437086614293820249295157204205,3803107770711898492090389107950,3307908780684086572791647114480,4734153542523806885168571946226,2931567749577900431328611144947,2931567749578026538715784156405,2931567748397308810611199841526,3248480404358026903089244673271,3248461060364195340917863093496,3248480404357900795702069695737,24014927634359034497631122274653435,36348613611995264012428742509991164,281816538684205374286563181400411247869,34401432955729768767786889899152638,4437085405367964597072870511872,4199373111055364716153771660545,220668399459958907385740074008964404482,2931530272877618485211369182467,24015403004544226530929624579446020,34401264525766285732600836907078917,26936277996459205673996728802874630,220665883688486002845391156707193165063,26936278003712760627722096963097864,329669314667782341886975677055876207881,36348613619248818930118715507741962,40891863459698679883016460899718411,4549711394572603867728902718383357571207632141,26611551472501989533895802172478734,35374939035030261663501614721930512,34238985495089327314007140776121617,26936753373896771997313699174061332,30830976061325863755319075576911127,5457542365090589355716798673332907855564586749464409233104632736918340343595254126943124266237262708885684449216810816795,149835186243694492997980325245174737902205936468433552791226222843330913906971384026940841187262698781,372203474579307724337596985681841820959,3479275619725248328983523385117586881175983393,157122042436485520159703673733862617460938336802083,2700651025758472939899007879572004011414820,36348613619248818930129712503493927,1677031144686099795064038543006562897466666,41378641290188386404907991969535278,40891863459698679306395162180883760,30830530399283615249887734573471025,38332637331403948553986481599250556859626462548240635707836402278712030940441492576237810931928112362458410226994,4575714142308998702786828014899,28559851380096725463352052007572788,26611551471292768566371595600467254,233962301564917944105729211220783797560,26936109651121710621469840138179900,26611383109028836191610010159289663,2744207168724452118982514832077700598601024,1256566527022851728512931046763544096012235585461441687164011624025903973373816895208740413730565040215362,41378651200962698327495741146076483,28559851265248772599960081387230534,204715715834672574343773432228915320135,2918337352985941592883281858904180409832780,34238985495089327314007143192040781,204715715923870747649659740058528388430,174443973988401363246565036099699655027577094983116954663274222928,233962301564917945138945061923259389265,34401432944849288871359028661458259,34238985495089327422093531833013588,1238648569085429294828471508518996541787262421483564490884811711218193638404375607645693393784392183289174,233962301564951795799709984695933474135,233962301564951795799655930503409702232,372204042546194121397460360335843202394,25962752021863400093087530986476894,24014927625896553688260121381279071,27748455804794756830026510030837089,751327671079381300143742187551609514912241527158019426,2373971972710146969380657909356829996651875,36348613619248819002193903611188581,180786690887019922300633359198328100199,24014927634359181999515117696554345,36348613619248819020208301852235114,36348613619248819020188510105638251,3666789717468756055520180534594975302442822852179804280407148453795184,41378651200962255605622576806565233,41378651200962255191273814338540914,904041075565377917918433631717740013201130757940319603,2373973971095984761285114265297955621311860,285803329839493228493781202322612229494,36348603708474949747400941826479480,41378651200962255605637966211028345,2439425823195878592472441344927449115694461,4199393671353677495840956224895,36348613611995264138558121526695296,233962301257902770029004739477326796163,2931567749430542671314674816388,2931530272730134617810258924935,233962301257902770176578692055997322633,107672989922924603427946649144337168615704443799778809363174796,36348613619257083251634114519373198,70713415545545460784008519118240854196401973908633625456547220,27098388734991847698855393933858198,2700651024622628291530767023158802714629527,334986226591506925170187436274468263320,2931567750906282192812317611417,265862475864986437616253205729169937819,3248480404210543035688134415772,180786690857339584945564070951157765533,36348613611995263976402144514282911,22068687851214777970012093631698336,13470597561005256487898437153726482998486308257,334986226591469448026535107444248155554,233962301564917945138872986736766784931,30830530399283615051696364278158757,41964343434077515671559410883274785456876090745899158254309677809013167527,1484762178059136712309389044516303180361157172960597419,334986226591506929302600452734422095277,26611393006504373730557868005103022,862311080207371770828475226045567417779263266879826537581291836849,3248480404358008888690196354483,397739251164516792961963446,26611551472501694385977413647635899,233962301535207383458027994200604153276,52093929536524157818304,147926214596231339950955738130082466846956233613964295454183169807414483580383209502298522457324230081,41378651200962698327495732555650499,354245183993966258135752028319805183429,1219649107031430015179246485289451822290376,218001829662727834747198721987784578505,26449272401930184010181749831210442,28559851264039846780347651235780044,289791500574969112473386972039515608525,34239015205649089571513020943799759,128983942544662694295178733459481759675131256477140,26611551483382321910427464744834517,34401432955729768821830085965387222,329669314608361218967827416766899295704,180786690877151461277913056608269047258,252563623901301425182015823323668026843,269408099157023010857464874322448136472502234062624221,362234832558000212017263669949102101983,3836087548218650282393803440915119821295818209,3307889435804919377075757356515,312389269503781738784198393634795230693,36347989618887069809970807240136167,4437085413632196007489959269864,334986226591504509679803576414528869865,1851276983629437444081681113511025791604202,200727545634048443732645679314963469804,2700651024622628291532537856485110651983341,148888140576274470902081584110034884079,36348613619255902660002401454822896,41378651200962255659665772335011313,334986226591506925170187458264700818930,22717804196362452921568692107744756,24015403000916416018380011912566261,26611551471292030570492455897830903,180786690857339584946068513695331816952,2700651025758472939898859693068292361459194,34401432955731096933360196986869243,24014917728420868575359661779752444,2700646372324623240917706738804126041773567]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11211993372662052647200634099416509042626635601329536174183164643283782766447007640491162115075163196244095959663747942214011716290255168852931268179997474302216499657614887761999006014901197267160887887552666380947423715708585415053361152282391368499552035124339603499922895125292546096539092342158566738945715530763083663429634446810457592045567830577878577709528883395666867340086486306882231248970080342025957123117810360520642336904486382687823147910124265309192617693961461624202752957206321637181390949335575501668161009457686866677890999685380878250236768686062575227219834134626582017906534628678292638477125158231851084588663533176755450464865369708273519944864976064292647741174826580509095148341589230184034837424006002231249978301961642673288326715943279074847587722907727730514748050219204744106167105429260924534097181161465405693402418858144428391735656486956418495405704802755059013114978562704593111478571054183431863986841457791652863977374360918077799033349581967327027622297069134078886332644507892979931600032711917054541720598011604641805094194148237674764879224731229107770173269354829110806535211854661471866891991882742117409837752361245030546206230859305748934357150149255498149808780309807263928826491827706942313766790949419385243556441930570461116733932435153715557167901753420786546535863078582099596424829015269942545501327769478908041266553394185990836385517118791745313390563839317859969252538437917268463212085684332473162079533533095474366902443962703875220493692790542436482462811272188819727464497423678377700021121094738554365481933435348503209497626981742179804301215193096047741059999317199446872597770624735522196748666805554328135731954289019954740868566700350780185796154221360349721305299363067198962042513395221518034946644460631734695192406296123906792106979794766201791410641803576485786403206182548566571019632298524494705017741089923335748039436255559270777493453615590892695557974705944368675919009634007977991772478399619075744712026964311389592859548791163743554372403016218671030630453038272856270636505391516563970028670212737049362089981018880399171036879841299240745212933577343578507488445571807265691065047478870510064773997898761283832197764278070101818073766038885507955157155700985805042725881002032700650746072426782444639273176930590603718976770600216703743367880541011939469505930456208943744317320946769738461684965004444332309374455760159180756635528514133153222369325646385275702524355869814376648968829354003056286956823133667405280981036699043796149612474893173610351530086163658446850979632453941449968426578687584091675619945401947513031900956919765867434735120231433293148618375318068717779619799407070566008325834523251865844666138735835717598302688873215844020737675048201905334050872298195797040592828885476884581291342236864661662919112170496409375793815870830990214193728400502345963551493048346562109913348169596734954695166094842367141024644322770300590473884980724014756081917223211684971677961999824172704127410439657011214561595101935088649883096744519377481001091584265383242932806665418422096429644989133970451534283841891235325815137534972440493052537812745596604768385147045829036968395585796531247730737206326249793402410324118652549061079430118354679268520163839474391138070207097204875182300781701838439805960299567443199915118320962519456128400752144416067214119923483052731567333845507517816867130367091379233448065099508571329007588136397457873433330391164115745454934530967742248443679188101599114058893701883219807171175835477716601894105264120369217464299580147469910202199943435469243356600131892988783866237889529152929948799645384772896925820787636877922158127589250325669605204593346348831775230533025457591472783764682551630500386848669855959300711174668202000226233307856724664559822520911997225764089848809050006088716057589718206777302235877942705530239801577906606278172028821482546047454560906966800431132808654764135408725488684809081508310869065180613891815292255391637105737851840661987668552800507102577070333363203350400932099463480381236361188911128191775474121299776656123098650897377035454249321018636758636444949959223294021552560497295630005592932769604008881684668142386255460232520555506456440937483888502381015504877316295772408336516017381415843194908329510037128920903033606509303162410115990117024572223818650585055446003501406)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1644360053833817841928238240636792017688068,91719219157009589476279920526799323927938349995527,24016086405474498940258565040117259,289786957275600183955413390601866614284,4437078158896686718790319642127,30830530399283615249872344632399376,22717804197572707068886214955800085,24014927625896258540359344638301725,4437085412451604391172205090334,329669314667782341886993695853505943072,200728924847881181770702995869718222369,24015095995414188626730668753360418,22124778546456907211651537655579851583191946792,186104251956814728986137381747525162539,334986226650931677965451300636611843629,329669314529129430709572300759698511406,329669314667782341887047811617607128623,269408099157033899893044085076450046244453651451057713,22717804197571231167230731606038067,334985658634516796935760820683008644661,3288119872614595078127415236154,116932263533857540553524040141639520911905914099262,24989711416483701102559725712348736,354245183993957794326849152608494523974,180789044280397931634582743388680099400,334985658654325046490110490913550374475,24014897915335315691232747059418703,4437085413632196022885269640784,24014917721167018437698118224189009,27098200556015585089220392424805971,348267877318712142683245419468543039066,3307908780684068547398826661468,30830520495764333570149508827223645,334986226650931677965451300632585311841,34401432944848993723449451261204066,206045106079863439670147300489048036963,186104251976621769614739479548425148005,186104252075673897719044521743305938535,197402690039828757676837930387556800192,41468604950067456087752,233962301564917944991317048532981880522,4199393671353677495840957208270,26611551472500956462171267321206479,368623556022413448863595247285656628404247507533392021096325289683,25962752021862366931282220647487191,196739779833645886687998519554443843289,186104252075673897571218367574496777946,204715715834672573900997489475398571739,22068687851210498055109441380161245,1137511577891686624730932940520992638815472457087588062,334986226650931677965757549817104176864,186104251976621769467129513556235032289,41378651200962697913131583367780066,181245383063859461870531700954049100557894309811940,334986226591490000061138881075369219813,334986226591490000208748882253810767591,289791500624486714044802229218995476200,36348603698803543262561294213355245,233962301564951795799655915099240568558,22124778550444591446594294754788921208657581807,22124778550444591446594293426587290517248579314,36348613544294975410161736666748660,28559851261621995177147189905331958,334986226650931673685770576366206195447,40891873363221060489669272447751930,24015403025095670316473141196265212,24014927624687332720740317417150206,30831689114788491990253233103574784,334986145461862468295644954169500768003,227315350190566762419493051415436924677,3169243775968373949579543353097,24015403025097441311990608369850122,2896650335486922270927977336381814061733643,2700650360657697179471860376453654129317645,1644360053833817841928238240636792016901902,34401353716686922271041619294885647,25962722349988821341376621411342096,3169277630613869768457377847058,181244044981035924937849545678570439377933604230937,34888101777375073651259213396514586,265862475835275876673440246468148991772,26611551471292030678585444024489757,354244615838900884223001227105633670944,334986226650931677965757481639330191146,1287211000938231860638403124289886978999019771121833772,35374939035030261663501588951111469,28559851265248772599962280142051119,351586728002387962581041538487933835057,13551206767339886365485654800976919914344897127625963140696714208313728140207417337518245743269687,42269383506330724808859309045880632,180786691055414826935007816193742739257,218001829662727834746766376423557011258,42269383506330724898931301593290555,1238660052619038608249902131014494185720464810122743910732411538173238821018596307205610503073617493989188,359057019408000589192337233,1617122836075932170164761636860495122241374,26936109651121710621469832621758305,186104251986504738041974677508349728610,135574624110,2177924133907869592566920800272141586536303,186104251956814728838563429157848749938,186104251986542214447360937618095445875,359054658098656165780100983,2177945404801314537828400712023808433198974,927990703253169466154378442547320940739615716728248193,27422946905149826026989546490664834,21905774902143333542426947486848899,21905774902143333542429148926023556,23853123972658047252902510973785989,4199373111055454801342875604872,26936753379942138965160789619939209,4437010451524300507314308257676,4437086614293658086721343985549,24016086405474351366305971874011022,2931508511770089520916028692367,5159836853209985630387390551952,36348613619248818930112118437975953,5239044458524485725745940961170,5199432795414176724581936764819,5229169955971864506967905408916,5348137943378281918468561475477,5318275039185573230972252690326,5278660957928441062175480715159,5149915193842761513585971795864,5120204632899912386988392814489,5159816296010221388152397010842,5318272621038750063339484911515,5278658539781617894542712936348,28559851265248772473837299709253533,22068687852418981315028874801878942,28559851265248772599960081120139167,28559851227771334232054041976772512,28559851261621995051026607250610081,3248480405686318590380841637794,2931508511032147689380639905699,4199393669877974005338281744292,24015403025097441167866622859057062,34401432944849288853340232105465767,197398795728060430382278419822793562024,197398795817199366765743537970797975465,197398795817201784617382716648928155562,18174980293139174060225129935280043,15577564092362419610404890259658668,18173989825034336628310232526919597,20121338833890586605189582050006958,15903310803448929840574241018222511,18173989827452483451477865294698416,13630472548438563328977626747606961,15577583899403343360427663064012722,4679277017993646063719052929596015241653593948358487843750851819727256690952184989479225388876671631476496307,180786690887050145741343654714395563956,35374988619123491063346348387080117,181245115454917082018488752111769658049402578048950,19983776343622017019636671540078572498660530103,666203901988597333461523275553333478455061465036090943840361192899284775420098631805005040070740239882340887682979768,110356576607101796620902541725073395621210079107001,84326752168928881540996259310121983049956012828886167138388964085822840403389536418915396417102687392240955922362,7847263245530745545428714415804698512982947143560659736508,447606166683197760683615782468577704922341420401486074406953392063,41964343434077515671559410883274785456875522759202093493273469692433209280,48552154674371923908545,43829788191502278694850,330041766593454182076880835,27422946905149825990960749471700932,26773830569670458164952863059580870,8762595218031459423623622881810375,8762981469831269181649889574098888,3169281252668782003083959244745,148882947635668981759283570358504167370,15745110173908939150254142969809128699843418059,105262583033126436868710354741890553928132723007791325388052428,1604372926958157698836743419768482128931013011853154253,13069576964273974769410437655799813804353867091960876079054,26611363294734209913816903898601425,233962301257901561250759077438902245331,1617090935334437791423085076573206997997524,43242939167307185580800907216590806,27748455833810304666350919728011225,24989711405600417246976269611571164,99641144959244673153506194373277992259805257353896357239625697,388070205934956382462777316,25962445012733657300747364502116325,26611551472500956498200064340236262,186104251986503528821133269484504782823,34401264581377316174745946485430248,43242770778445114142980012639426537,233962301564951795799818077685403883498,981854341903915320165893668404780526834376466741073900,36835133924360283479665671080613869,186104251986504738042100789293032380398,37159692092101738279995128829876207,4595504256057592754539315238896,26936753379942138965162995085645809,1053712003611705592288799963523620009300319538963027954,13069576964274287034289060568319288050555597470766064572403,329669314667792014031492556575431202805,12533438077971378875272421178090791512704129017,24015095994204524811236907124824058,1056647056424359669551498433697818106935062987899246590,102285481983]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 16970900654931642294266917542689333119010915403307216114770537037161800523211146150898610009372827316846274518636054981344309400510279036935881051479491317129190162235828330777287307696800992864045744183417265913627635712765552487556651082706012787389338530358430382267744514310719413364356163613128678174460655189167261367747894243573920005366850990936044745776347604471108387230718866029579859942565291097392787351071266454458140975037019255499550522709775181948230025996205092910532853318482735023622756032381375874857464607949141960007123366563607386605434405793731652597216851604001808491675669010910595252696417079376765855236153157040438373440433100902172105587922167173582100624857495848597474762864265922826046650191185128117556499633452653468642081441424822417492315954183834412700865604935503610478580425008993693930747631203211434526309497334144691165649081009033597611516160421487142186712316214836826192271887319986278652835346891256215720053412302690121524343219015595218935277873705703935483046628732059610496147128508035246634259049447805998468272585696331646428653389941393525390908671514936966008891049639523108586042550676738706186752306201055975285170137228434546340025245218569243406233754309062756068465494614890873303514746938974244441121426469980228897852087702176155298511434994715206521135666011015897175819906260102887195517663694376055023141373167916931538751628320616041710648948036749349817005340764370685014530168330446909372308791505846580030543111125789680217050346414042549275579888089783467019359976424829610776773709966131981418650995274698364612428237277048578140975600823727649737289623234282048316544824654535503450594796490040598678157184381735939504388893707237555591602808644706756009980581001283799796608858432851621990283438338517438389815816298257581810365162172189867359099847852212055976924221757336397942627308271662636168723932956939365419623966497781646202800233089302169823862001945476305230972795493649084872155972932583728669655533493733950834104955559766666603097488426131111648147814917899919355066738845625991190995374001682297210479975494429103977092931611134961578638743118210452412004000160083480776355629991460225467204756953508461615511226924059674664272933114051457785774991546768132764590749105538122522719442756553814402575571870474303855162847263854122909766066746454583683125666953693148162153922131733772673178488648386236855087209414022313155178615960870587858710197084797099224378584635496457406961558057416154212627956275307318033245595376556269615049125282518528136754438970742003461294803304674087621359970331466887982621355181059385388415034166071454370986996885856621627693056361510048029922973571041976202267574595949946420905534968892381450186893094242744159837581510310036563740587780563042078927609053256521088648252464812948621819103284660535008744209264016139353858543795838803169870535008312140187068721478925006722408481198379720286481644932956806498776152557203894893940621550825708866967789960625987849986779260382081327705022656684862937592752830253502122355740615791282584386056071068234014294973599863126762352909407737050750194236148086152804479409576794104355382689029596261001957184905191735315478453623036083319342462427197729338560404810089246081723607368785408851262890140157296301243139925365230096226009061096287372734697507528300825671450111985183395123037815709619702476866295625031390115531934155455239136174813931208599007458501518259587464937118456181458507249171757738366489718870197738903157279781406596675204124974580722654956865059068810860501293278199296424373372146901202770428240802299421723178040100829803644680983788789248854696543205275375845718580479931534168403429708693466831474602201013458398876618063204675391857087820613778460921634)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34401264526974473574346326309705732,218000531509276575306987840853325748229,24015403004543193477223899436587018,36348603698803543262541502466758667,4437085405367838472092169279502,329669233399488593970904145081876879375,2700650360008570948939381839642366060173328,348930787247542048228223717425398519827,2836646320513669412425570823782266377967636,5457542365090589355716798673332907855564571924457931928257744167742671168091067988603301036522339568441185914495095117845,343611846874858987872655140025574594584,42593842634030529289036857086285849,329669314667782341887047864394165262362,186104251986515618374477320955604736027,26611551483382469574447648922146846,329669314667782341738987399898625218591,690830155861361803387959049654813594868436065895275032728246431644662003027661446541006743602830216015535354775967780,19180029382980763326010922409612572752151484453,334986226650931676194527776991533078566,94766929962,329668746621656901094343174866144335915,301058098604288299313403956,1922051727291380289608230757603231918037053,26611551472500808888218682208196675,186104251986525289929022537142123075652,73348596419514594498643,16588313334039930388908264619394682144649910863171916384408896703381151991295071978456788353783893,186104251976601217432669841914486495319,40288013329350044784728,170161873974571343774956152075113404506,44715231907040337172576,190364379786527528689797573576860951731489330010209,36348603708474949729382141777057895,334985658654310536576153805993287620712,36348603698803543172465110799095913,43242790587903889496203246774229098,2297891166231496493352251136110,45600675622578395650162,42269215117471162128203851665414259,329669233399488597660252964229349906555,1484768762577240275642494071526380411887058966063519868,2384862342304061599511407313988076168714365,334985658624599975928452584575061465214,289791500822561956476607513468725762175,350923493178663382704348382329758357633,47371563053654512605316,41378651200961074725771478679918725,904041075565377921905630841241999991822377204750489739,1236408824343251490619371216139566782466236219763450172085142122158276986900892726709245597497314854934668,285804709538530755002259443099572312207,3179125528681243526021012101264,59180271851081605716115,3773497558581160744200061098133,223313615576911685274113525629429387003295581242714426648460381029777444879687842508413083,36348613619248819002176310619412637,13167656678890239139108759512824135390689579517708918167710,4922357907851473454532463892639,25111423198109535113332885581654124277511383157483258131880098,4496472679249391230081975818406,186768216868048416360783676347496110248,1922010519275993548615007686744275989665961,3248457433439234608620227500202,40242826352383154955394987140323501,40891873363216485354799449295820974,16714508171728172569941815892154544,1486422505706640579242003248976725815695537,18173989838337981510897889685248178,10293792989371201359984894935317624884027833597276143449504383454656480735406304009298672309931295170560628915,30831689114788491792050864470268084,9266307852980547528352010785321518023861499537242063819107364051805430282662766339472027108049678308160411829,4549891071638355204385110300131858758770989238,12848960464113831284714535611809212740503681601742701697207,138856393785606277432975212465941412166211096680632,110356576607101797107680383093341082296983585298617,904041079178468957027499746278451503659484231619582138,135891462832457596544288231836984721799017782962547773366252505573567825554280659398224043371502082237,13515079215516484965133611183680736567083767998,13144250228509732085025277803941118475626628276869793126591,14604483842678171126063670352779458,28337225423931683936452,8028758316631221398439829035508165547103721675,348930787247542048227791371861170952396,15746111981151217004351306873393275298763610318,204715715834671364975213941032007899343,220665883629064880959728941110247463121,539746387153924150805006531880291308184850249113023757987965147348,12533438077971378964404104006638171305441073366,188907204782359148681864558178832001623620879849691,8239196750133681382629588771767128939932095406488727991099248296237400016824776514219934654739230584157083871,680633860837907818989672339316824378448098,36663613475681846271812945831373013539505639246025000904132392460279191780,980554908393378670689491458279,27018269278619626474033206188972265,21294430418506025786934206514259845263562551551954648928950506,13143681514011552953858130199951982725437948920181880723694,4922357900767563415866037639409,3258340395667877285907342203122,194748884720298308927348689736665649560902680287475,1023782637246374174374468139226923248000974142375565558,341258444614200913996833975057638725687079334980983031,140911798570491501165787385638741743865,140913745681813451726148126357649234171,8762912169371864912962428359252221,1747759363501921314341154154637757568358655,4179560028158991884237173528833,8032388858218151860399957738625283,4741349336836529589762200216087433459499668088550373786894090825214861517377321190603920216451505529812709636846936758532,227315350190570389196951915093632981254,37484279964356260222626800415054088,1486409877147907927196495103754901710280970,22068044119972070678404813124016396,34888101768912445249696905690585359,169496124072596100183526168575541025042,26936278010966315509361283783072019,18823977800884979702348124209748244,27098339224645602340967028900698391,285804709201811064169026018145027430680,148883677881642875733683170053094414617,16588313334039930388886552166924197343505812797584439665991768091399724871109412351958865907128602,22717804271320576104158571121613083,186104251986525289929022521747618109724,30830500677841159234456969133725982,30830500677841159234443774994192672,24015393153007870083274670648596770,22068687872975442687037827812202792,285804709201811064316636008327815829801,26611551471291883068604057329113386,3288099321908715335158465960236,291384182281434711592540461,3466384448673411112218627905838,221988702274469065007195809337152149807,35537307324328882912408855878768945,5051103673118555361937637218611,22717804196364962093129069918722356,13732668690003615864693781575792508071997690160757914474806,289791906777763158809924318839562705211,3307908780684068553995091122494,3248459852176353591022632311104,3248636355788757190252242934081,312388539069637331913352153700063975747,30830530399282434243902862874024261,278644593320595867425281739901218278747926050733860478624069801983688388483399,24015403004543045903271312713062728,111011485838048349105954726274579427923402666230381970830735953408268934496538928309298479326524709194,27423036036831769076487460338374988,3763492480381030438511077398865,4679277017173326819755387254820782446547453752297131950578196620680329002704781565418438933640824526624364883,40891873363221060489675868712212821,233962301555048275485426931488470636887,36348613544294975211974764958095705,233962301564951795799691952692352555354,68704889768535201986064597818635665702545920870373377569823067,1017796326450663813898155357799849828476367701811501406,26936753373896624423361110571653472,26936753373896624423361109497649506,26936753373896624423361113792878948,233962301535207383605547890398465104229,329669233478722805394613746869342837094,3248636355788757190252779805031,22068687848796336359231651895089512,12163171762661072547789778994338244753001857548302027233642,186104252075673900227801761947293620587,334986145461862468295627003542128826734,25963197756447100751516811624716656,106265644211640581674403900863913020803055676171799866053335412,88431287059663199562113330035020406865237933201782,1287211732447286754534100815122849225521768033678694776,1119553376611930238258924976790311678721527968246208889,112543654968936352920353586962009383450412436822395,13070103765463135331502226614322835946057890073998031690109,2874769910608125609150234039598758330964350,26611551472500956498200073198606720,289791501060241607873256039778228803970,28559851227771629343926026264123781,26611551471292030678585439728966022,24015403000916268444427422236154247,1677031144685535290778904084764570642160009,206045106079863439670147307086117804426,220665883688493256400344882080453663115,30921872737681517483879854822070529824324481022484722605762145268655036812,26611521761939866039092088924281233,36348603708481443163462066356263315,58861759635148802806123765577677272310071588816921656580005631363255474586,181245115449477881303185212725553022899297581439388,34401432941222658986463332766325149,180786690857339584946068480707029899678,34401432955729621229871894677821855,579284300198148260720368032480215871863141414602268146634802174371,12163171762661072547789779237727159996821902635669042665892,180786691055417248476049887996368329125,2608810269265688781118967317744457423132746733817864549264316566679858344934611366,1633829685077949861483767215868985234968142137040153142859422332552439639754204576426569603496,354245508532341465924518042068999903657,2814902813746090523622507485805807757531565,26611551472499923282298785941789103,13384332780158565265275022026317605788694165654972122735072956085375595998777239636224228076919217,252563705030939839641123597313348868530,362234426592839871549864998254004541875,13247998461162515246703218003977310736270596536,1388517564747119658883072548628853662587322,10985832063390853475886201423884777994707982682161387346364,1655299685651887890159782656728240904864029639753341377,4575714142308998702820917483970,1508709613137665801482099936108461378678161753276815816,268701994432602288119169421292091349065902208437623932781479437086644437621230,3268310416200443119517873314288,482201720958426703954327469649266191987202494851748361943565235088180874680831]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1251391387820485339258934789595114460536426813476100659696508128001295679427807511416768308110250145404606347218936817242424365558407993335143868605931711712387721974167303002522699563644187265837985897521893023678252987327668778469237693485971439151589284267362711097687087594596176525479911678897882776045433106204393229465074035344657728491468252040091469900011462681533633922903350426912487085222192642460857937917410485735988742714960816053479641802665460164853304866132163012785376312217678211178657853406772468857905630286663144113956403682525535399989638634217499586501218706874962916479980271489097236123749084981135408378929637894708664319126678906425813112437541779355721705596692646521694346749745857288059074893733472926774562851721196551045681209425713425643347517663405504250839373069936502677725593099812833321279157652313407640470871458664363639681994745578652088036192443721770498876577362419359734808008522847984779623185721193755780884933827065351239062804898629523805684237554095944398030464620890396596862795082312221556214119464088601505120507596038868064046073418090423754158052809071328548932390870238018544386122036674491156260967334793634592103082639221824885617396818161044373130056092398953333281195371949169513570517021913502402709669666513566260850759977502691601827570774861663657561577139085340141215067131096190793072734364446746837735401953441777351017445798213795719684341964158087143836038497228017765326929214519471922581054635072324686645018634593262387129582186761243208220591221863256981371230646334980062030907860473676578097764745889518410400055982402058382712591628201619210430144884045845818324322303331409698747069175821203188758824211428773553796888791019349645260773778565936922599753684348708043983200047938071227627920635415647063649376803943735254109337301716003917664396704091304069538258636483160105654499956942602521442732550798021738594370612553188565111458925158718092503648818747006504742960929979037006811484559525429144912254916806284297566763035639017386606645452800566347029711281075707044730913610940157123645452228414116878105229009873439814271384148091791582321459145953525244212720344177504780455891591011759735612133365025357329523148315252587319325421566917531428695405518553472431314489156275111610505242261263819892943890748344732804820436892410330210320934121017315737511448810219932748655412104800344519839573102139823653327715999355452560259008867172690964237429478253844501433146658074015865159430545253609475020797672346966802807166674583329764628885280632064332662289707160308098089283383665774282746110335099973017936349131303844508895748291123836218034924332236631279254511878258239396603777781027383246322376455792576659014309579491799202296178490728470260373817135169607485131731532860498798572010184600590031567178543573344952160703914963451130032293347846906540403843806019389313841330338292521838033824744291548371461129148891344969880594208839318269470861803113389884066735475620324451007800323960806968696945653145676611652291275532999476765827507818069555393638934289361045497298462455483899309410895592702298800984859079555427777377142017639584705839744933172331378738753688525223353233101696156008003864232103549314987289426358328638469614793122263562553177783698247734678797369750364146869172784939075975547241815172748353089423912495626157621065069151969799505903672319924012737266719437939612928906198559634862863094329029554842950265890744777336014059442858757280495275282789296411308852141033192947717219945039313822644812504100389537843172987033532152795246427118786493634510942423626151148875633818147305958342896256697913354665043746188967735782556580313584182367330847431312736782555910767809335356272962600679162156748114508885348080403415546193855447805023238631363531345011090683244784412072861946587968991917704601799551507262)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [18032285600906264119478154879192754527381663221062205411184176572418998636865592072719,816260259359509654339394599594737401916026644026080118780498188834,180786690857339584503274565343962733465,81210194753627493870793085963308901093338777251506425254956386650906120440572261983119623536131546010,171006887897651773722608992949133136931733438602140,218001829652820687655492902081750342560,4003920698605916771552270399767468241963493912519992620989330372500395,67111925513908432590562791616166473492147127479730782284509466657934818763294373518939532427496570921545435953120382660621497015461635759307329426791423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24917942341576258848175741094418990467303107246920208068146114211159639562601638728225577594168542431786754046304049575790642733529439755736527492974050465069724060883053656243121645000186434060058244012544283462105866068384542369588746242178149578275450467443771138612339369955143710720903777901074575172101140163195816440142467990971583970894407521819689530139946189772131140816403854516684617557977958728345974116480965621310518327801488640312336390004105099065573239093660863225573104248902146254216233416088508037167997234089352283964233413261079203820856919755478385848392033509414502012286022381388367950347258968512953341094010555797793722396225036546104143771943214450253763694652319227358486810582755892164671236234609420997302802508148327394192834527862318823335511970699515582270862945379603288348304858861465785727260139130406141661063178445945414151610697663410578542188490177221038932282448273904595847263159764694741540314942267575158334919507784473208302429834752118644886732494876316582576290951572806095384620793772960597250236308473886695169658741153811848863933510292383497260490559771253022476844143705874545506634467479495165941636322222639745156336051793046096070979604702938102881032471962104347748943394010152497811163460152996954894320279163785897379228898552008744256230897883556300978471794162653012311125820589089772005430270296229834115573917584401664801559458100144196041211756136268697176170461497284362108593782795348890560956945412106651261106038410134261364134453757816087934344871173155579941059713996407645608073270851844503597708349662197482517821424896298711961964584475183247155213511779202156238088963664175206190192418791117955570190376850038409344071145557248901020080470519999728400183253133906649521015551416242330797808479953372147138612707518807110867614299148004453265922784639006099672336073016095343376559423246171021990237126774819430371232136471498084924034183586753199689141814293370235336315279079604636214739191380268994949792887342563068115146325115872910225844002601615520549107778035258979456998977721240413167389969949514213191028778697112169879722313264835932707409010524323818827371151409288499606169343459545732422257591769770215150550634192629713601279811688278814893957225913931339282335115708262447025780681276131070622055781841634371526862723831337737987364691448290785051405792481226009352212904808459944143789550647516832617672528077595624487429733390296478091562572712671650754180797418136322655356893785907046055994811422443980090034080990580520461713096395736397915637694797871734763888873221414256492395920064997444500773319090088164339992215027271482543607293034129931095367766488019359491706861760667276823920382637013081061801350550325510954939698402504634348419067531781071602078649)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26611551483380846044780974320131179,26936278010965872715445920715906358,43242859934308968200162970861477187,204715715834672573900997509266607873348,28559851261621995051022207056125254,30830500654868174100515509490851144,87990206096416152337311540679525945764537455464429852741541251,24989711405599531839307121832533381,5659424725803378123884128146297778573708786896532201679607902466737073815528987092290363094629227021901478323620489043334,5051103673118609405130481048968,353595011656118440685056017081438379401,232140617392773537175674250,2700650360657697224210527417536525614095757,22717804208451710991607597218667919,3248480405686282557185776164240,233962301555014424824607952324516158866,38332820835930419923577690327783181370007638175981042726545903288085526267756366482674677160889179822476673260947,4679299418448537588327354776340720382081010519528935879705310459971377718231734901871670494028637407532916116,38332820835930419923577690327783181370007638175981042726545903288085526224198229350252612244398298450866322120085,38332820835930419923577690327783181370007638175981042726423237793936223709812980691155424640863948388619761327510,4679299418448537588327354776340720382081010519528935879690336644767599987479681138725476056881318981256977815,4679299418448537588327354776340720382081010519528935879690336644767605428674319585384065868862733476494941592,571203542291081248575116549846279343515748354434684555626261797456982420346640764004574713974770383297946,24957435293892099431298917417690981406863257340236913917168018363207365284339754620955489672407404650350273625665752898051483,4679299418448537588327354776340720382081010519528935879690336644767599987479681138725476056881318983672896924,571203542291081248575116549846279343515748354434684555628089655758224819038955188472401620884636571901341,4679299418448537588327354776340720382081010519528935879690336644767599983491834852473773338576264279760149918,4679299418448537588327354776340720382081010519528935879690336644767589095120707380337818298679959251666967968,4679299418448537588327354776340720382081010519528935879690336644767599987479518839817640329637145629817937313,4679299418448537588327354776340720382081010519528935879690336644767605428674319585384064540661115975735811490,4679299418448537588327354776340720382081010519528935879690336644767599984156448850366231275028167809631886755,4679299418448537588327354776340720382081010519528935879705310459971377717567283202873749805531138139699125668,571203542291081248575116549846279343515748354434684555628089655758224819850251572619796639460026845601189,4679299418448537588327354776340720382081010519528935879690336644767605428009705587489188752569983187783097767,4679299418448537588327354776340720382081010519528935879705310459971377724213909959628816810140348177547632040,4679299418448537588327354776340720382081010519528935879690336644767599984156448850368650454869014568203558313,24957435293892099431298917417690981406863257340236913917168018364412568817533997327660963232052435803414373583965521960869290,3046561925523937945737489923984547098139436394557847296338642055195083553010208008812689568615620536597347958621261110699,4679299418448537588327354776340720382081010519528935879705310459971377718231978330404622348664737458039135660,204451309927564078541200731485724519685023804131220798809440406441267763753238503915589342877442686825778727833058665830866329005,571203542291081248575116549846279343515748354434684555628089655758224818876715723521586173416422250749358,38332820835930419923577690327783181370007638175981042726521383359431672046022632930240272213951279996521735626159,38332820835930419923577690327783181370007638175981042726545903288085526267755701868676784702952727918946533088688,4679299418448537588327354776340720382081010519528935879705310459971377716238055207088833932627331079418781106,26936278010965872715395334322429363,571203542291081248575116549846279343515748354434684555628089655758224819038975000350799536808000261037492,1269252068952525087803285264058523756454826752113483192,26936109651122743585088175274859961,571203542291081248575116549846279343515748354434684555626261797456989066486599876707164666609387670969787,291097237868839544556455308971643790326510756226052943154621162825566465135021681854350340998419132501838499158915300380867927490,4679299420636255572522055746383090138906779464379787732902351399990995143147773226289089176270708742270590422,571203542291081248575116549846279343515748354434684555628089655758224818876725627041900456458621443743191,38332820835930419923577690327783181370007638175981042726545915268745376786356748228180631635847970288390513991128,27423036036832654574369339227610585,169496772654142690473770691678209318362,44045426392710527726035471663297011845507509178764549354702639943370803125525568816146351384332985154969041749048054419398108,194748527886597060954438363504550474099199276326366,25962752060549764136460023461879263,334986226650931677965757479436548840928,1307705524235362103491457352333503247477071118604857828405319833853414,314022167784612939351895298812378080054058764141078239597579119040453549160187035497508296104378392471444023473708519,4679299418448537588327354776340720383516654642792986512003509552927040629873641036986716516288628081415003642,314022468287942000013948439165199821879447018158163111987877865590160225385133410520333278996820189363800642456493567]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 127738837119182083756619952591221761114923893505316390251393278593896381671492194463519051776979819864632116754046678460032493954320907751309771132812521690361315051188424928650889862064395718087331173308647364136586471057785934025418628576968892411171023555875361817126984367066006817546377169758397506464160883670081521091110588177395268553031223283642883665536645474113351626316948966403706714708019562218478288992780037671898736306111104353832918900792747875069825718812937615377233290025840741640804576296418291087457212484296345954379964038556304137619985387984504050432531236887727480420302926405148144773319566460193415178363580527805457071377691022663573492496800442571897546823072109754053490428204992886745863205941016204800854418678804407913820973420549927759795359438520969162825634355728368241206132319636073055269685755204082609859591667198906903277126059309299960138889964345372217698953291883730664029972005785302377343140817554050879356563872588718079874015908695248551913116689366162059774565326976953697968453305646116919506266234485424159581233886256897838926865710500042591952071304605638381906220748136316331908013117420859903354031417243935174834567791643004517104379011339516801905466288328021974850768796981448307752992711971882165216934011216147315363183403997388714836820624740490983126109821372965818550447924316839210989366966316407394316994403733729007501997925948371616684592551611264294966082805431082147427866290322573743409107760814681393081184593227467751901553254073899099038725206588688120161170842239558498134406047765847881665831392247849396711859050707380993159902385630601809466033816578007513711401772845930270546038590423470067742550611318684932348350313341877370693672175231829136069788259289216654019878383529761185228946072693391040002808861883996705456980311430162064569025064214728831449956338332624259182365316485969921079633953258362665458028631087885178209362173469423282212457760468956840119922418254465993532667011180276180004494658229747726822539666919805263361147707651934286374996712051164643383746322466649871195657755118253701339158305871033731397960623835518500730133695265518529103252052548342430504616492444765427561249705640353485469338051017466871933422042856556285508568408792036367053003156253116941047324317262025512676553517576431460287826173610229408227251822092637495606941023881572764605659894897673409739657276528600950227194683240477741329837607120425875875723793545758935332991962481775294134380122670774685643914762082861915582601685063833666937350336397824116867474507242227523014413450988610745830739750891805369783294002397675687791157037776101507773860005841346072690000305442913139051680066928798947300674900319606299717264702456454276967651714498863635453362452551113820463416388396102226315231748558204165480192860969823566671591549127259059252233655027494307447473201401492586938904460874877426249482870925145555982312515048837685572079851490448358246405766998185403486247336598052180633863990753798417013444072502984943805268573489801514067064865371456328)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [993837928415444603526005577837631785334039746735971861,8511596058176178463922687617633929009601442235712941532262461550441603409310063587704625699069588,289791906470754029510015992413751484054,980516218044207988565208047256,67492398958007320341106676546236050854535694259354391383862322872670199740946998348706725799796762103768353447587,353589251451745057640261645543064510116,34238985495089327422093532638322348,25962128096456822784548699386715823,1344017743016518594977596443401587901654902905877143217,4991224191936686690513721384727187462517016414311380040989321867650437993071680406403202278021383897730883250,552897732264013889200220347129234670569242544038001529244127535484732375218981697026586917256050816533870755172163264,4679299418448537588327354776340720382081010519528935879705310459971377718231734901858372014738859522575670978,4446988934242293590981405941447,1595389806252153703421801825166832420255186735115378376,1921983935365441812475122746504782826020569,2444758020084025206276018839723271855185634,199442100229241926450655177718381986678473686004441736211318110138905789023086240482828035,1633829685077949861483767337196973362877705768063571150113171418828665896790889456044242738948,1069691426925276478632840240902,7339766774710519918403204106406968903489194871172830823563815772969991732792824178644021844540495905387814663,40888108580345337368688405583685119692939398466038825295784524739792521865511078072443006438620311917185047043848,4991224191936686690513721384727187462517016414311380040989321867650448884768149557322356684629249212333268746,4991224191936686690513721384727187462517016414311380040989321867650448884768149557322357422535056353581440779,3763492480380742175149576855308,609280296867271324525600754971580500795534230262619633909829329547185899180886568333490942953081865871117,74375036238680581607128998409616760351017362092604935780008463079488843576212272625946636032871079694,5278669425574825219746456313616,334955385490189003724295418541548500524559552233790056823066826668380339122266753564349837241961747587510526328020753,60127369418428579171559048039868110809571351836584748260719936426893425008617424585010234683209648199942841409298,492563410275766920573411721542599563752008514245329224281507582536950972542719913830300553467942540793213414549856019,60127369418428579171559048039868110809571351836588040073303600968472872717963585456601501416042412251065956278036,60127369418428579171559032125342324144210935412422472431080583642941203798863856799678365035934004856423075389205,4991224191936686690513721384727187462517016414311380040989321867650546886089822797503354450799231760771161878,40888108580345337368688405583685119692939398466038825295784524739792477264020681254714390420013863344331055800087,40888108580345337368688405583685119692939398466038825295784524739792521865511078234831029031919354852954251304728,3307908781126934531351048036121,18174277067026858492042205942030106,4575717769086439512511479324443,609280296867271324525600754971580500795534230262619633909829329547172606576162577507149936471036129287964,28559851227771186676115851883585309,690804753951376644110190642055399060477343227625648347873066003189059729853381383537053011553745750354862978617155358,74559475514347272773097493258979543128340730447841121580035302875863376286686125860562177140118161245894772629279,285804709201811064169026026941120454432,40888108580345337368688405583685119692939398466038825295784524739793280101739524582879773010591020248784393314081,3228147302994125926073623260422306391412656800588763221538358875141044956259052332587797556202919058534433914274694930210,24957435293892099431298917417690981406863257340236913917168018364412568817533997060003018859295798903813306599222509452762915,3479275619725248328994404160306048305324990244,43055799326620563863951064361914903417918566588159071020004610263949561442888418583733494776855594265710312607473488514621221,41657524977319447509379147341180510025884494831398,157130338433506683903088477199329891199830707314471,5376638963953921841557064412023561016297303366548406903650224602462256240908882906678069747071534692364806539624495292200,1676260545033900396875156731832351840745925584327810858,1341043953006007098719740008198173119256661470361362219,13731926387110321368124134350590634615138937980970755170092,1073202298224606844739908900690357206509392876382919058601578036086812240772815785605270236320862175199355032028143916493771799439297074660745009,5120215518397971807012783365938,1604522732972379404910312231926406063919266147078840115,566288350998260233578997824551878238838580,195846304571209691234776208689040940844425784270645,21294430418506025786934206514259845258726553107556761010806582,539746387423667312336533672536162762918607707192265370283100184375,546330414350060317990332125799216692402529003939438540164006256440,34014232583082358616608751840467900200392389016911309017167114818950373177,24214229234568572080412620611813809844605791521799433296347735552437212052137883972829686676691278657543217677322784407987605100271083322,20874864245318820034498167641582851886481547067,1269252068551100783196661989536552886299556817265598268,790699620983673465580753579697624487323387515538626246236728446725239748141725898686354885840922027859774,552897732264013888652940382085815058560971836516425138719838812482937347517995907911048485751147895119296028813139778,1344008603278349564769283295119319891658772139160477514,60127369418428579171559048039868110809571351836584748059852680894519640565872163042364909367934273977093736996684,1921986594145951935965295767297415696195410,4639083176026268435962964526531163690268467030,552897732263995968234345894282184995288193874323539147610640596086963643046342916010998908261299785132467908067303274,40891873363220765341768491141439339,34401432955731096933360189470580588,36429673882246341224712476596772718,67492398958007320174220451732036592803678292246942570898899403023918082312125433109977267129794520621326327193558,8238818232178627950954645836805209737137422939879167921836581924169600877390770879845447826683567176392220644,8337787506284908529897628909186736969838227708475105976293,27259644117623083693209576842637727959960772308226361908506824645618471980134861742071,150115067315372328371579643478005743945692776986400491673661093629269035273718418596187657924950204415]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3255695318501544652677062063374594880799071754576484153316503698511229086550242127286561611632118744842180298556046068615598247083119510327119671955868425664525440968704199570110341303904514937411143675034886430444384352091661844585254711274332939609914120068190475901066533164808547417558222032537452908244075289293745724151300923273746595545472433556588745450601487134201386242595063619485179451408390960394072662842455068582180296149548500524651426005976101661086094925423056270178261084762342163720587483218988882781456398651839563748853467449105481751332489458628271321304793691939351119741137987752209262133717906313494617034795054134316052907777062803139658072775948845934789946126064395679231793920626913336880791518508908864704458965827647527459496906055433994622753897011373844654211773343031843204476543283241668706055180203622331736551498188357017808453709922468886517107591124221875647051857284196481812306076692592916397403674837826841751137639919096216579817621910727544902953662204103326768226511660770490036157081659139810381259735084645097302765352241952522603993823185406171382830182222787000093654700983011862975346040394815849358136941200062857105414954513753111753996462413601484297823417418831623426266267329002416082513790409183448015870422665206693584989852431989601221522065364609962864369509178138327306537501248360721608716962370467089339560865714375483830852045346157777736083957785202367297543280459543784074340463915581436981634022714705289747917199468976846980860480040163801309709848689036567960719588526674922547375611155266900004008066299038647713165479537521542607821614558041101995314987907392087988562796941091934254634105375014092829960633927787125591731839835042909510152818974311590276250777368671785610081901199035459187029243214891876821837086065857781723732814195696616695812988980119600357078308990363221669548783451070014247414363197375998673562509695840645044971628533106998980034322137619082014886720771968031212355036638065542279414521950666753768448696788278904198575873224504198874066610474167653461178223012753283955126359114198925769501966276455467792855691858317265197192678109746639981813311678724886493440732904452264376774858990942092948679768243562667331721057597383894426878415839714151016580377249687300813267655784326035191552190476261067134182675370189694658395173875548419961331970933060116801552228170908687315823613905419171885655455419868397052957044008727552583908534087071381173755219619101716136134338660006477668445150910472867456080825473956066107755329003550567697559145059984169533688703549763190114373948898008276657894696636794918272887651446009573636887924199009506371542207777290986615948863063758553626447750177389222514231342307800877154716483246900562042644419725195433905977355962222333562977014693675081616301660361875374171987415357835360568555223938035816518009241512446324865300695864709728324748986146276096902014159936471912766140097204146240707543788480789845840438153765021644332165344403875462847630864716278983626705121716803866524075560458332585852813921851245011860620432166540307224719388471407522764441545461250653442418937845)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3288119874385482509203531800642,218668147472155055475162881373266616389,921533980370618863970041583790121596361860243353463496218886283385,9991561480133093473755491620006043194575593603,6052929320941506004242513748832642490164572665713279790851678875525272,90194890832648173799930191148880208058688749125212738378899619,122767958524504720433870628278543707035048996438477461547046028172695065126435641474554413103001477583,552897732263995966867213940583372423400931265568708937255653481041682323591175465029999248999547418345824707948945899,620649090010528005008176389893835016147152751933696426398308935197882561759373457470070498353531500832047803064754687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 72626560089720609252015956991905164156716596543557917061471950465184583582586274522769217383452264099120717107399903176719285610671905549477518849780802857393446465875426637590639178080743334529185918641046862007924970245041647321219489435601565848653794731745211495826540991371298184754000563827014373677493807758253041813410147146261864807611011151165911766005772734925123412827561522295387293725562181631035213742467142985100109645435852977049164086048213862339206793434185246989465596800757172706978200246009014719361267863350589868596417349076387736421957731525441623683143911540999093634378829746545638957140155443972782758223377540869808703557474190403293134889270904867604322441493709586633803236487552008377711822117740930335538498863076624099564349317805880995379840758316924168818004242095344554529801431269521477736107388842445030654279763669418210524366867173191410743787417158533910836750302802580522977912675015245982833531209809165137188829516634011992406460781020520970752961030513874044263070479631941172555788958919075933347793540562839535029001985848719382356451684987698618237598518366843123678241788893980193437068311004387186966782702994080164502058024362869017876178250403780997137091052796145654159535203609765814139039804238287574184917058541501591163118357528496943513677174639272484874685338304059690831638495396847544730875731322767015342708386689393088559337790195352564745000853766038931298051261224719012574779307724400555044240707245339128485300567588407338708301371150228737265755096447385160104899689131491218188419876294160369436326031262239434919138443399279335919153733152133027466247933113235931329915050403731568025880462221800543921878776981488331554890919886639564450888450146159755236630399796632719213021306764361535410124456864459049773719063039508366204905127516152619376846812691442294775721191920735306487272372396789777690121995473463570880500812070026320344572231770515851940143558749626118665948870797710359702006434694869834588606649785835856109586397931088860465228037201869383698667004904463458206062453195006795691195635090573616947399504895222403896710152913445358422078107654745749628677276936873224693149940906929694258458394197872608457019871752554389581405772900325971887865154818929819996693207123275433328497318427444652871675219016327573769791839464094988577719688027879863388439703993153713942915407514083903795530969729344311067249141970510698994678593625012029450512606501220917810218132735371887549761833002308889700704023203921021203218844682073488827727289835170558705026914710305675445132959560412430247153046377696282738525475227091681214969991462865459469992989378862317714005217741716897499796305001447228930155715063259306912042553752408892939106501672158679033353249406713893)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1921983935365441807634401953642822892626529,1005715116232742669794268186857830048031121378824007364993401062790719967682550326323611858269253666972317,66264740116171313423006,122767958524504720433870628278543707035048996438477461547046028176019920007590986340259807330373313308,66264181898541711237917,122767958524504720433870628279427305815319650985736864359086572451670429764040088340316562125775545302,67492417314957961594169141966862826216107448148187719042673641796684225215663844163994989199930898919989159502845,506646052148728201253754152335437438484520449868064633707859362537186156749823]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25347515355765106483260651950525204586929501640667189297091578841990613302853245631108310096019582436308595493797027848313581236737990774394253777629537453508150019595509090865370373804404013052428776492858953298533898524792077730966118394260376866589524505391070510446966817800559796439906746660249824473300287783377312371700537359907295181636415642645921414742906004273457496148005164703607828755795533940680081587630134234431823150686645915106887329610310216614192069584528574425584321127058103199353668920137305243076568348882611233316349277285535370472437459263466739755377603969310705817915794944627724619058103472258329872297306442015967078892966593564517741234890886914019757788242683499613633303609222059770167952907230307903431430993264998013398227690704205991692600733281547725682011696418171641897809282513833647910227435788735764000884423134457468154573858122465026410613280025797108682441203803878891692313439621950750203048249939612954838667447057184468436953547402382001897718373090349440338135174907727599281407373886038628626050215435092330240994625434438046524959509148878953176407428312136184613268362736341427758675095457795796940645388124472330894374487567026958525468492549505928754797288943608162948461105617096218046194533540892145116588906623986616092726164384318378262409080528838038457848003676149357886431055139557889922998632495172383838582394434063621897260161656459467588903147574393871695332440162866082561598730588819731577936020142707749817924714641335806243095053428348421907892825007295524189093707580132874348357194662639153803277010720458414887734596289667017151795383119480713722814593916746680275937402111377096471718679703019405155629292510686637948242208469713747990536516693194618159964347302917108281855069793495658944798306254260510649955669156424762439068348176140488711802364557725177616767542618498930139290916119201989432020731190790782189242523153881553832700391220404858497103252877598597236658409186223369193230300156306431603418788575954245851934857618872922177444788001532307852255053866848679420973591583692889613845485088913878018607578022700219815909641035914218778175211951600875746293936023070458480086840116086832360460871947231380396373395419041286806700858610121520967869068997405702548024194723831777568214581628827335909667707170322214832759425954919078666978442857806506992247199113310155626518832180566073134012825336439337392386973638681180337733766007296318564523479266903017135250742032126274482025238286758446051130483275459889776228181714086161217029390692668092565411083748795395733197598676172625879240273373203028249181389797455001894957784298747969358990308116749907499218956052870919744783180762107700254925943453488974607493270928935170227129134988119046598837628)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1682412520169760777466297363884065855480987,233962301564951795799655930492403623070,346037199732924951002748898569713891907238228903608463698427284188324448370500342054643656725803018382381347292423330,3495992240590191189818653910179,22717804208451268557986801947681958,204715715824816203021845010916611597482,30830530399283614961624373072930022,395289857858557706718035434776718440369728905709303931886687782142454725911334478734983357824567154200985059849250025,233962301564917944105729211209777718506,388075961733464935182214382,69726994908579253976602891646259878140806298373236465030482662530754252939650813281363589243636655350,4697656369089957537027537524504103635884875436131005749530862689910109396287757584418118175940827797669389607,573444380992426457156681826723501589718724711501197923748456103400506068303916462009808692058678416745768,4697656369089957537027537524518928641810040575276329822205256263612448369011980377882794979743340925548602665,4697656369090224592445528827336784696535945580035199242797018128778919053395182585051462246175129085820380458,571203542291081248576330925429581133510338314366008116280746845691346058540697490720179171290391605519659,4697656369089957537027537524467047453451842753997132794383121418274222690179487002974772074271170410720634156,571203542558136666567633758111546410277648751336248030756566088781106837720898440970807667966741577835821,4679299420636255572522055746479438205176287921764601457571198889757887402837321535193025964937720349671400750,573444380992426457156681826721691344472917708106519236502851186948633571833823835661028223905066546996527,522115065303202434495007497139118123504701540754928686071354525750262657294590026601198185485424278653682423680836912,4697656369090224592445528827336782887394979188518294770099333461826791253290889927972375314532979349758518577,571203542558136666567633758108832533186149153006008085795424965940795822455297490251132880841556113859890,573444380992426457156681826715358743682948988036950220758666943949054129764660219017669477116651415643443,9101173711791161894738304946420550380858047532674953726946675347958103064723256603696019995131248203993818420,571203542558136666567633758116974827028297239890851514415411113056172303558561670767266537819437990520117,4277166614963834361303520177937695055431603327658233788992068816332321167013907858849471450221336976083490813946175268150,9101173711790894859692167258535743596945753940387943510029783413192995187505322751018218450600131884264564023,1110983119115099470177266511051725519420586951979271529117338103096011281606380343248287313204615433004344,571203542291081248576330925429581023082396765716987517324653049258938819322953935993994288690004024730937,69726994908579253976602896169609273776460814448955568453977101902852811702633643523585627535125357882,74560025954015110123204861864691382856701239239701584268006698987431084885638566090702097278778494379194077783355,69726994908579253976602889837008483807740744879939824269734102323410742539017000164838839119994004796,69726994941178792305619355238115425237957915014535854097892633368062454334414288082823845098264044861,573444380992426457156681826720786829203692723978793187138564609100937139296367073480654844130392306459966,571203542558136671541048477157706555465232836905940020427608243263585686375285911568165754247119565333823,3046561925524084734128402772998391987695484126729756892002441227650807652726399407770932222481882498701018578260437607744,960866084049920204516600026977255465745744404728161608,101244968406849490402339717299028950456121632667778547082962264,1747791265703917551652765534485807603230041,233962301564951795799511799911164978557,612010661894228629985767195490264769386810755189013379873829919327285406595453664441497847240597710297465191183525375]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 114208692071141592011424913638787194676499766209471507464912351305270653958397709224926161127902735405389143582472756609571345265993819982783271410217896847369197027422775568213104111062709781897285020692387479777236724487483302031407587555351467390896138085953322517077559112900394650705870397072893193046943288034328687203313590781061723261761517050138058326705908809903223762553866401652698239522790464141596614235686262309857010364216007319679527124190162596474635382598731564124088927282003916735185344478071243982440295456604715107312116014472743381573949665309133118774683280895371483447119692015298188953693089785234693144180002919446603170256998442620765976752185243769164182930056585208207524312638546683473454838315185787255286531362594856403388607582328635462814365748520852542025975201631622685686099747879209547759576432541982065312857242136701158198123327905817496465330118675179464897248103746824570500491085775432217586456431898103734262761072536441305789950463132554864731484225902416500607090334022657388252940678137410315761189886534042656936238844188765926709330944935298427040330124596320826236842187618520223963460043617506351998126238791686930881433935826480856221317940683071809347802510677740599765760182894402801744191690588820838504397280120645573187652647673696969757205395115605506909853066803223206991234974726090650010357808736178434683243416937134642238141206493918598647249347532501986754963418471723721429658322834944084283277337468001751404664325557675347684828546859560579770175241441564866557485495450364197403964094501825232513064438048334155224724582073827340893199702199275797905867552955688564922801784104996803230393317159120617698127601628702331074005242275617165182085833485503608434669011018378300944524397233849228304936293310357533864992167873677153388712607778515491857322492765873796259446721330959033833238542826958910343016513884191533465363360123853739290824538142503473573590557165066104866473191672971319890898048710360968004738003067730093382586873774976941751396786630539397468838312533513875440558802562375926487736231916858970410090610503190984734512518517920485069313695929616732288876707644327129977653278837520447172928037294735689685519182673486950582981889036485658921637469271647430490872350602156116998775273273969982358647927011711538593161155469261663801678697112706049331869136606441192421811630899809199920844906301150111207362001437387232680428502012014612374464944998010609983075042589138921043157492089671721727362176841683462175927633479765695705833755621161164455653364131634728837219063937107291091985115314187005672651953399123202127003147744251027270826667146040516253147983952726935266415502294469497411276568968504803552136131093585466000647802371171448158693372146266232845355629599158931591716410465361618909848093277945341444249419700718913933015332996267474857421836296376296614579933949550951111000717437338147713253659922656425376151764629231506800807924)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28559851261621994870869425868547634,38332820835930419923577690327783181370007638175981042726423237793936223709812980691155413760236297828997231912614,4991224191936686690513721384727187462517016414311380040989321867650546886089822787599834136516189561578170024,34401264526974473646414918148335276,4697656369089957537027537524474453623703153493407741939826028593055786150598964218246895851398075964727600819,4697656369089957537027537524504096398547839031341382332079677303857486324134440062073813089612934348267431720,233962301564951795799764034488533231401,107067740180635242908673224671639622118872107758790546955544379,38332820835930419923577690327783181370007969486770573461564507257381504924387314271294820959494252425395241592636,38332820835930419923577690327783181370007638175981042726423237793936625161346820211985040228808449125253958969149,4679299418448537588327354776340720382081050962740548518257386139817078237840248284514958621014540492958967614,4679299418448537588327354776340720382081010519528935879705310460462032238183669628921141441505916124611585855,4679299418448537588327354776340720382081010519528935879705310460462032238183669609114100812939831726225598272,4679299418448537588327354776340720382081010519528935879705310460462032238183669628948949391724243402671368001,4679299418448537588327354776340720382081010519528935879690340664209432872929437260497902804844018926625072962,4679299418448537588327354776340720382081010519528935879705310460462015901971358023582779005105973513775327043,4679299418448537588327354776340720382081010519528935879690336644767654433988103282306910779562839914815006532,38332820835930419923577690327783181370007969486770573461564507257381504924385984637650843970587940139389935527749,4679299418448537588327354776340720382081010519528935879690343952454290612880288543730026917956041220466779974,13143352288480513297263394373542130678319216868595750512455,13045272573865096410328460163804510890567617564775999973192,13167872217134367437310083705708136884124496063152166905673,12971712787903533663440215286232897308621297455512665827146,12873633073288116776505281076495277520869698151692915287883,13069792502518950550375149495970517096372896759332416366412,12677473644057283002635412657020037945366499544053414209357,12775553358672699889570346866757657733118098847873164748622,571203542291081248575116549846279343515748354434684555628089655812677975061708325410678993824332367636303,4679299418448537588327354776340720382081010519528935879705310460417457972370128599686966055718390823485810512,4679299418448537588327354776340720382081010519528935879690340299057047328401325546330414244899690238538000209,27720433127435024881761737076517341799300133485678811402400857150313310034,882035441231727533516329908172532986568568736575078352818911946579,433471974672437468192033225112655108029755192558929636856979895655610008674970163066513718403408480496750241429694292,202655261884350847999843880675814706742670898189213509499620550898389591631701,3950102403325578411201786383516607486764799354331329864243695415653929986570692438,4679299418448537588327354776340720382081010519528935879705310460462026793665798874098685398946112817934214999,13069792502518950550375149495970517097406058551445662312280,202655261884350847999843880675814795945651692149446798813575426005436421220185,334955385490189003724295418541548500524559552233830500034679465235428738000839300740864602746769239554949308760565594,571203542291081248575116549846279343515753291350164614045091081520639433330048998745603738510500846217051,4679299418448537588327354776340720382081050962740548518257386139817078237839680347337915201494156296486758236,4679299418448537588327354776340720382081050962740548518257386139817078237839518038541064646614940798368720733,4679299418448537588327354776340720382081010519528935879690343952454290612880207463611633652790169351569385310,69726994908579253976454656963657146425262250297202704544221519715402880502930224662438964047181358943,571203542291081248575116549846279343515748354434684555626262689508580397080113347623294211431913339594592,69726994908579253976454656963657146425262250297202704544221454382517984276311974442337884508925306721,4679299418448537588327354776340720382081010519528935879705310460417430749116160926687207313511716663815415650,12971712787903533663440215286232897309654459247625911773027,3979745178170331357230220555702778296261134097317641142234398562604588462250239844,59196440544730443184787053852548585585666453766789471679615036279849330533,172635677632756224154206731525731683310522105841361534295991465470716357344504135611119660045566636982328490054635079444048488294,882035441231727533516419100264291529850380877833544900026900260711,368627773940453673860831521021906915461232645382322767016163911528,3019798724120122897570950665248300291039696589237226556417855547615081,24738191147992046874980942465309368880719649231311916532410988726080087914,1660151905356696526378731370081207256863241095795420500115458283217197401712469867,153189156830541247951903083523336928870740332425002142814470163767406376436936956683855724,202655261884390342520190692197332695818919603415281355521766480692888551401325,107067740180635242908673224670990545397473997173055438947723118,571203542291081248575116549846279343515748354434684555626262243537236558091242012171048585669290169050991,482190234780954395898655564394117124849218671183023665068810475543692625160048,4679299418448537588327354776340720382081050962740548518257389794552426137221529524071180983353808780355807089,3019798724120122873625707839175230736224644171526036981154299678664562,4679299418448537588327354776340720382081010519528935879696330994402265726136355206700673624284917670252488564,571203542291081248575116549846279343515748354434684555628089655812673987215422045902076541822801146914677,571203542291081248575116549846279343515748354434684555628089655867117836370228150918907927914621844957046,131006139919995952727039660728803369935228622605336799145700443858253447359962864453768339394636139124200815369625981978222993937621779064695,1140851557655948237646766518112591328126016408178484800619241847388940637834373950912585639800,13045353407695921067345291317728931170713868470543198562169,571203542291081248575116549846279343515748354434684555628089655801785616087949907527118934908066368431994,571203542291081248575116549846279343515748354434684555628089655867123153606759554801769119052616565892987,4679299418448537588327354776340720382081010519528935879705310460462015901971195536517729008314923579009509244,13599964408681284881087400707614728231879562985550228921851216188051767118710393907069,4679299418448537588327354776340720382081010519528935879690336644767654438640969254251180357856565603543918462,4679299418448537588327354776340720382081050962740548518257386140709129829170111492586024072626767150239033215,656327998529531474799446339358344850622229414861866077105740307917755888782762726094980811967254499689059708032886656,121680002983631286079115256802581375303995940251521,8141538270703694170221103742613520822629327571922811922306,4679299418448537588327354776340720382081010519528935879705310459971377718231978330404622348664737458039138180,281816538773337057115110561193148196741,329669314667792014031366332639757215623,34402938279937059983840900493551496,1529960702877365596240735352364027015702410,69726994908579253976602892551989908642718899627153935682851440746079532849803826769596930388486367119,38332820835930419923577690327783181370007638175981042726545903292105280321969613340431520435936864460860234508176,69726994908579253976454656963657146425262250297202704544444538069716532760007390277110696382050707346,44997404164303305083321460570770432514618328326669479685760915,69726994908579253976602886218505573813621509812158378020598070926923446322871581626232955157801445268,38332820835930419923577690327783181370007638175981042726545903295393703602010024096901078965571052832900803307415,21073691117279812518826307206141160169312733882760308101335800248321894722886867657106834525394019636911438777892876675295132,69726994941178792305619355237894569354860616973337941910299768553584018847304835713058644323102467997,13384332785132647569291454690171924422282056609412903580061195059080465511697352071446368884991922,4679299418448537588327354776340720382081010519528935879705310460462032239513222172970276683985632938223052724,898212016649538169015141483506355772287130860347116279704059146850343198388303449982257442394612789520336,898234163130514454689260475632706784243446994278360070563014386770416585410208852540676696008300876113904,7358152840393016680574525831569299299855470692633684278455350074165298111741840183068074382857709841157302269,59181496970905658861567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 87166670177723690882699769188200179605628688397589509998693592318632333961489776973802745237553547082724406238645530451438717038981967331310634315447633516591755509988046913512152462198927475845453949287829531773506658866793742295096195493873083243398048173860873323562432446131250352019906561366298570535208171805493697567520891064906903056881152013201738759814343375019909366279109126241817896935008972111979298283547421742382095788785877953353088320643530218701587747672169282961405224067400195788676655203979699558411583369458459600771580728414315930164329871615959518042475996699142347020761881547315434138431588621080187897860837850309395836789494775511881064029143524217619722882454742186493406561552862747845506802822701112452617474031912553532896688161517434592546611150465104340906466522577934229918575730097239121463929063191375235634106973209455175812394164661440134734057986056609012086242239937573745561710276228367919414000559047659985779897971492511926390122478664260713059329028398724863955567707635663204067899649349819293613841920719938126723812755020555579028168015341024300836215010942280075713299876748592973339247673718318048654402841161603678507655446936403069123892486552719989275791062336750798330525722760443797132638297309425934040524754026404003484717363603060942334639190835352145217564735432662176531774637680960268427134400040145381308620798964095036844084455578143090244318991329668248798454329607064176328676085635373670037631545163137860297638540015616568563253807075036670318473067031821284606204256403091822348640480513191326403421147483845676084595643478648658190945514286600544172042483234106554076273922323716752491735023319375950831098879455183065063932617584822170189095484863051970609550621949610801130195296870482860351671000875946109897932742228221194675109876447111132102508700780833532172351012328922394965179699012897744860365585309848437840140430068034433267660578860270512018902476570982357750849847729752388953582052894687511442498454860661121163933479020697893958778193493109010758515519804913867406231749477853863263349050494979445430967873000479039812466536919002625047599767629224214938594587868570786430386793323345019548115987020121944360169968390892116041851595276948262889251214364150835512863792495079257800117800341400886251498849330078217898386168170037890502131458871854426077993539067822322188849108087152691027085869301787680493289727573299662063046631950061352589568564176858199136075439745340213753388447111105041426073787449937082032437437328046113372233874627221256090873917818414747664194591872887239671402931854670770221174918685530161035290308653153620941143090627038247496215218624154479889928496177804333462279169252325749923480414759352465483149899687685387322824199009347744892922312244071005475836164581533669375602039730646299140309809047687272784861867858092471394628503057509224919486901084554753606425420587550233871663871455898999544192643724575781533302026920975226060966326012184411873897258942166408247954917296260722280492107158480540262686030669498212706994613679913881817322365893269779081615167095255364995747198412746348317821353667447397435079042695233798731852505258485356457834543702481049107371960233721278892340)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4679299418448537588327354776340720382081050962740548518257386140709129829170111492584815146807152521064327346,43162770219930351466335282869774531,101244649692680533718022345401472035247305167434098559728920783,29207858387112193772855639057639654,1272184572344652358050201949282953911471453354845808871,4679299418448537588327354776340720382081010519528935879690340298834034431898148560092601019613403316800825577,38332820835932060461953454030610876032459554316041847699049330827771241733522056006600389772066297246754166384874,38332820835930419923577690327783181370007638175981042726423297658505548700719312407779396234794781448716440152305,571203542291081248575116549846279343515753291350164614045091081520639433330039095225289455468301653223666,571203542558136666567633758103404558093346965713185718371621097221320052141334190514332396428202803833075,368627773940444686356334337783787435446190740025724768150360271092,38332820835930419923577690327783181381768434833760145506332732291704064540463367328574075439964640654188410415353,4679299418448537588344762061082908753878584531759570613287555668873965683448432339540324559569402325306026234,4679299418448537588344762061082908753878584535051383196952097248321675029609303930807057392333453448420894972,4679299418448537588327354776340720383516654642792986512003507359827156315974288626934274738258334805122984189,314022468287942000013948439165199821783102571937636702014859237579690338676205221609641403181255592222238703381227774,4679299418448537588328847535296243393462160369483740973934771716652755929880647007670677283926058805540006143,571203542291081248575116549846279343690997881200315736328553144602707721279855142994079231598266828302592,38332820835930419923720290804391188511773364551580851150157540350251684473088863811627138045656701069264536316161,38332820835930419923720290804391188511773364551580851150157540350251684473088863811627147717063257986296323352834,4679299418448537588327354776340720383516654642792986512003507359782554825577470898318256131809761951131740419,571203542291081248575116549846279343690997881200315736328553144504706399606614961996313061615718390409476,9101173711791161894738304946420534097595377207096844206088743773582150216831387583113909640852113376302704901,571203542291081248575116549846279343690997881200315736328553144504706399606614961997050967422859638581510,4679299418448537588327354776340720382081010519528935879690337375696922611853212080583389438587981725767411975,69726994908579253976454656963657146446655014794960417032294085021217615158800363551258301158993799432,69726994908579253976454656963657146446655014794960417032294085034510219882791189892264783204730382601,8511596058176178463922687617633929009601442235712941532262461550441603433491236347188014087252234,15991866165974519131073395035080758549730223629025639830561652117815495454404109845514426052383102405754488266297657219321566714474375435,4679299418448537588327354776340720383516654642792986512003507360585392544420799063700846708966666404469254412,571203542291081248575116549846279343690997881200315736328553144493814703137464042841906453750403788024077,4679299418448537588344762061082908753878584531759369746032023295089522938186889694215009284195179476201613582,571203542291081248575116549846279343690997881200315736328553144602707721279845239473764948556067635308815,40891873363218994148024453462403346,314022468287942000015116622269573041284323759990812877458330442870209531726593786665516208536912964544817688014334227,8511596058176178463952541701271069528459836024078497515294235669351819776801484175876853822761362,571203542291081248575116549846279343515748354434684555628089655758224819120084826888631652103105152133523,571203542291081248575116549846279343515748354434684555628089655818117175533613012180181984444447222507925,2024940592534171190047308788043585841890024068624012902981561298828480849308765224013781903766,1434184738247914121818731605670144151034747951941302866648125294702410430253903457813973281175,32602072499571354478429966792317159802971210525226116805111477431246025727794458241432,38332820835930419923577690327783181381768434833760145506332732291704064540462702714576182982028188761653118085530,38332820835930419923589919009571821755599933293172059517368579654682456003879924533537555290327412966886721300891,314022468287942000013948439165199821879447018158163111987877742984523337720788621155858317140040445941533195435616668,40323955940015349806644226378115487,15745153735369466129841727775697792530827553186,38332820835930419923577690327783181370007638175981042726423270721203763319798809485425124955620624226583199197603,571203542291081248575116549846279343515748354434684555626262243537236558091242012173114657049738504939941,40323955981118827727593615576738216,16588313334039930388867554364716050863300132200735779711638572922920815062061059542631416254802345,74707121772288535850296946568493511982051574432271296833871011213233149989035612844152822902509203291518875576778,186104251986525289781412555755427703243,4277166614963834361303520011051470240685688144993202567008462861686995956539126418064113687733559329493622514252398045645,74707121772288535850296946568493511982051574432271296833871011213233149989035612844033970986593380105146779937258,54887823188146430037122652771712018954212620513566636347175173360520899061,612015471691081200154530909028352942952987554045571924853026830745658061380330450213040501027628577616415221172251133,760309488750449346810066801507112875716130603616359371444076358143]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 43345082934782183059718186254978806753825601497527420036681224017388502397789796130382429240040252640592941202084005678743084217422602206960085648468068228186343177978769970324291839051460525891002685252947375036692338647541187679768895780091267708975152206793295754018172605274193339795535716362709174808321132819403033369456086150001198883771738849869918723854769450965175342063036008810979996690602320852702376601691813548244438208820907908670142637590457420313529306951325299878610703140328749113460848976121822876666743085237002278544451174903413691196115289787411164439816031210631328484216062635256269368349474154951993634369951263764718889104007104811590674659908748203801983886788116453806995181548473353835187828361866892588297293482691487906293478752955820348456341499659227795386299222538226264645532576669946177908434781515727310800370366254714081800979469951773699161310406424164318038581520166757112947834737091964446964253322457936817452512444825127586330754255327391647627418078140891550846355746025838174220882678392500309837008523567666636679922246588281015755917499906885188283105885091425862302520832234830368907912002573462612533903681486750413615821400379453646577352122838019154919402892231358077368771908038004355245292547023646024368530315811477506311012689515003551481507196526846919841163352981047713348862255395166177724240047026466450984876599954694018787095692469037395041753321479999151550376388160300704450457694709085613517802305330083713659180673711912146027882349957471481292386915063658416211652537709857428328208622070445851717878599681810265627223759402891020197917986370995514404003242263202835971563222454346028457867251010697469693973603190013784379063974597307505507080875983317478121796386397358755497867192142507483614739460075915034571924342178585022832947253615579647836831291205419774474094296910772705419241303958424677078556449700752985743247353998148628347970699174000584920888870800958093035508624368177051191770746639272924551854978500335539690908241395834571133511960417523554078695281173627138344068207903606412999113010415429590592388315563316716476330281926883212470282884715703696216981996899119597582212228881435639974540534848262440816587451725330413462215430490888653169470323280395941440454587580024791037442961905991741179410361002659069396177770003010947813110137927564541046904616069638537370915464997672396456347418968925895684324006724685316177650486973182287721899259764055957731396882600060315875889697392432014265847476374588832849588047607015897087267133088769461658671248410945680739821279019682059686514515893469024401463198538402676502064883467899872728642484297708119174168167534231905290213628908378863330375192795993357681249204027398663861427584428148819509148387378135204252368471132436802377330402271770589387338139095997930642094147213384386088459168280696792094459700766444291402061455465417674647787351282832796380642732924974957669507984584392575274638426783226594312614981587965670720600594942578140804316162465480)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [670522341766759425536613427380784673520572022550276687,4679299418448537588327354776340720382081010519528935879702317304618124029056065091336121647812352632032438941,74707121772288536017183160939572871966933160777346355165254663351362679301868600169420566914205697634133252090714,1113222863857277271901025268099480463372883074978568836986657509336430040011922039204105872459814725069668,1113222863857277274885147189723986435248984271490868111179013103233171265759345215925927692242401733225324,4679299418448537588337302941119125930403969326748171072785643825636174077029663343658664040194837536892365763,9119521700719082466831191513479199270478089437905280256938719533719946243686174618914362699199734009028520925,612000741558605607471358942226083043109606058009155632339563617718403114005655400663311591601428695827015268034522111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 627792121860545713350554839182403057989351954094316402595807268404208261810519385867307597452440115565869099017456927659783076759434465836100572660561336905330798898446731740744213467910476276598548076095903765666789019820610954361978402890854839944715365991158201185510371157639889597831558178558667876175090707794999626460461896182875696203295386452970149058851535218957185598041446126330159872765227715886806921234768878224421873846808935236259637290115232917949874494117564016858970735789436165945300259416054932989844170884536713469928616751163788004477975584079695792326535363195856606844663933086277409637608857595285414003097277638482584631226354234747627184350287728338187617378602735408182575146612343355066471902787351724643353721493519562506622286219903887567787830991988304137574456876181132901857258554032634362216903544292918264825516389363872959720251997705431373685539563566334074145242337172542227177016045537193210251461496235322270478746113676922846908112913852893800235884780153479201478441027853473855186225129658032273513428231671167088163621022152641855697625638146897865801636149255150514342408275891627023848511131800864151720085034376966890229850773152614339850753926735680119970889741352207461568959207236942160502669387021207632952704523943880333411601232210490465178172842500414682933066660708833445392821581018881297335970256121193961289544304293026886854316428954711524225728631960712202609539188327965425931835681824226221202945928507622736015176206567168722865944654913948605001284665305312702486224947382525135074845497031489956127718138351438458954733411737522175339875331938570967702659511570734098488458596577721128243420756855339306737924916268632986600548229037974148599097477645476948357515022362438454844745189640088759912089407879031996895592599460006919439290772130558423600403651382525182269585946136713500497342186076411446410041874487108346933857024121835415305138273843939378808892750685225075209143645059431551423575818693668581752644430795929676428827618318632857510190801461148676171408519933049098236632615813702296215815219723334522041500318537768087925055165550354302603674088528368349594188667594721595650626621666106331697467249215776049135773756609345355291127069640209732619480901300666090394224099995886243535252776656026232037217724931163821693737974530816061316442777977939556403920990990290628061885790243741972382094361527253412638661972680840172528485994210550227811698631429572786153147496229824207532260855440102952029269872045349688199860551741643030504791629719521211963357930316149717956027539977464031123808083404743507946255122014040808810220453157493693565433848332800599987474268464853865964096673731509723018298967267728081827784461462763223658352148028977453407052146063249638709204558957806488017624094952808762154421533)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2024940593141358971299314849783478099876234545037583341672577816261449597212676614392134085856,150928811565338316725997462907661785489227678512928859410240124937305338792689824286033436874354306273,2057533168155522967427603946026310685349138986075770248432211334197854254930439223649509682566,571203542558136669054432295121436999993989687094043736056470059082313805942191753532101805954720291990920,69726994941178792305619367901770852234036964960343189151138056707813502429014872968526129880734215587,35038538817944593276016742487835867023300037553664492442184411797497623525777485828330568915532965881732607717951225993473460,69726994941178792305619355237011091902578090507266703825898135256408929624578181152852879015235661245,4679299420636255572522055685659862250927580859001279071992991993713442450045813026121500538209921700389301759]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 614946469892353413048512513676060058419243933280982942396340656215736364508720379371426299232061157740172592639696162277963990995560385442039863888686547630699853686328736050535412487086535008632412940001110879838233690566801524840496728470043850674742922680090857316023802012561567762914086298929064617077628900041203359946571162683302260615938233722359173168108597667924400978174870637238120918993848915904399559263164357770184352970316612954288831270492518707330960560991189298163101505354863045636105610434418102302321161451638408285802222959715912551055125082232782625017166206652532137765150819225312598125848190778620627025300826430325858504714252626281351288577995814374203727595542896661222975413092298951469582631066999006138526977339405695805129289551938566683364056363439311039783738786405134703404247033859387374453159909879067258539793649209869202989076449410651066904464308659721559773553644833631546374303590558696857548019632354202838376989936630672225027804783276164660890861834119532275638524614244860370538134238802170183435414581518480198204973619313789876559095989967277620952494885867629948766930470351211282160670506663809824821578578018101643483748460496245471010254552652643029985395238494806043173178363691324934337930022587219636783815094643822567793367459050104616163341903347503044443136861136722088006224882856018572076345083090236115163197860592156916773712638145537493071833961468969354832581147397863100074443243333210253343235088491693386756670541381122262523377773839183190990654732358999045711519708781522915384037108846096645683702949799271292218393527467170111643357303964897621405581555126096013072675099308512449331012888942399583598528240037467277501458907841601447181829058462948905756259333243289397992099234515187076526707128069258836648498015478422147664626615927562835396504688129235292534665540248265538789835868101805624793376423702274880418814963079446412838050414159873472739847137506541003401905775495431272520908165657943096752660321238923097128115882472484876014866355086168837103888667150302805432272313876147436531192786214995311270358379881870684936385541953659954051806807897663024749257004734750375189477250259230964096326755187467057881426161136487964324690206476496616191738559257720106100702671404475750206361032242506673219002331780619761443803666514998221275429534561557011072854390782013116204698576496171980581602277389277892463944477702611496381152626612477175669726301154205458832143353421341564136848685101023971488083596143383271947333677442957138455216222204742915690925806079344231985072073811604871711989363574577275843845808684905111591286054362096220547413282285783178525927988192159327062055676882342701510746177989562449631559366031018426276617490045789901809036909981600472862518217393026543465206037791376790)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [314022468287942000015250145903749389182430124938340796095660189386297355729790792131787081392248159693213318686813720,15254874970239937880381761208499426188149436044,8141538270703694170221103742613520823367197334871193988859,571203542558136666567633617298414352289426082373211067177261574444200599688251004249718713755446949293846,173312929573678061142196566451567876357115652893225054443719363162056629065357526635283694248948660673517761746942441785395359532,571203542558136666567633609884101144393644698916587987890896015951612328849896070452028026980266363957087,4679299420636255572522054532170556574872737373524688796802220162675608197938348856752782414125490517923966920,13087510226787820297810272173161559478638094546358636990463923360856898968009974658072241836852145540132310427407805472357830508281833133500163796983,24350805417990888009879538594422273903410824898845974085085610787736799697078542735286266632654916394105499269706475165593658655512834047]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 888711617745329132319353517671464283532004452564007188334115778262063985971156827733961556483001754381378863258614891007843300475472873698040933144112290420502945465855248692445028031138708736951495723764992476561513389102290033268875768990068939146066366444702551728400302009681621751469167256767014935373934589947083302529671432049978851589438200674961354988295856224286142097161556458722715907704023629899480548355025409046242630672588092319980298884297073700288583693901624955576729963510852342017578280368238017877769605682249227428805520967476643570999140740584416986859229556709967906619625165735601780052543293260892441184391757427619976175466913000314818706858687895258385143132880848126384954916893601168261083333342844146216959704579731132523968904797742004152930050989406969704591352129714274991858699304668701215292805805250500876203544233374696672529881074494480747553055786251835864600570280538910864570776389311824126830622883529568240438893339738253054375546591949278064523446826377086468023354463979278913291544894356631407853355344964150355835374284892390858284616731179424336177684721988559121311763791448959293680315377467255702558178215570402674393328083559028767068070083704683317466723113206798178057510172399198001995665385000711134930418306647228690690635256707198756072138308612074583443454828698337606895494614164622920414165783997272188392726916584148938151931429253612615887533085471943563928805317551985257917663267924462101092810556490371864267652725793149848176731510797564425958660765279799509520273059977472331067527076579282403764451134936309626612519134712164984550344356382080258688764746806408420670302402684102242157816847599086928061507789210425612923393142091875177130251904724634343408608368579291914201382251061080688996004295671931997111877222736991933185476392330943407837038358192052580642761895134081535444049795609416080025372322083136546331561245626063229652644767547838513468815808603633466858818597405458194512084757729909682240936175018004487166823054322863772750630125700465564869151253406246539016441361440067092662400513370696380338201098553983429393452162978670992154881263843311161726228524827054077736910138499290071504997877054061780456492866654012327582331499465292550557663497065703657221975082970087402792785572921210896420305320976491531648353333958318755276419468573807227317266413567570266101182836651575910981565332185313289801168469005677834840153362704909654098184428325334105853235809983050440732522402740565433598482907656636824032506471806567078263593922603461187100475703235964702849315599200881355689065463816128484914001154673204551719423245799618560662580133289612794943478836661719815606992424033604359352893138941600879605746968171433789484860670771066146611949016998345947330883537702436517620)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [233962301257902770176578692055728697448,993840120935509542262750361063309478922276371788771707,1852368119002003331602797647629112798623334954876728813926387798427015866686184280692217594936463513891859618188562657876287238025647,18173989835920129835635436270301621,8511596062155614295119547991217689877653788014003455458445787667506918851213788200991039124779475,4679299420636255572522055017874844860547189633071852709594725193473117035714689732480523449770512370735624660,13599964408681284881087400707614728231879562985548899612725792857572181615861108421078,15577653234929713199536579652268506,96248377746412842200352900305264592694780004252030762005227714773588235033923841502492637007366435292,573444380992426462627723346448557190069959830269276841324205692497879208365856599048118789648220810228189,4697656369089957581848299250616480613368078236297589128422540527776576206282821424102347514166736972492681694,573444380992426461632773309367110000022121505344611708923058263318816722796171788168727300442931477983711,573444380992426459643480363727963431400592512757328348521233660129425853034315880596089312392797975851488,4697656369090224592446523656164566132156352013286702423597998570766197454906117060577429408042732411057975777,4697656369089957581848299250616480615245353242624622478604794122315927129349523064532692657170943561366090210,69726994908581740775139889777157472250785350885359806943509017970513501020514339372076541898303582691,571203542558136666567633861853116514607330077104707097991258894840244512279864692076022111134652053959140,7890206442548137081189800210668259687572407155878292274454387112641592400435661390436274052396670148333908453,573444380992426461135450072958228315022978317383638484804508581890706700390281955360914024083344752488934,571203542291117916717756756709159379428249558979541484740404339569332797487745390495646522635032784384487,571203542291101620429946088243829911545389104379700339949726989050115221518965348186280428183162814837224,571203542291117919204555189948532063536711098872722448298058862211702623048746579757311506261419946521065,571203542558136671044028805022453830230521402894670783107434507586632832207267212233711163372286209274346,546332624233171130998039108121813316994567029493181209787223880171,7890206442548137081189800210668259687241123331232345212657518831252295178718008159772095497748868985591542254,69726994908579253976506543581315626306703395683642043784581300256037741598112687080862962845449564657,2572472060214820864119734408022560470333642815861055133074430912842265863805584201970173959093310940262868267069876580851,11585384211805305742202707155913368953475158013783742558645863165345323688251278057101742279521771433342497191986604072278487875683725823]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 51274669394013820033753343760424797767806322275958909516765554028588198928263145124055048925878233782363233569734407314450546578803474191696796948499239072870886204016151653174991242750855793050292341370644803940583929678877264649086560311577665871307144667287787485193800151416507789423569948316685837295604449483499940053213520927844818997908154357047366350570749605252855851894182203665223404864319799903300204467920780418870326283816981810164881090118213741394077782001734715596323335164611173194514308552779536197921528527997286231334310145949279349213249067264163452310239588702964469312411746831140951758388238904187219224135893619633811549233420357814203600111610776370501571345467676812665206965809065164734326400974567443350430504634383893229601793394187806608995932799487904413231573077597124442342877753690231811129565223558335139954291647080501363123426118938560781819380975663537343862520302608613112626125070081457545823115941408066285673341848444565854283389988640035256592417395160386507432583207895852757419411549350014355110446121524443507097181014755981908948506170546509994735790127855008661158764884484539051117724373003223229295419573261807596141089900095007495977080025007682787901780544259490140869981944360389367558248452743434974231790684168059334436612583819743342434574372386789503587645963076587112733503463192805313025719863814064804754817849993900599575703656584670638987187440935609482459495212910370837700049962761267540339034251198660027930076943547380402778416220442524744321100752252186170630209522099503676525635784898824238443649706005084868666574646969847517131528582612426600549647387690587869105966058490975402901985123178231328765547636773038033003923550716873261754160490440664235418505867290384341689887672104550665565752318202826988162930665307018201566222275466375380493062852822157678614383272092617880259853478644640365557936279788231544807232066431395141708275938667002769323516383973777167272144377873642419183735524077657105597421199228389364115591733350802113191076730495816884882951138979298273445625919400338731936858244716817613355261768275927659441265606840413733267468345403035440540431959157873056780242102150863291397815490881835704191452051009937455136933347403007061584045497030443448982266391467704700909189278354974821460069694938153274979394070141965325424697698183780852652410467359473664392604429432720223423648512920015726363202980701937926291902142150578719041019095011159385911942726640364458211245538679978726513283775407175695652152363635358732493352793949481250113350306895692659739348720429419706553034258570644258916738548980089686435444645250263674027469287161904344703233157736239088399807969045557886419340354759557637303794834015036286999793549290118674049145184719447176804036803286129039721498484274363549157460879190554515070382480103251857835341201820330492412566696)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [285804709538534381779718286987096437327,41378641290188386458951187497988688,7890206442548137081189800210668259686578488277133051181008938294682829492579462721485778397548063352139395665,8511596058176178463929021433144739676264423167748607784011540203635442259347663328353448022356608,571203542291081248575116549846279343515748354434684555628089655867117836370228150920973999295070180848262,38483200975584932143329587400312584055342096734011957555192990600320296252708640266074285971483705566211206132359,4679299418448537588327354776340720383516654642792986512003507360585381652724573331413541989625102964810166921,27098259981973174065932104281600654,69726994908579253976454664201214903939744511055671100882032871889985164698702773125392249141608952465,3349169333112247519210034124630571224343120302647336879904276212619075907761937833677692333082307481784749418333427839642,571203542524761869131369389838536746780087470357470691930885358323413214378162674127023554721175962759876,571203542291081248575116549846279343515748354434684555626261886681753248517237802805589531077634487857861,148890899172158333981001919717132219203,4679299418448537588347248495043405499221949937773423319102071076065037527516800960562704867788823432662201312,2572472061417531545072638799829338752291358063056889633461843060309235302740391634637987311051330473468990969580510884853,6369132329543524360497209320948737549698995463523508768495765915986690235385835325785874738644027265919998593165151181243178036340508010876950918143]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 29005125646503044129567666734458626584628780711248132953224885539744621772061213456700207793399948454380411170024316981279882984222512207673970629823722780453120754599643045635205438744075602655752015867960944309970493104161059715990238732206344288759802267910074806661639223939431818050047788268638616922965124718584511161167710750063236567315761887104489556551077871563730089011322431216198629526814350511053658586641201023889759229692655875846893996270573813525887116307379757505064200252606852498861433374957706582723291749366191652665600557725306948856698454814261611262243247139770768753501549038625033055313996693880045560882495635375679724935805052841154320263516219673755772556887206728583259861934052988186131626863372247202415246569642719475587464185754745201198668928264237081628259164993205950176877264782877795984188729866927466244939222157709206472972140473880604677303719470697484714671641017540110049796971122844565014931386905468146561221456264766676555004563944574024762056111460552994183655065579414700843376232232551120016588789783490428839974721290818020266752027540586008246696142753844671271379964686184995002884574063631062393983949205353393479862108903632468327431686351675075828489910497261011022527792461307266924884010474538775352106417718079871191865878853701846669842989002688067285976734821446459424973113306420497525579443200341374858083088453549637556933345560485911886165567599716621100255210125183658137580125969182207428010708052964065476865266833561735447041083492789121257290669253963929005035211351459551125700532489018401686748625812544852733780089173767969286084010405832980276215210241770451577258216971729545136878962410970725809971988103634850351355947037570277469377785684404730661845271964119306760618536530977804895964888378336745995375207010798688761517166211659702540827352293220804285957908874047397732130098617782876199034658184855714220716189967563226432452140777102820225076124654893561633282717544457327450560962477486057016294052316781315855766285943602118455286986488688820087308358125288871742623509662161051142109195301695851238683707797347809722713415493843190007008195650783523060186473523206579580913727535116707001414415808830721025232126334473649466262067340732903437795567200508736911543099817838923595820644038808836538910636283358652604236203738611849318283048768362343563229394578074021124291195638392899822716922721192268625453450460258898874224020990318203201088279209180141518476559841584462717057754797019956279147506923574859962847662071795011290589625486254507490209412860782169846493028992035345315516251009740788384034947271740938442094154067437798500170262748156548796696912894636882675481280189468115711860914714666071100594440932716905526434599661656517202217520644789044751464597646165174082102514738402046646644819516080111109469220399687233537015300074369486054418091363606008437928)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69726994908579253976454656963657146446655014794960417032294085021217615129084966167224908905078436945,4697656369090224592447518302637386613489626132323892450494158771131476878428503239044634016659744554634818678,314022468434757270052756729766839582470760121012736449091107888770347094430833054477890743388712247384870325391045827,285804709538512620672153285104282055947,1039013190695334285146812453324454224486086522001068361762485069370050816097158321509987628303,69726994908579253976595471904855966266043457106683267279853848696404755060600607100283457732920587537,4679299418448537588327354776340720382081010519528935879690343952454290612880288543730026180050234081634530580,46299150691056249125745772360739653366169485037674885770407006771458059675848621416472134383993673729068817822998,26936753379943024444913925890684183,46299150691056249125745772360739653366169485037674885770407006771458059675848620686404428692707848960575623247129,379282642461132792838109367179179240375660421428632664231174223991713078718773636390500736617482856030838995690829082,285804709538534381632108305600401061147,408834147108428652247318618729317776409072302569254990222689967360727039521715481115185628478812127264705020612949276,49907484550571750253481541358807462509896052785170493660367913948588452743465215074084599930351354817004435518749,1719263723192705024304549955485770046211244073599845829635520727020309271885668308281329540391103840090272963106067477733784319800606,208512837799811365933161312576746318020554785848007026031391011292491040077184662976049140965998376608276723367635569866417747231,13599964408683935380863865630161893071686615909520019476182812100575779903232895202671,6369132326565756945232838915794013642434973266706398632735473609767464087106311195444483004556667826791998817386449495094373268131269139797406496214,8511596058176178463940781567207904602362129595913552649652887936453046370669849706116488770991584,571203542291081248576270113267034473083011653870984076110828513991799437113946507251780279870816784594402,38332820835930419923655104658502012137439489790042943909887239672797765540563035041852115745448587601285677692388,172635677632756224154555372433410954404681874176495944485617554032744317263150128116587748872923317840274619920049979532920337898,202655261884390342118431595353051196666380067199867498148753994425999445571053,172635677632756224154206731525731683310522105841361534295439298788216301375078517928108180473082181946194116180085969152479704564,6369132329543524421497974347116635904262170431159750869336683327655446655415699682162972240233193504984904697709730911867414088456855899965667522047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1708418972759997972013512669135900123092777477310452583706928525919465246079548314853605276667162145943266603464880047659156976953105304190330342448206460200007466261937834474436181161512124883159681852360769838375600545334728162517075193062984177233966266185205132180612285167833758343399796691575984485409584017022475587929811969455586823271168044135897115327580218171392437734538049364595272284747095857933811264632982026593193862658421443353559112025969025830232983560376217043489937329977820072374784246334994890543208247180494058532107112413267617986070508185229465018024428027169208927092005044175924323491957421574681539135072087702208606339005029399721559123997946078128679708074643097142642191164240163593881341388806605178446161499617254640497440240116849586632312431970839331494082548454327931632874086027055313525529959717780041094287960163956628945354365567912206373510185939213311642442606415094413335513779663553381333516979557267076123963349323894879240505161862607175356818740813411264766492277632534629127053168973297808604740507102942301191530483065066106499075890781692272347049721206265429022045111905735823849557846591312790436231675695470417406075025718082335902855244286103323185314417305058138823483676353832441606693517151687180039444623963245428006479676603420251340051523293859072735734644390261655717528993852222033119309965182314399666401497023483791565180370481295485776518163467104073957362419029537621291537442909981568694157333326285694577194221410718756501525000809374831589204374713868376607399641725654888867965938564181533334463568802051018322194772892811341142428891220507651742662988059420074343618174385172681411284993124901003066914606955772396617974227472117424231955010767183076554046040594854626578175485856749585125780102945474590185976755069877595712512450325206761043875991022647836035133150210531282111581842520096635641221129671773080472853121742732938889190132651203706098949517892345226075621872346825462064623792225709371410246229584164139075621038927908331262064474225509911482501301589759723024860383979602385793313019632981705248660600698481368429315666966220977544420757833875782654461905129015182823835881872038791711316175441767168932439006108951064375307947299049394094235683691317225939179548687750173702657410382718677484913087190446052256135366766274392936203016169378935846054003811253524133974438964163916619481971276816434295938027486688212017591014863989929189847673967932129217480821599464196354135624843650819887482857781326741579247640545466116282017474109348259659404297754312881169458089178015073175063554338435534156051197447514048818458152947838741950623579336984516811132893856879215492543243149548596376921108765544843283812514827374381403211958885521596000082168159092996256025018945461364417477584183788961668641416710535358095236478384206382137259674111583375895703294329924400735618937969668656802711159055808238792)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1039013190695334285146812453324454224486086522001068361762485069370042353026125208747059033912,1841261189734020878126000179583584325399814772835390212939229832485463045538752430994071087475293156216395526201898593704027579594673,314022468434757268685624694599520182751030563065430158858777006954954810611157146955034134368242127339211780262049753,11630833820201538984974122576209788782267245956029363990815089734400836859085047705550532036736720961586738697987123888233346614775887871]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 505566202733541164973175386231198051230187820000742482142984197403668535331570554321526357670712405348157064237965780017294853720964904149354465106721227314103446090673578441632961600935672833787174247001110995036459791587530022239767628357753278728927415384392720069589451222819417105046587005403765858276638587540073420435788232655705686888180705256458606351878927679682927467859942007996497754277128543478806969180709153741889838137147111318758471136331417880822836482166161591121454378874870455381750571054281793763946557528364326676827407348109728646276007003778075251657733588196778823117292587316042106150682871137714724131595813592647663618318422903765363317200547101315779732627735258751003189994641253611870224142031957409718448025616555987351658354581361899368598474511823256984522467363032670234649196187723145476271663709535279071916840856213674729811445559530715335484121940543203612341249554787260249523607929106406056803365181749570944586529758934206330137435667461009677547532373609086873591161645948162645618514269743161318685407154695459552808993906428762359348013003376361578380156673712187217309451811819550913895334291212477872952088309565013751871892104572895079744842913559227329162142678470296049579735652143988086213405831219913695634230175736837293179397220837865077541727987755862117100178069744322296712337220200639842330298795757476764768004053669730122882588145623980668664737221745684168017462368170883651491441736089862808763629470519194679467058498847783450414763350129424743790494922054847874160468962554850595249268905754885263200763192335687199905946265115519379968412120369749916804921352819167771188831866016104613554374920074692680765779086515897468011036819615822406489792325534922905769147606896125556811479290526666405359419856284669466539028644924064283878545120764678164581842681797897381888779756986152778951749801891452548988900980192769279788421133397132103807665353105221832558881211809600099143366741673030625517936943328308725075832679627112421950523038181209956087695229703690993682419293127113267646160854646107328622490247267903024840043944902299857051532895045601603557557683305486049296630558290930245677293231868334093423482482265887894977104608727246624800312843298400565970419383560024389588549450815463863474553787302756568429706950248356281549275195191183525014961470405561590190627978228563482203862133671922278406833783768704669600712828287739112044545671420442499530264407125840063202462333856254449090124892424681883858984846795644772120415737254327538346714627931280942813485679558261278010980408888748495450784324835342633013576625092529355449847299824214851975812638632234600769098490476182571056435674955872187865478358104118631398403319904800787186038126019241823077774125380406256)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126832664879801548479835504556207791074961733642708540254209603194585247919928445837097189]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 230 s20 14336 (Replay.Compact.unpack 230 14336 8341526613552528997256030144073153613646258270063968655763431546478609403311470985169765554377347547254149708472780400288989997904855351319715596125732245548872265107691339398584038705978812076826836803404100306573260125154459111437815330725637210332940851058576535031792126709904376405452459741789418369381045425758200642843441710375657528023725447746673496912827254428330788405708429019339785631929090505811428401138529419091938935000685030112122410907437954938883377124228276891256873300168635321222420158099348134712506537062802751651907784125172641192304452393039374516840897232664389691666666685470571186572090837578381660162507455336999461430766185376650322752744038120248846565331555303731892012856825283519397318468017175473159113219829770467556509990796407117241347541318171673732212250039472087409475670447123442690990684744015939645229811580668983895735531152275380780212984280562328290653805900694539952848222260853596205182593587578090582020692967520766898133337850515919368799979279504656825034859539521756816904087724838512433631733868875641724584682920178984148146881781627631152517870742825102307125665741448821236403426068689416486891165931440325761006917766797128823989855859926811163291146136127031478307630329905956586042953268)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022507004368239059796258782906680148455545426829115400 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14565
  rw [show get s21 14565 = 61518081344093305591787022507004368239059796258782906680148455545426829115400 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022507004368239059796258782906680148455545426829115400)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022507004368239059796258782906680148455545426829115400 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022507004368239059796258782906680148455545426829115400 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
    exact eq.mpr (j11.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b120 b125 b127
