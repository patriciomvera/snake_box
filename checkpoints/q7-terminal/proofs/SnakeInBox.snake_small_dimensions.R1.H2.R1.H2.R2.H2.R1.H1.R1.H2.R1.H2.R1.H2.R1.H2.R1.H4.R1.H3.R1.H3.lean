import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 72019286745091) (leaf 4268551))) (.fork (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)) (.fork (leaf 4260105) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (.fork (leaf 46732801155093) (leaf 64327134912533)) (.fork (leaf 84114854322197) (leaf 84114854322185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84116465000473) (.fork (leaf 84118612680729) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 53330676293657)) (.fork (leaf 70925010083873) (leaf 29140078370853)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 57728185999399)) (.fork (leaf 57728185999397) (leaf 732911281978543932467369508872))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543932467369525284) (leaf 4276521))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 62125695672361) (leaf 62126769446957)) (.fork (leaf 31339772813363) (leaf 99513654485029))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 65425170161715))) (.fork (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 35737953443865))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 70926620696633) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823216672815) (leaf 35738356228129)) (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (.fork (leaf 4325697) (leaf 4374849)) (.fork (leaf 4399639) (leaf 46734412161093))) (.fork (.fork (leaf 47834058006599) (leaf 48934106505287)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156043) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 62127843434573)))) (.fork (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 4342097) (leaf 841863304062539150880236142612))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 66526426882133))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882121) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 53332690001999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332690018385))) (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 70926621089897)) (.fork (leaf 62129722712109) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 65428794531939) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 69827109511255))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (.fork (leaf 66528440393833) (leaf 66528306077785)) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 137997233135739))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 70927023825015)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 4391295) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4538757) (leaf 83022725570691))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 99516339658901) (leaf 99516071190661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276))) (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 4522389) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 84122774184073))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119307280490633) (.fork (leaf 84122639867929) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 88521357598865) (leaf 123705863954585)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4456871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (leaf 4555179))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 96218744414351) (leaf 105015105871919))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 100617327796375) (leaf 135801968418967))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (leaf 1084509830362490931463398277174))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 102816351084699) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555199) (.fork (leaf 141300197728417) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4522433) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747322053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166712108040133912984830020)))) (.fork (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393167559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4587975) (leaf 114912455614661)) (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (leaf 4424137))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 121509793849541))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4506061))) (.fork (.fork (leaf 122609439695047) (leaf 122609439694991)) (.fork (leaf 1143923699357457876775989264462) (leaf 4407759)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (leaf 123709085556937))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 136905641107669) (.fork (leaf 135804653068487) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (leaf 136903762043081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 1178595087991454503742496538716)) (.fork (leaf 141304224555229) (leaf 4424157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 4407775) (leaf 141302345490653)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 4424161) (leaf 4522465))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (leaf 129207986053219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278518376) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 130307900154029))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 141303419314385))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028021)) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)) (.fork (leaf 4473333) (leaf 136905775308983))) (.fork (.fork (leaf 141303956300009) (leaf 136905775456473)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4497955)) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686273))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084220674327277207680) (leaf 4424193)))) (.fork (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 4555265))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1204243))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 8 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (.fork (leaf 1712209) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1974385))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 117110135758901) (leaf 138000991215671)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11275427880) (leaf 12214951990))) (.fork (.fork (leaf 13825564750) (leaf 15033524320)) (.fork (leaf 16912572540) (leaf 9663832080))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 13087408144) (leaf 116557896908816)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 286739) (leaf 11274616851))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12885426195) (leaf 548883))))) :=
  ⟨⟨⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 0 16 0 (by decide)),(jointC h 8 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩,⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))) (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (leaf 16643981331)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 11275624488) (leaf 12080930868))) (.fork (.fork (leaf 12215148598) (leaf 12886237248)) (.fork (leaf 16912769148) (leaf 98967321215016))))) :=
  ⟨⟨⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩,⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 123156577386536) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 116560312827956))))) :=
  ⟨⟨⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123158187999296) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13423370312) (leaf 13826023502)) (.fork (leaf 16644595832) (leaf 16913031292)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 123159127523406) (leaf 123159530176596))) (.fork (.fork (leaf 138552693194836) (leaf 136353804124246)) (.fork (leaf 138552827412566) (leaf 136354475212896))))) :=
  ⟨⟨⟨(jointC h 31 0 47 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 47 0 (by decide)),⟨(jointC h 38 0 47 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022987) (.fork (leaf 3121291) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3481739)) (.fork (leaf 3580043) (leaf 3743883)))) (.fork (.fork (leaf 3940491) (.fork (leaf 19932512272) (leaf 20335165456))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25703874576))))) :=
  ⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 29327753232))) (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (leaf 2301971)))) (.fork (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2531347) (leaf 2547731))) (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2793491) (leaf 2809875))))) :=
  ⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩,⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 35 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891795) (.fork (leaf 3022867) (leaf 3088403))) (.fork (.fork (leaf 3121171) (leaf 3137555)) (.fork (leaf 3285011) (leaf 3350547)))) (.fork (.fork (leaf 3481619) (.fork (leaf 3514387) (leaf 3579923))) (.fork (.fork (leaf 3596307) (leaf 3678227)) (.fork (leaf 3743763) (leaf 3776531))))) :=
  ⟨⟨⟨(endpointC h 8 0 47 0 (by decide)),⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 0 62 0 (by decide))⟩,⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 19 1 (by decide)),⟨(endpointC h 8 0 21 1 (by decide)),(endpointC h 8 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 26 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩,⟨(endpointC h 8 0 35 1 (by decide)),(endpointC h 8 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940371) (.fork (leaf 4136979) (leaf 4169747))) (.fork (.fork (leaf 2629795) (leaf 3023011)) (.fork (leaf 3121315) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3580067))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 20335362088) (leaf 22482845736))))) :=
  ⟨⟨⟨(endpointC h 8 0 47 1 (by decide)),⟨(endpointC h 8 0 59 1 (by decide)),(endpointC h 8 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480))) (.fork (.fork (leaf 25704071208) (leaf 26912030760)) (.fork (leaf 30670127144) (leaf 32280739880)))) (.fork (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 25704169524) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 62 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 32280838196))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 25569968182) (leaf 25704185910)))) (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 28791193654) (leaf 29328064566))) (.fork (.fork (leaf 32280854582) (leaf 33891467318)) (.fork (leaf 20335558720) (leaf 20738211904))))) :=
  ⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 21 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (leaf 28522840128)))) (.fork (.fork (leaf 29462364224) (.fork (leaf 30670323776) (leaf 3023043))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 13 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 26 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3940547))) (.fork (.fork (leaf 28522905672) (leaf 27449213006)) (.fork (leaf 28522954830) (leaf 21543682132)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 19933085782) (leaf 20738392150)) (.fork (leaf 21543698518) (leaf 24764923990))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 25 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 20335820896))) (.fork (.fork (leaf 20738474080) (leaf 24765005920)) (.fork (leaf 26912489568) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (.fork (leaf 30670585952) (leaf 32281198688))) (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 24765202552) (leaf 25704726648))))) :=
  ⟨⟨⟨(endpointC h 42 0 11 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523298936) (.fork (leaf 30670782584) (leaf 32281395320))) (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 21544009852)))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26107412604) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 29462855804)) (.fork (leaf 30133944444) (leaf 32281428092))))) :=
  ⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 72019286745091) (leaf 4268551))) (.fork (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)) (.fork (leaf 4260105) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (.fork (leaf 46732801155093) (leaf 64327134912533)) (.fork (leaf 84114854322197) (leaf 84114854322185))))) (.fork (.fork (.fork (leaf 84116465000473) (.fork (leaf 84118612680729) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 53330676293657)) (.fork (leaf 70925010083873) (leaf 29140078370853)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 57728185999399)) (.fork (leaf 57728185999397) (leaf 732911281978543932467369508872)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543932467369525284) (leaf 4276521))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 62125695672361) (leaf 62126769446957)) (.fork (leaf 31339772813363) (leaf 99513654485029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 65425170161715))) (.fork (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 70926620696633) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823216672815) (leaf 35738356228129)) (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (.fork (leaf 4325697) (leaf 4374849)) (.fork (leaf 4399639) (leaf 46734412161093))) (.fork (.fork (leaf 47834058006599) (leaf 48934106505287)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523156043) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 62127843434573)))) (.fork (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 4342097) (leaf 841863304062539150880236142612))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882121) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332690018385))) (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 70926621089897)) (.fork (leaf 62129722712109) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 65428794531939) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (.fork (leaf 66528440393833) (leaf 66528306077785)) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 137997233135739))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 70927023825015)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 4391295) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4538757) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 99516339658901) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276))) (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 4522389) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280490633) (.fork (leaf 84122639867929) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 88521357598865) (leaf 123705863954585)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (leaf 4555179))))) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 96218744414351) (leaf 105015105871919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 100617327796375) (leaf 135801968418967))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (leaf 1084509830362490931463398277174)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 102816351084699) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555199) (.fork (leaf 141300197728417) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4522433) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166712108040133912984830020)))) (.fork (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4587975) (leaf 114912455614661)) (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 121509793849541))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4506061))) (.fork (.fork (leaf 122609439695047) (leaf 122609439694991)) (.fork (leaf 1143923699357457876775989264462) (leaf 4407759)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 136905641107669) (.fork (leaf 135804653068487) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 1178595087991454503742496538716)) (.fork (leaf 141304224555229) (leaf 4424157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 4407775) (leaf 141302345490653)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 4424161) (leaf 4522465))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (leaf 129207986053219))))) (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278518376) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 130307900154029))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028021)) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)) (.fork (leaf 4473333) (leaf 136905775308983))) (.fork (.fork (leaf 141303956300009) (leaf 136905775456473)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4497955)) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084220674327277207680) (leaf 4424193)))) (.fork (.fork (leaf 4489729) (.fork (leaf 4522497) (leaf 4555265))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1204243))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (.fork (leaf 1712209) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1974385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 117110135758901) (leaf 138000991215671)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11275427880) (leaf 12214951990))) (.fork (.fork (leaf 13825564750) (leaf 15033524320)) (.fork (leaf 16912572540) (leaf 9663832080))))) (.fork (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 13087408144) (leaf 116557896908816)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 286739) (leaf 11274616851))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12885426195) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))) (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (leaf 16643981331)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 11275624488) (leaf 12080930868))) (.fork (.fork (leaf 12215148598) (leaf 12886237248)) (.fork (leaf 16912769148) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 123156577386536) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 116560312827956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 123158187999296) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13423370312) (leaf 13826023502)) (.fork (leaf 16644595832) (leaf 16913031292)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 123159127523406) (leaf 123159530176596))) (.fork (.fork (leaf 138552693194836) (leaf 136353804124246)) (.fork (leaf 138552827412566) (leaf 136354475212896)))))) (.fork (.fork (.fork (.fork (leaf 3022987) (.fork (leaf 3121291) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3481739)) (.fork (leaf 3580043) (leaf 3743883)))) (.fork (.fork (leaf 3940491) (.fork (leaf 19932512272) (leaf 20335165456))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25703874576))))) (.fork (.fork (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 29327753232))) (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (leaf 2301971)))) (.fork (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2531347) (leaf 2547731))) (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2793491) (leaf 2809875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2891795) (.fork (leaf 3022867) (leaf 3088403))) (.fork (.fork (leaf 3121171) (leaf 3137555)) (.fork (leaf 3285011) (leaf 3350547)))) (.fork (.fork (leaf 3481619) (.fork (leaf 3514387) (leaf 3579923))) (.fork (.fork (leaf 3596307) (leaf 3678227)) (.fork (leaf 3743763) (leaf 3776531))))) (.fork (.fork (.fork (leaf 3940371) (.fork (leaf 4136979) (leaf 4169747))) (.fork (.fork (leaf 2629795) (leaf 3023011)) (.fork (leaf 3121315) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3580067))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 20335362088) (leaf 22482845736)))))) (.fork (.fork (.fork (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480))) (.fork (.fork (leaf 25704071208) (leaf 26912030760)) (.fork (leaf 30670127144) (leaf 32280739880)))) (.fork (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 25704169524) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 32280838196))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 25569968182) (leaf 25704185910)))) (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 28791193654) (leaf 29328064566))) (.fork (.fork (leaf 32280854582) (leaf 33891467318)) (.fork (leaf 20335558720) (leaf 20738211904))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (leaf 28522840128)))) (.fork (.fork (leaf 29462364224) (.fork (leaf 30670323776) (leaf 3023043))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3940547))) (.fork (.fork (leaf 28522905672) (leaf 27449213006)) (.fork (leaf 28522954830) (leaf 21543682132)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 19933085782) (leaf 20738392150)) (.fork (leaf 21543698518) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 20335820896))) (.fork (.fork (leaf 20738474080) (leaf 24765005920)) (.fork (leaf 26912489568) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (.fork (leaf 30670585952) (leaf 32281198688))) (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 24765202552) (leaf 25704726648))))) (.fork (.fork (.fork (leaf 28523298936) (.fork (leaf 30670782584) (leaf 32281395320))) (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 21544009852)))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26107412604) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 29462855804)) (.fork (leaf 30133944444) (leaf 32281428092)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [29856974738307892275596510602104835,29856945013238511299420266272559108,244597423605431251298761801290132918277,244597423595542238537144131577680662536,36348583872420101510567642270797835,36348583872420101510567642270568460,29856964834787578100693478755700749,40891873363218994166038851971944462,305741587804228498985678562294759821327,2003742094094563172224850300790322794762256,252573765106094788093570478387890655251,252573765135816230549585931142220648468,252573765106100831984798803976665862167,4536095224758256227553485590552,36348583891762914624401709066096667,252573765135816229811517976824885186589,265862476152207873676006382408867254305,1644360053834124851059899494347431228936226,40891873363221060489675871935041572,204715716399240931661029344854877540390,4753999269073820604872522731559,244597423595527730984550854077231665192,233962301555033768375663631139632320554,3169205089899514502266808700971,281811994949073091083036218040371122220,271180767299607057586199107654264819758,334986226631124635566015735788138663983,140940972081,110339657779,3644650234838908657026756775988,281815159004971260743622292214492958774,3644650234838908665822849798199,271179793743935201530920368754601496634,24989711405599679413259709092335676,42269670743487100654289191162679360,29856974738307892383682901658996801,149531234371,129667010628,28558900526093217473228474466439237,139865002054,149533528135,212692057483959033993285391561339703368,29856826167367962444069992996016201,212692057414605377573633345066795798602,32027168942542960988237,146311647310,334985983202574757716887362800646361167,281811264772427466971574516361242873936,281811264772426257750606996552715341905,334986226591504509679515277860334735442,3644632100508856551023087980629,3288099321908733349556975439958,304677643984648196863725659,28337441763843861024861,28558900489821458316007685877665887,212692057929625910616795628322530791521,233962301564951795799709967101868380259,233962301564954213651349200758264303716,3169281252668872079474821173350,212692057335377215059369014069516308584,265862476112590165051119559366939250794,196739374185455023761037313553412001900,265862232723678546680097515606527971437,265862232723678548598829126245079847022,24015571433298488652639064568369264,281815159004983351034998308820271501425,34401264525765547754731697400451187,265862476172014914599720371987679809652,24989711368122979023220606944546934,2308641084901010426155525582032168899842167,244597423605431251298635693903765213304,253903155380969617994779996593158066298,144701558907,24989711405599679323150328854581372,1687966048854480099623108216665793750470784,204715716399240931660975290657521897602,93547390322087401046699689491932422394316163485834,35537218121318102535912649942208651,2384862337841872043820618311883674622726284,162180745052741368800293712649786069136,2308629782568754283408842667279402754740371,119644556286174483091781704285918695576,154205377078025829671624499505635266718,271180037251692689122488069898568994975,271179793743935201531046476141237637280,30830530399284353119650688324735137,159521396189422855899368393498061017252,27304442171685406871717,8564493512351015825575549011590100192613470380,19554233687972445991505091044675761,680645157003954880430770653392777815101622,28484673504423233196216,16876995224699094920691357011415226,128285187771310770960080228875850322112,4199373111202938668743448072421,21315140736657502137540391260762344259728014335596884176214301255462392118,3235511220405867089059685939208938234351876221301730584674719647240562,1782706200384914396352170004855,1029128868204735001554388207142102226178429,757337368042438187136241559084928629422304627402477969,20527670493401638040185278718022040,1515404247599332107795009376667,22581282806782321234333,1377588647378503424614249660980246496776615,20528096407643870416335508832096682,32778473683437399161717882312298923,33265310942300775141890164678824364,31317961906845500442008207579779501,92451085595566176916323892144668652374507449848239,165503895973635042985408091934221767096,1782712243390789063004150403514,14766852084827947504147050811986367,3723878398533908730527130325442,1225163409777651355497470777062224149713355,154873317866511833282483166205365031380,10348770932213111318946601275159051589010952672,1916619181397263761677444477648916854706658,18823898572721727370108983445131748,718427809951777553426857029993082149918797577755038193,2545508197900856370166179140083,25151990491887668129863527463326197,11182105223754361379172099405042732630111223885848161915391]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5870152403453044541988851419388885066089297883667441122411854769080606273734844159662290634259091650600169545443357765440235182646887386689268748789960557354013626901252505577137962520456328609675929937600256863036495214055771494428504421893566705590855337645584642945626693089478007217284954858964687368296292650566305225610094926366600640407188044038075294519446711128690826028364370783492887281493813201477345376858338972077048744339694860495731369344671971594209320431613761370571883298994216310671368234936587420614515774211362816696724522594812047184986141083413538544671047582482974398528982968464713199294691641388588608245088151618224470006554496962588661174450015317540862584894054131280786158566391398918478069787863550650356633566415235823883398139404173111590509944045775737833720349263535779397169231449617256804020700475114656942110323212338720030931816301023184743453075021216414276014733339155219068485507000176704780444583850783693228680211812332887584268083608251893448865386811877729222630290044564636221184548727203012719011910848959936799159529117343242238564800865940341893010037889620299677567378063836003981330367610425121552841306822424125524864107021938617479683610073045878148523832471428500643306171149732421658953930401342312595531570412989757839999350005902228348447756061384632643420113228207106129206560813328226300527703406614935959675762882267701309522312152827951478312749197666040443158642849027627652434123940170761142196619426954193105587765044435298923050839592791850892927558575417943796467794371174505391780589319689535883614479057351593636260979955729013594052512353587579440470234346275340010096159990659923294044662295898465205138205345644958991474807468514391773626888186216888675910906595853866699214160164479949663535269192720384867811611078454029525451817404774222738932582781815976342777573741760869360945630990485336386893886522912633338289238990785653701559373580424047716122505060185405375409763895485195234588886036369303870248250269097460547378088545638175096834856336521639319928198102216009617721137341269936159418198553366482409786760953236911858361385934392239688704309699258353216944755164743267912428582676326033490142135887455611462548374966365092364239328146360051433496540346237817175873557968465489890265678255978275372635265379632445192383940760043728794189699452046532762464028418230325720648169735862699709189311832106876731778790410334866768694129852692467338256526843340658532489502583081952004234516289042530636985993668283108338994539109903447030489389731861112941621817289585033893447033953671837008776160851598859163688700536355611220968904993825272208312663686503653428484488562993750811383872971329188255909471412609194090536147204768936193711189456537622704398660058837016962160726733630930293892594013205904839509817956658035447420895650478813725815297743486967387474740182013282158427958370244911624778527846576211308427848810064875788222263991445376939395467958148801055666302419934799017534606081089927497234367487989760953748396605978167042656247842972894455996215480207016509220301082133274896083994331732155717668795210099440192989850949783798053249525639730612715048537896199064954132139521498260545922834187266284495840354768497484920163483392706094174505786583707444789914037640825133596762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10348721925570018387645982702359856421892362756,265862476172014914599720371986606068229,20040823282645565698019474991583876,14766852081198513443940571470205574,51428221703622687855395432588708467434995271499154620372488860,33207904792770542834333,14605048363886200681223671378973360,11285157199994714186396563921541014228620645074,718420500436382263610417401654677366221641289025819355,136260068968170429840908542893592416994,17363000510473306802512033401115459,11419337388782131451645641081158530372546433866,17363000485084535830556362831663978,319035490681676628510171989515533554621,3424326298392379609229842115047122957130529619526839188115177160676306,3424326298393973404592342639459815638038765941077802676802248106939349,165508926308408199435995303697325331416,159517664196345223935037326108725449689,1897367392712039088759535884449231739641614703056932743432038284620246183911199740,737234255338789769930862512905448622038001366411371292430583731199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 19168038417330971317360494067212864602610633710638672669649750528568734599059472488075912249522500694106822035291777761404555384496679622199883462183217029055779240831568729772058101903645940298766093331332495340773836482136182819573068264021452296478540467940319488379186287985750188486377957280183984444273012392627950087503919013566522609326973424558677167686463327317506555726428465405236868171646730695045141157725459105817703686534761014381758744220983029197281993214828643455385064375990150348666121427328596503572720696601357822079993466529586713577180004985030084653252724929024746717944477681312831756445776077940811637838890364977850682685793338593154000972678057209411177598980716440339520476109046696760132941057937660545341975771205830588092988814571600440375655361746924151173342961434352106451773348760738437949980851288783900842527179783664141139653953411510597743743863981670264782914160205928019079747265727577193688025286662368151588396875449412620467211722869917657236604766627913361618948407228916830006668576406826324131579524961353589020535037813266876640030861394667303812277063131338720581354585461465704707522535751290097989763643841698542317486859236851225651528649989380050089128371380066165034651777863156287102939862757157577953992856245780269319434635990256998674605056422277617143674310235774445614277634906641405794432600003218219489414806491917064212352356814286815332340966677982193599867722543851058401932972428474296452763320813158451501788663512156003181077503496828678548529103550157797974560873501024003487203204200540186168727150066077650730496465159237339450128192640489643338066901101139954771704423900382387896354409369905326228690838286837393830626694085850745928074480968932984727334941675761428557622682950568141896842222139921120636667576961061525524954932969604679863269348797392619873428354696943600472240223943149409487409204870921349853940000883002876363302721061478770768301492249077507398910689680745070342919414609669392605317945144933639060555626392423468463521045934016006725937454121048779973739246080491474336260241564025847364185773649937695130977198404329089975649558868387836645681117450299633867388278493479765314230824357791640754055448482932816761996409480466156711375294474947478835007453336183106747841591303044876057052043502486091652718743527434848148479021703775821053733367371646305742653965829599332084367592163145897428201170177486703167479926235341280798626080244726622818068544810124121994095299724342401012479491625431195506123934720046493980347878754430688480841224545259180337389993166531410546415845849944098093682097491956156424125003640681395924128677418752028421059383370865604990896255688686214654201294122743692066501902504866166604516769278009104093002484040137692445363994961033199478333968158350840113501861808089737750611045859080008558446726568690452874413256200447399084123483191737316331543452454400)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1802583359596551916773294838853,206045105554939386165073979248915190857,418008581346705067121174088295671833391818041049220191197610480717,37189807122654071198812,114991934178446731835314865152853120141,3424326298392207909856658131318143661823051459957232410344853801637060,311059148824479106846075963685976282314,28052081036441019723354082417041496763677736123473258982383188076939810003,244597423605431250413191978365706736853,1644360053834124907879560590187592115754198,229802647850524833573716643160403941488048016351852758329165285115246755812589,265862395022569459364472591800288679150,92448409184867942035349088542525295501357177378033,265862475835286759219624245176182510835,26861702106004626969853,265862232723678548598829143839681811727,41182103412451952702723397020382390063008015561855268752463150,229802647850426099282294730029123443733762432698803569380441659739850852635955,1882545100663372213545398166307456698800296092294594778706667264363829487546242413,126335463134323458099139016086142536941530169218269129396279281156268750613724897973736921,222464489045832191170942429,1034940113996059079968334628288305488189107608396114657892697153539406567635405537875842930170,30411560603564129115752289108476058681814589734941873048759806578197911525354698718112293497224460004357337885560652850894335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12491372918288219276988072055427289380269501332263525630024117931613875255673860932016013690483276248201446829720215348252600131440534484935320203760300777077405463905970781394265094552683974843655971601203321902426995610160753151108231024830581889907433457273433139726370450954316632661310199505087091098786410178996603729868631705583948410413927447865295671127786084868502335951915525109508599913822034185816026369570268589805349721870676187427792262746795061846584281802290040014597892885464562265349546875703913219635819497709506013145447786756959101786483744039900807958478337386132798622089335433095692598141479787113864521062356021310557239985273079839653604777154688295206581551490348728851190998026681808929371948657446673421240275291637603088909549351200746947067645546917548357829095222419824425194846600679775964398846155578480771643787592216073786021645991284762330145183322068662193105187627542289005576187470717223443032211838933661423892618918440688351217452452746472461158657225379821056077828124054337561121101009511053476238244077350508392176886917110438190368721117461859057115993576802104837176168715060216989161963609522164150468733025861442477092747860235306138687822515383282956912108024739162589478159921911200617905260027128151563675523514432900355232651103762839814017140215173616839829864224206906817927098201955039072016171160292686227437460117160779682495337265330534827471098890452700759736494918666693916534639825860976354785458287303526915881054363579771946399772097769986943846734652292445331801003763925795563849845147683581688071620417371989484584766537944981806329724113945493814548198316903298737176074551549286449168617762965204900590035873159705939555036513726353426079461661276498093448663980281998164956601712626122361964021566911695877190267100592335215490137534663184974612582038551347526827136419914615461115282123516233047474997140253239373056428397701014473120771642513460412800130630800902563428253310661448628797449598604088589350458788499428667836043879369076378608775915679661357007859154742051466631512737358538304908136600762953130340182379169918857757767833858627385542905447178669222748441209431245550110694568976141147681200517588533683185207696444945528832924563847880263607346697469295290055422379807232795201303185982531395478749987564561536889977552823846684543849577308024507467583275539035017554339038636343650119121080707437250887201924255783170612794404623859383799460179351534706962557411545240306955348274929401282633203566642019432326240566265052017566222828393454166209878945791184303838055206767770790279229613737851524264990937018228981480616099155636918755048126882742524462735974380137738796308507196422663919197719520585091914836275308351575245161826206036794095258417705401833683024513269145003994075176883993417051298612399412540601123519626748965943796712110772652565834344318179050785564)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [15421794601630606763465155290532150352423646832722160341016079599700141992292900771384,11182111204218972139687905581123717994874543817506043926074,14605048363887233698891799113864765,20203112337738224212161092577760832,319032975336058724851748547628803036737,38944454997077333360948870497736259,16876995221071727490333667347666502,16414655235488411468259923059027418637126768201,93912587194720982556603247816912179624384494409294,29856974723800044570451421764785744,1802583360039219731346795632238,25962752089563983969351706162402929,289791500535351403257753963260164871797,159517745207130512518998213618316187263,88431287059663199561875595973254363853903456999046,6302379002870079148219123982474567829169441613901451073197,20528264767493936026896695036483250,159517745207137767106933569521099314868,15421809464634345173363901778390685276572025588079314350308155566708517865633374901950,46605715489214207523637855351937730323981332346997330730391254,15421794601630938316925469812928543477063300372261722973293430502675835761435091244763,1882543283571162638464579574202385539906529520278936534261682649012171333743777513,37321971159045143031472553543997163,17200444091763938610147833189340979,4437082994599965164110731024225,14605048363895055118379051963750247,24794604025803098920808,10142403191863573466171327310305130,2119506898693857807917482350444,15421794581729725118969491969605275212087185511041165870158100607180948841713417426940,1687921504949452366707663253119532999481343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39557514676277573754231018994432332701330605852541986918591886571813986900605736102847576513096316354665553959395716060937169410666783122651668360097797966256449808783310142940862748499635832199516641881415465048528745952889156826922206652829214339095531093720872895845194874038029872026023811750592088725590228432495088302048418573565860008642205688423579540846987265265736058488740449002273005221084481309600614398555003616985735700912382558662957057547857958162209203780742865416027243333150670599163161177872439978023357421168497051164176640494297336776297742390462305461921028298040960434057276778092437536341818486722700969510458471244255592053807122643114307189951381376928339165592114151749431022058104859784491673411707468121129335517949923799184505452889106896153143941489675034391806211802170066470859463635402345665100398408287194838094753476827109270043629726778016608310887543539776225399488638633428951918918992216056048245817509375192799941499731791024245951583530216175217050248424262913474832473531449269175382317557736509607505547667799034133066635043947122161861304151764903655774879007858067632845616700974843256331412250750406756372078827393891240289355814968633277592502169512185771477157261353625060275425105959263227688449427653697965498902331104531588792415557061728235489297427173993689630613363296707610333934280526395191657513967227373941049602655208765610130741630389293482667229573728190600041887501298084001607335721511226926946452006602810082339835245150594473261452882841085592324491123670369558042717150467284066355067544283392480820746433116738867495921780334613572188909665656941684252061236325157249158205252120830578660134426178361614635293840729506366176529253766972850518137784442654014099155227818167531082697571155880370135364424416329518216203153920506498181065593388272260903605125752443496944276224097556739460088141467375496708641267069916998564874725590777303939085321754457396646514616137116753434988138298526418501367857896082564080646202646238722159996409030242086576335523622022804102160811877665151855536827016052838583763672985315980725996585505584118313518670203088462426963097971389682622109265075835116014100347720062050707505936995790870536790799967360937563331233937798385266369154579739200486974392459588600772174550514581187350425384379485802373526298802133827848289234381174640575146034533228850138821689182564763595354997580241479370074190178917888523394943045574627749952518395121787756750257401979169461998503851245925257988403795683676986011489104902358505812656469891843181037989161784332591821864190617581567777428967161090563652308821887881383416472551186271383290351913562862080649701560530561766203393269982544444410800298769337760985620116057808790626746608622052824076997340751709279080232524172303101094189959179004669745532008906077985092491021525142881631612365927208351875613647529451460551062177988638696175962689296)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [14766237987985627079217212672808961,229802646825915211420344372001633650452898579431472440956827303617902508349453,79660492936459243168279190775188774686678399424543,418008581346705067121174088295671833381914520734937148998417487993,305741587853746100557093773290724792442,20203112301469121458148910248859854,28052081021622640548219805052811391068818472917248276486653122706768238878,289791500822561956476607493682885171645,229802647850547884096115737110981439289448158906545377181099289506163374266858,231612230555668834478139646020652054958992045823977109750711968678420634769917,9024103076533322302777906119500463539236969246118849911295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2904516250715256829533583499004924680057346369593036954679203911045542825743424485617482462882858876255961924721242908927043078533158136627828844614342703504927498390685259276130067527614940887528355022816855436486036685702008790114700881914819216373847376780695055140488963382203888320444412250580877379155073904561869821058557500846989193426933717073707988407787319144706860929877328813593915611822383301019953723543757212418180543266929185101841063328379858786878489505206029086273524637799315186938760696569438409464404979946475519760051020508133660345559716331347146574630497536924239511351566669706032783328366713106931242198757340036289953550869222922104420078109351964046703871813826106475365375450949847467012570945840290005212871559502487252967333572304559093459570506178555568918842053630891369277288895096926881904262616489275836481089441380654812780930424725701675062234964589553389563734349964104573897614835640763756704031734557483680020076076883768003306790102175166672452372422865608472285754349850504512921407514777010799173609332382795678627813597138233010196638057594938939300074999908600815165669931230167341235442174157853068455862587687860489978077161535507144572017128795122139676424655879301028287628361898061056851345125771165530935944759063508819500504973330919208593406234637994721797093277242124535644250945632390142167148087012578367205272046192733722163452293044103412264938763101634458127488516716748305308333036829025406247523853555065988431343985657135925401888916757457667317950390259255478760570734039594883997313464792415178343544344120355533730500750143277862002409284621478557661137829542002780821464063871520795340913810908981008393185500446619785511769084349346507913283801249165704216395884259237343019421531179189610553162625784192477046873157911578890435586900744342134206683837599184554325985039056299620181649424121775140177476748674503691654273754305976697722043508110983961936054880180909498657961106774510178185565248378628560921799964276239111954687109800113727841714999444233990023922378873027836695601683688835584017017392616942916475669412739522983571763126766637175527576483836002140870728139470920400446217394627570920108671172886360410470592278031015033588323067030948983936314595513339137232977462811095958249656495721446548382980021145125432667005949539905241282569772235981656584205740361485867476292605446985276018364286961455165486437404929267446095859101924226292760272109309389907290259077960300212064934855841678027887708109389626927507629707451827785262095885525719495889992642437655644025186696953336922628390911872162609236916628000447935417833749136001319087207453543429997347222327337823341580866493102037268119715208620301889334935633704943888288375230719391473319847633259623720278623054338503525454838131297610964551101638506018361348531970577636927211154179595329285557069721729056169125227775363110537638430932082751381835244)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38944762046103104066176506045405895,311059879228909325849004238567654431487,28052081036442425794142810495212693720173302373683978321440706781230766930,1882543290196947004084699736836453792827805461172660120967635752118416685796531170,1882543290196839131383520810139751167692506623071050028670519506515633254619519997,29857420382214482455262158650776575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 770323570626259060322387464798882750271575872140250310114651672170885740825848084348038154429870024370600211244368424074053724916717848512177677582864572436743656766555454778557840234714735270867147913958913999417368622201680463832323787706094229884094553786946770086926474105123729484535081915058393220988155785553182247147255772635506270859353049503336967939448126569087779490838096868545902280183476576541232701321070643532369287088087042120184488643447150152150873905049409277258522118102952437480493257541038690396096806096941222196130865210424486648676622613415216236770134952536172506478111979394878100196560631777566009982629667406973725924325711290111905957282704522963109875104969398707582518937852158561039113388604728082329330023224853019235029200304481968907728755381431872145954495279231738034544063720923292184747915852400361787956338690232477601455084352937832048442013787076248768338422009529725338479437290522627187295260589115408639932284231818015773272660391797820755537883858884888652729340738790854510468293258902058481155082434292751172008174477094325861824324320912573880160210526661146262769782059406103792163636357826652389100066927004817615107669312054348671656919191420593306126306521217842231250610673489982665097132001330428916051891665232845322909466491188132422835185853225086041119263612064766229992419320450289470343418086976194271826714072823455745128873430113239532645746255570981530647966455970132235220153352370618226278147978225993639902402217389255978944903172350812830913152063487274714772106752737895632958135474373288823142575591854029324929138022077958078805902085815539595608291527248887071281539376281565001217666237607716012141874944290852411128596439981677085412620586806641543717928968207889251355742701028774149680405172371039283867779992620902857329806127761948689949054004334857726729019740917125338879844652713918698122105564252297287445696111275646122399518921561633630763474330542517514108247683778043729142160834691343287780346038391671332430832614421278029626200485921274659632302916882906608797690781010801670205776854844118136268088607950965578963727457424523794726344535928935569503246323896318108920434032191407192395772118937726140198717572498041387915464337746121580616252615946330412482640114016145379507434314329471018946260275225158422387249500924366315068611621596972557919637737626079621886840838303025375250519445146907662958741168379841660820498723080329335010942257695135854968512649155783289202465178819222618638683108076710144925869259669218489196682411514946475618110755548642248484044701599073535212769221057251172248813243185255149995336033954341114918305534156440571377354028808449171996172497709301404197158336304911161219729683773256199248844530066559459450548985280254499321211988115451012032760528840672859425422824044370330108222139487546271733)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28052081021619426181666863115724193568415551701643180761113576026931305498,28052081021620832742920013688751406361464589109320439008285117064828525683,28052081021619426181666863115724193568415551374827010389773183453562510492,25962752089563983807211123655056542,29856974723800339286011030179060901,45191130075743243011988127459417254,4555904682500627811459051953321,4199313873395037688543783951533,44542092968426389558421815418264752,4476666848432088471460024294581,29856974723799453788243500499115190,253903155380969617994779963607809236151,32453915510860388548708139377630392,148460838073,24502874146735860711267074377718970,24015571422417713554258430401977538,265862475865002157194043504385235360968,38944454997077333451023074685099209,44217812128272677170821680373275855,44461201043516497215909047388708052,44785719597174923942692203409284309,45110396607160740651623352146140376,138791066841,138793688282,139867364571,145236663517,145238629598,145238760671,145239284960,43893055861109536104855503377112289,140938353892,142014455013,143087148263,144160365800,147384474857,147385392362,147384999147,147386047724,147386572013,147385916654,147387489519,147387096305,148457954546,148458740979,148459789556,148459920629,44866611522084816285204971438841078,149531958519,149531696376,150605438203,150606224636,45515648629401669738771283479993597,44217594224227918884573400583511294,44542112777886345611356556604087551,45191149885203199064922868645240064,167498630502384936122017563281205632257,43893095480028267547037878207061250,44461220852975272587126889360792835,146230658288971620890431637675098119428,44461379309302662587322272380755205,44217990394058842542234905365323014,156864157677295512735930502871948926215,37192095212952838642952,34401264526974030852492955592596745,25963197756440607443559670334102794,37159692081219635016118158491753740,32291636424574613711617968346078477,3169281252668908119266956418318,3169281252668872081673844432143,3723878398533908730527935634705,5070913132336882697309108837651,4952064843050818288247934426388,3763492480381300689683561192725,3486193907448908474844321946904,3644650234838872628229737815321,3327698894432680633322242055452,4753961791930654664802058640669,4753999269073784576075503770910,4516285764802221305012859182367,4516285765982939033117443497248,4516285765982939033116906626337,3307908780684068547398021356834,4674761435005335321266385853731,4991683760158820860556136422692,2931567749578026538715247287589,4714380351965818014969986161958,4991683760158820886948711505191,4516285765982812925730270485800,4516285765982939033117445463337,4575694797429831507103957065002,4516266421989107470946063883563,3288099321908679299764377230636,4555904681762703998716461063470,4555904683533645479585176231215,4199315081582879438439014735152,4199373110022220940639400631601,4199373111202938668743985863986,4833217762395335503453115129139,4734189810298395324043813133621,4833217762395335503453114080566,4437086614293820249295157206327,3169281252668908119269104426296,3644650234838908665829293301049,3644650234838908665829292252474,4555904683533591429792578018619,4555904683533645479586786843964,2931567749578026538715785076030,4476666848432160529054062222657,4476666848432160535651939327298,3486192702064917763363886341443,34400878289681773813847194585013572,3486193907448908468247252180293,24015571433298488598595869039926598,29856974723799454148540266781777223,29856974723800339267996631669579080,4555904684271605314527447883081,244597423595527730984550854076963233101,25962752096817538851015082238057806,10170375857001016433112958637201111468789570896,75275987959132319964838033264057550741677002923345,175400714450346771851381695739424308123924785667410,30506011848043777960030395153751380,38944771949623418457329287430151511,265862394982955378107340423002442964312,34401264525766285750615235419708762,359572481838628352907392330193072397662,364226159017851684748678645383053286752,265863855375867962913309200399693520226,37321812696675042628810070742703460,11770942771933746296432997688884831961569813430539111538025,244591987919657472651178308204752182634,38944762012251852933385782236814699,29856974733472188510733840984481133,212690516020836410021178806148493483375,212690516020761455292052988652118089072,30506011840787713996916018015608177,2983763960869636727382828469297625650797938,25962752094399687247816819930996083,364889393821759551409513062005471812980,30506011840787713978897221459549557,372864761796469046646935904367153880439,253903155390880393487528392235268414840,10125621908139062083067630774861919879709695356,10259399148764875065692265552726518547069115773,10170294183915800006116259172785885638703029631,25962752021863695313050305719442816,38944762046106646003185838929747329,28558900489821163060016115469491589,25962752096817538851017283140590982,212686865177187307444816908431369084295,34401264526975211570229864594414984,265862475865002155865607695309296115084,32453885830526723783090145503747470,37322139533397595678552304642301329,34238985495089327422093531833015698,37159860451945310204367207345003924,366885183194205914126007423695959203222,10259508055075054223774977960131115539600350616,36997581374121130480728698708565402,34401264547527393225536329593560480,253903155390880391863926667976828755361,36997412994933269703086823031709090,11329965592705742302116361449866802615814823332,37321971167507623768772758745554341,36348613616830967308897256181636520,36348613616830967416983647238528426,24015571422418008684149211246239147,30506011845625926573037906215738797,3724022261739514582722183699886,28558900518836120564490371102416303,45191318289781158529746954191281585,4555925234239507208155616026035,212690516020836418285482280756957945269,3248480404210543035688134417846,1742442458415276322546730454003616658529723,196739779883222726952794472682973568445,200727545178486508242608070025156173248,4437086614293658086717048528324,99064257989,43895105889814592694590736326827464,2337505251030925999026462629323,5345925186646383832476210606973275168523862885652562025932,265862476172049973448723401007897779661,244588336937369965121498335071832546767,289791500535351403996074101564446776785,29856974723800339718360999164124629,3644641772358171363418626858455,281815158995070158871328370235706613209,29856905399158139304706844298583515,13462710013611808217151497037671869543427146709141792857565,25962752096817538851017280993009119,212686865177196978851373818865549483488,200727545634048443732645679314963471842,265862394982954168886535065768265522659,36997502145959059028320866741263844,25962752096817538850997489246412262,34400789156790462168706140703268328,10794834846150292915268020629002363708123717097,29856974738307892383735678217133546,4199335634355046747838459715052,9456572320287570972196649049058566634117635566,30830530399283615249872344632401391,244588255886965758543820992108796747248,3763488853013491957046961413617,36348613616830967308897254302588402,37322139546697403061859105378803188,244591987919657472651088141645614849525,134472424053356134857178250317147415779498408287734,265862475865004573717246933364547755511,271175493397689143943090824959410085369,34401432907372293315395946845314556,3723878398533908730527935536638,29856974723800339790473561267019263]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 92127209184691075603047377155779800505323020264534069193577029118395290942398114694055713527003276909664738647041167159693256239259560724735518609363844361465408296652413936377617352222360072474050396857626959653394075415942092369142999393184405795083848917830525258861158660561177628943737877723882887741408100668839943736980272665778063333023007017756690464280659883349699432799503350934288143398227210061826217620431929082499991751404197425860729273034062676253618005238161346011005624255021643968394192636900598197537259338687164926045427469278167549918760262661013364383916898174126918065985073513919155375390057688719002185052663597664662983137478623162844563668869945684432812985100601782570766485624660193078025790028364951085269729632554121241367368365989232247765542547339583268383036412672459693447218192197466775954534323107065496352806222084113957455912464967120835461314055634019877966727471492397969088276456770336996211869330871545492738910352625646963437359545593545215614170283005056431003668124508763830946645448705472478744334312705132244384608095003566844629829199724440333359600654568609771939906733614704983261249958694021589454200204481184104947946413267369991012802749351796809988405769629323069689951097613955154913242837502905574453809271631210605661620033352232129393772472156195366164678178842277541220116729514382107706117904282159482564800524778580245303787029030856193795958145160495348865474284961571777774161745674979672758586685686925984458882661420392040651792999356820994131400274192539653222207647942786563887190956736396572796603902904299837511587643582309319941625234930198734451208977210702699788762317984408711791568069717714401662733168152625173389108291270189639431609627468136799769260885347902632923586583916734599782312519320352224103334442416327057219538827506167998747073051311789288898720474034993320740273516196522286298021673594426336363270973589879338123995799442926671351050196147321539394900850934997022403549091167654008951349327636567766191902676513943109117316158183745450073301112785321511737081528676763961093013376589898946081156578789947513064433411335065027304528341175786410411524725058678484206320031261787867991644033144255405796734981990552665601887136641590437272839147262022538783548546802618666826111506688765782713293344751175420533656374043783795119268829784097047307553286317612747464810169314254002548996595510437675954241042056857088627215980236908111548180557197364405559190552324201253841588521332064596221992566618602655637513067968444761118862630093426720134585179883132178768874833538268230689630302811737654520547925338660376544625180957874485398439960938635244467262759124512971071974527410498062116867710174104920989220176557140708624705288474032105292271548434900146126773056729615958168019710907087161869000602728283863876125889932063352186932230957360419619790438722132799754852972490602853897591290153033536688839939356139763184361645194177890688115928832804821477726148505476362067413199795968843094788705302454217908071603834783511941842287578068313887273084553790348614492871488384324325626053188542259025925284118024150224201404004397302884988118830788707671201945846191012830924851703553376716161973883886165760294604781172166654113685210393766058985451660132488352096430802737738361427814550328200385079129092577194708118752090375373940187014721522773914647881562098050887063081936311021528054789860069392540959140821336289076745357719127732504534850309807423433657879123398983094881331583730073678615439589353278027680161536311057992554574967146670090080023497309809898970493550854179750955766910423737950737520327043045503191328122149259379359448083993943703080733061329987055011626370177807587457724063818195909789262194241853956943770858489446916575520826062919211528009316335601493943304558311687380065578243237564915816315840124974526758808130303631254633676089518273497203979611812069090661968836751355372735824930)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856974738307892383735677411696128,25962742176372263093350481607532035,85508105368150102447628187303475393256966192438789,25962742176372263093370273354128902,212690516010915964745421141548668558856,4437082995780556760633517317648,29856974733472189105285956805893649,212690515951494842859830994535776787988,281815159173344404860799690075618582046,271179956003212031039719917882912284193,271180037271499730046202059476307811874,281815159004974888111431000675795246627,29857420400348812579478538015907364,38944762012252443247195142530571814,9188963373917519526957767732428900237021126184,36348613616830967290882855793106473,34401264523347696187571032771796524,289792230989302851790598324310127549997,271180036964461581656105927390750481970,1125538956478426860066823263979586331579035883639283252,34400759437766595860423767918648885,4199373110760162767775937895991,271180036964461581656322212317681589817,271180767418438420582623331999615295034,271180036964489387983389212711083318845,10691910169163352806344408622477431478374183553507003211327,30506011848043777960028201499237952,265862394982954168886372903193915432513,253903155380965991660277197656091500099,265862394705648344612942549387177369159,34401264525766285696563237355789897,265862475835275876673440246468148993611,33103002145452433817909320525553229,1644360053834124849849055195330337825037906,3169280052597579674625787076189,212690516010915964745421159140854603358,4753995645838190659735691206239,34401264547527393171484336630308448,134472424053356134857178250317147559896886044696162,30506011848043777960023795399171686,36348613616830967290882857672154733,122688151150,4536115777825355249546074103410,36672854840491326993900825301065334,25963197755239945819331059543711352,3169280050826692261144004304505,4437082994599965161911707770490,29856964820280025507415978038271611,3723877189607836879129082044029,32453915507237153225034192329907838,30994037522091017821621812698259071,5397655544949697129464526446209,5516497788721093635854842371714,5358043881839388128300522249860,29856905399158139304706844298485383,4199313872657059819408840695433,25962752094399687139728229582413452,29856905399158139809178172284903053,244588255807733968956751694288213417614,28558900526089675536219141582102159,265863855375866753692341680591165988496,10259578839124853719101545651851771107510689427,10259578825830626402348473134475019734632472212,265862475855098635551324661907005349525,16415090826825700055807891884417406953210257047,265862476172011286936547585587996532376,1643327064997196478836894500729042973174178612033199770,87588128273402520507124119655136813270384987553759181552393885,64492231501395098443422,62721344070318981488287,45110396607160740651623356712459936,150883524122283533243702548859871403681,3169280052007283877461758484130,2003795266946437167721850401438327643315875,1644360053834124851059899494347431228939941,37159692092102476203906832300875430,44542112798440445962242664922521255,244588255807733968366131609368006139562,114098216619,29856964820280024984954437039988401,36348613582981044467807019990556338,3486192700884326138248160091831,108679582387248942639363106292808206479808244286160801813339840,271180036964489387983281088936362647233,102823141059,24130462662916104515560362516477443636002922180,36997412993723163165631924591140550,30846685390612606852807,289786876145961771415217476801295687368,31436873228929464901322,1644360053834293268940765503536097023958733,244591987919657472651088220818773548750,7716754821394196159940517170589131175512514258,39593719909542588444285720059879123,25532906195880575082196,31436801030597938618069,33207904797183890267862,33208120996354283118295,33208120860014841274072,37340263730857307119321,33208120983160143584986,33207904660844448423643,35569592367010187681500,37340479798086304636637,35569087902279271030494,33207904783989750734559,30846577304221549960928,32322425044052719804131,34683608285487542410981,25532834120694351109862,34979152441463406173929,34979260527854463065834,36672854840491326939714692990803691,36672854840491326993900825030860524,29665913599521821662957,33798056470364287508206,2177940749988112413645503076523699211869936,2177940749988112413646683830274003208511217,16876678303584638862681355028274930,319035490681676628510045789747369582323,303084186616800300898057299273850658553,265861907927817856972708107699985325818,366885183194182940403309992635133435643,265862394725460219911625157221366111996,19148843016443869053687161038675709,10170375857000772697545489007246954660583022335,319035490681676628509307166423131987714,175756099038706969950359742076466681280298733903620,364889393693027086688404857446420029189,36997412994931203487450418257698566,4516285765540217175348414258953,2945613118031562861730515428536495450464010,30830500683885788332508126117273357,28558900518838481963915583155085070,116933333969616434252208668891460359412122296524560,30830530399284353119635293014466322,359572319579349105842389698361596419859,29856974723800044570458016686972693,1412918410965138378109430670095694985932200525997809430,271177440786321753299694849295800606487,29856905399158139809123199924838168,271180036964486970131641859677476364057,271180036954583449817358817478283370266,32454083870705731396463146419363612,1644360053834124854685791491456983064059679,2177940749988112413645503184742046965014305,3169280052597579674625787305764,138253991913213185178547718289151762214,17850580627670784019371763130015527,2337482280554747354984036802344,2337496788550026446072191754025,2337496788550134532463248645930,2337488326069397230059025702700,175400535984487510605502791084166538251583221243693,2505848170378668872755913006894,20528027062451702244878707438755631,20527967641331439860103998721335088,2337496788402452493482515341105,19148773691802555110586853605613362,21410000446362891865177235560117581748768448307,18256278336133659118347871094153015,17850580627667980114272559278169913,2373971310124390039708249346692825772105535,30506011848043777960028201499139905,1383004394292594372637494593432637696275082399397289796,29856945022911246256150563670892358,2297891170954439507351533887309,18256278336133068678422324312645455,227991739753979235498165667515899092595048745118509945759641992372652704636757,3308021213146746176318850146135,1165267732809548664972158426860177503723357,11240740847792243572375221061322498833145831271,38944762012251705233330202360160104,36601366909707159379821,304674101200973144989671278,2297891166231496493352251137905,149555026204089692279617155246125064051,14766861978683496995056808726372212,14604602701854283631665230179213173,1393946130583682472150159805107421611401079,140912772155917445544584041270301302649,3032730056099158030775417369075839721381756,2983742023496489556683610820526993813643134,1089024547931304849530804881727475162718082,364228999129560476854984011798878461827,303082807254483672967139746443413790596,200600065679593010927202167129755832017164993929095,25962742176372263093368073793871758,167499036318967079562135446008051113876,2941500292524812669686589693846,3179184780067605682467221544856,319032975336047842452453855413989384093,1225162751573598131162874782018080638345118,10036538689453750329834217943390246419464560543,1400956020286597831567761890214822185020915479753629601,29938936276057447385418354583805860,10005052861550576072360632763586792032583479489544934530983,25962128094038233149460105430835112,21410000446362810735540029879471673371051794349,1532670932392519310909258068213739769268692940090875822,12555640278159518194968642094876280832049114029958831382449,1236055111683270488197654453512067244203957,304676167236186241733468086,355471974461750203181142512366020828585885791744917709058248843196,50623845237573856667326811632480870055612451199365478482223046,303082807254493344373696663476811440072,4050774360518389174611678437322,36997502122987254053606150090891211,396253223571527295982447515097172445846491952817903605997690086174550687064012,13462805794584272093750813947016186719743396006410446282702,271179956003210821818590253090073223119,696982703249530632379302564494452538515409,140908553404766791459242502928016515026,33103031854804450847416890883317715,2248360270018290800717692248022,82219324944005122702001919436882086824392788647896,319035247015451933343945585107155918809,2613613838774337763069360065053523897327579,3023791932186508961429147658832181443855704926411621930777583559812666006077808609,29141915903152221032009335919575553375432100626674593753274600877173792347992632172542,297767842739161255146694105443000655871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11293214290966298795888556500835560158920603351116657538020729207385680998112551095163018064002533440830744108941884512747880664160086387376435469422478447716804564546400096410154008432997004035212004780979383609330479543757616542652986176553697521242988749807695564103458169688943020731969076616065137061762861529580418537992051974839423568411145370740716542150623835897307726171288057319432459702599753980836318874226580371265714299052448950729307458033663481614152726238339607982864934028498091667457812641891313009230297682629652956877137116837535729226096978634237793855090832336513925024917254898156067262748129364046782118685192302290626117715341296103418875608245330250651157233841530498509701597810428530929794407462412236163549482995596472381301470300297462472708484576321347045492078780816696768903227791164282496770131742652085149613467913970559936651019189894134167495404448540765120660431647579376178855698260563450899361963251688617332216682460468629050943320933592721038219618750581335864755855612937290317368460129442446597980379166625509554252020813178098397206221368648159833416776794087461696038459036861644028967744747311699650309352807759528276025594783338595454062892202027022369990317898597549728391613705728959135983655222394739117282062099007755973921400873264386069308274915084341492670996299897645160422418471370654564976748550103171216341196590402590930311880941877514706251398279482464649814250333516003687097312246551748190329533247790829632338214347904693042811051662817841837096866103358608153940754357575571732219152268480770162971986766312795885886592323627078447054469152453271334491905246661632910567303491566348196111146439785267048270628204674776942890952802779144386854038083150227681892803437304767307250872778304412505920731534815626353708493992158276497720203888941695468859633117493843485178822288415207261186508661726779232121995794171870106799747391643173043011031493825654242158315733726458251986561788934486343554150985979387935947693358580147587258923945335592742608191990889956665065309407408860564792553807427225888553560268175382475373432768415628213121368507287509356103155395056681657741717943907208637472946180675838104682037834693272897475765988715850241301150159308575827131458495147672280380105601909430861222434863395668079814120209997739721180303198106212679057662336605170862998736170199988272816908960834556174187419787361762025141960733231952512495345790133236583014476911122893400224348668617507877680816132289545187714609121364546807184160532647284528121961221420141522787547888212410739602254700374464202949492513723697978006176247559194702179018443415317920849474107875096332179296873339277160487349554462916944615218379948453125304130828710432528094916887962481727122993193291413411490925278730503731283490379993159955540970970379514599605225662335143745996080690599938681381640836322743915066561247406211118768281390074498637683098943559121187766729928237017030041330170277803169762176259988377824448755849835678389574199627587476188100318333424915528205652711798556898061307122906610104616086279933614695243106462833359052895273547948174273738828652742604981178581935332858164150239482054729529101686416692316380635569819059777306109100758440265033882305656862641006258759853155608448537875132534100691098910680329826105118718124858631461511146475828106924896704489146331874730242507112320913049270616589326728917439832113176487678614481367552427820544217347807253466063973737877196222250647740567284892442071023435512587284537827551868130657120814765786531514268966374258561696068892831490903147376957122568954871681703468196908707695124530087995642119538665475995028683413393877996238620107934467963887754912737762323943663651500014024234122326942386588968014510509253367091992917861652335253327081569561287224083990885658355435780335493602660108024226709655361408048340556238094931977275779520543941344390667002655907609074169517645866690376942052520509688579872427434927531372727948849212719506487523541127161143068455218032833547865072534752519198963583863550669195069136032278849520125579513341539510120012085162)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1436808115703071458005745181532362136963651424433577985,18956809556914932354425459292418501417097601047,673540708157214013079632609303976355895014729143918619,53008836226858367866963894446625766647732541438997664376011404346955243557,1075146929900606559314570969083132295188110157677225143038046878663306894042661483108903772936063446261823,1165247794389572267480072564649413007810628,10036538697429118304543713180813088784367853638,789893213976848528693472801207248040859885014066426465691428823114,1225160093847763387821367844063146607747149,789893012447447162495614397042752723952201685470487091985007616087,11770239292735098172728945991197003846673093949913727344736,1652772882490853132828760619576890879848625395270063873000017018692949777555398841,51025751501896625023198396175569206755559902440274001433993409,33103031852386599208192030580416713,167499036239734082377448082870540706069,2177940751367316266693816665352112299319651,18255951471602712281840619870495110,21409940550683245781172361810811812132835303903,11240670043142655615148938080450976320584163825,16020937708524718350797620722597193641915610051814566414225531628622833624519459488886811005559293,957920064176400335405481564874202647149806782604386815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 575019113745787969086982271317058961003774027295890986404709802564568732733857087126739234169169558195625225577891584406273339904043523109731593561355393009739642204988603788077279994012201941531865744589270910272316195730524520186353828983802582238282462677696418953410447483144932978513030204429920864959649764270711093342252392342115475159337143637332968917717353835674826008128284957582672481090031332953492276531912238946141068167280779331030776855315412758068655294294520602117194536002498397905763045585853344261361493818923984612032615473049852619292412367813515559854044559075879297986924918287452985186573507600150656970206667292634890755935752905553147572355017529944430021234688751618131445717908635624515704334173921142128384071268122991090124896141204609174258378642752463471928949903666268870418867900292307039680948904511032316658622367686669861520234016248068198941885110737691048016447555230107123696796470946930801033546149321214849826218145467574085427162405208958672033092115426811250700403891161628189040792616766471360701978904042400717742031450196763931527111857795607669615436049108087110571107473948740877296190311067195503579024426178322808159401671620423622985516849345329139377439741228233267721067479916862096991086003789932331114694978104548829509027622273894939301933019776466272214265226449915835996421909785826576973435873474090966841662112125632078612612614094956257672564829261920083165261160586373257224085509272296184221991146065488907680518754448823473051413923779130546407456113989182105379256253782407293941235989117399905974005443349540660248837392821507677117633520730453626458753871481000422203456002925773793300022854501736030856044494807540915532836950336457075882586899778596446825613803868711421310790249478454877956774742818340349379788047522444731514762525073205174562226996836323398826563986833931688623654104713540666721731588148452118377802577642244255776777646700492668029397789117528268546340315624284554505175399657530633031800549462757817239876220487694363862965255095530768839420052788376957227051434905876050650213961654169057176728534538413335415580586321966885045510155884580552663135324625166435635533575569965995881225832884137665426055204996080831500309888697402096350431358640784664381976273197455245968851421941022165769183009702356825427980527141261349117141762814725068914476960197039237555967373842278317300405899564314755291105565581042218566296308235712998578139615823894345195542038175688864452852370168646118682907234887293269438060055151531968197579092957375714286371872770724106206145755284313511989683077738596627665311414522542711169212433836784708556153940760100114483777713621409489090069260370254644258569329992163341565671696926342658363050252735620634278587153768138533911325525290872140359249300947197655042317710271664399770270207022814848953092092)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8965841583069081484818366458791246500974830284,16020937708524718350797620722597193641915610051814200949569659971070212952473094825405195132969686,131243521708234492729697030159453018533323458927224676325896418735018418569807914425521421075318154203,131243521708234492729697030159453018533323458927224676325896418731693482489723365332469436086376047612,5405851109423165731722553210552580989127054035054320623807120106071039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 483900465105015987054801283461786314751194872798169737797924462834098847591042536940106010089690146873647671724555558039640405098173773866417080870649041638563630742076095214798333390429483357985706096164473505719538791706239916306257296001955829762835704263478451843239157589880709983689388016031260541794724958571533700345083993372762908160386253964391910508514909149167038098027827390827414978750785370345048423108066367750470020615737495071997777052421709827589736243342081345462969515309612333013104847256007513606446940528601747452845664250702430986111116121062445165003694512335801772518209674483586126454680519636231937700082422340711113099490445459388381195403745784911918441317020935363333269015858591841329292082193668564954422291249008287929719911660738267665250192440052838425517391204685390331938555374229317247829104656499680034761138748625397202090964008124868903370403575299132712167844468184719270500010234664426163810721370540777890005427746466028767926596479029095840799681973916292140621934136068947408531707489658505959431239059525591471238046787226617908491328994203744388769256806894616228299284309802946272482944319887348753586091197570885694576611704726725794457145077544863504136547323142829058171740316245908336479614830126307037710582096436141586458324377407807453262661847485360408318504980707984670860332208057564913164313254610116619495424789884044249142712105523253790971715407143578203820007706646304858863580987401775238514811886258154458229130451342206275190792163568147148985715561168769159339761027823042072550321634948809872786831252557196123749017836898492556208790783724193268003026220183494091599547004185328263611559644909124049513202133516569122452036175281185098179475657989090282315562707476972399240861988012145750625431414898398449240884546614368346441541936241251718575916503406024796169244120234409856614818357768381848536256070788539709372638947855562208751119857394322778414215885382271242923830545185976795637731064088432869941824505221001415551463802975304079869120202275312667504439680581639526102263520908136507064189893897913032947726905994842265176685256492260134613124318102963488199715741755669082773479371761091810374285071286790563082649651170816608598744322841697291928828632164783623400483471852779277330068921761830550995680507175159411891024322065488931753593887175859884984699672473544480949980080877516597743141921058275347156797376508236713342980746708509523864720940203644114909529815736678918100234721129236409215136622982985439525799138252422397875266352545841430083330490137458676284194726414152401593774776821667389448595925138784586559299875874506173904831490201814539150091065008325871378291771332317738666744175244227421229256841329720584592505908909130699101595736190099190227193099254464197409169575966263972930712488958230900)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15421794621538115001197242956071211492538568371165175874981201290988691408249862333530,20121952922279871530287079330161756,4199393665450719392253900006494,3032726733029168568485735109558189020521572,28337225582264580809831,229802647082067619268599587572004588452253104391476053774539619734673881670760,45110396656728470197317215730115693,138253748573827632040485981406441776238,44542162316043345543011558702556271,941986006783628662852277970148967555540081,25962128094038233131441308874843252,27831022919186918395772176210436900930275901400501473536186714383584961656,3424326287143641600045187882622148680202646175814960797615809915626618,2060145019191591904061881328764,3486192702064917745769821250688,3763488853012987520906568311942,271180767438244250514482370692709622919,18956809556914932562407850881928941622910362763,13266502688049003564606722262290760831247995960821189026973,18824175867662126378718861611771039,364888988044835015278616128166884975776,4516285765835347066117178303649,10259578825830626402348473872416840277052466344,271177440786321753299694869087009907883,724430199718983462536237147103290228681294904914715821,4040897443360881755720910546096,3288099321908715335158465963194,200728275761249002707384825279825781957,30506011840787713978870835596469447,271180767448148981820602349378037621962,244591987919657472651088181234744337611,29856905399158139286692445789005004,25962742157029449979516414812234957,4991683760158568623783234217167,34400779250852296318503275804763345,25963197755239946611986586878256342,3486193907448782367457418847451,30506001937267399659799839384511717,25962742176372262967249692041454825,2177940751367345992971975923219193146123499,29856905399157844463046439606854899,3486185447329408450472574985463,265862475865002155865751830288581272824,5516518345920857878089835914492,37930847710032398230781,35374374528327423139978554136732927,8808056124937074326219056810935641108768718895693889130353527190497566162170639971317411600307985877861246213,29856974733472189105285956805895431,1742360707242464089926120551930101779506440,134472424053356135506245075448498780275371152811274,29856905399158139286701237050189068,244588255886965758543820866763934180621,28485177951590149629198,29856826167367962119804217923642639,29856974723800339267996631669581072,30505942512518736718875538816247058,3169277632975053031883506984212,25962603507745049926866827702445334,37193157945933307684123,37930559479656246519070,34400779250852296318503267751666975,33208120787447073842466,59179569208166747579683,265862475835275876230610102189967287588,32453915507237153225007773449200933,32453905606135280750779057419330854,32453846182594953243587034772677927,29856964820280025309213605378827560,244591987909753952336805178619580556585,32453915510862602157996980765730090,32453915510859945826850366590297387,32453598578867075655665925619197228,265863855375866753692341660768549741869,265862394982954168886372883371299185966,265862394982954168886535065734442657071,265862394705648344612942538359580402993,265861907957533253618979808002338989362,32454083870705288638567752871191859,265863855068855204179034262163801253173,25962742176372263093370275501614392,265861907957533252585763981490999797050,4753995642296253656997729051963,289791419692917496797961727574533383484,33103031852387927499872723498968381,79660492936467883474770346387822556013440562472254,3060312705687828901662594488121002218915904829941375480845633313154368,6147249642769612145689827091135402688626204114722762967331138578261313,4061454594611024887782038506582285374971605462862404536639151782358704810837517635,33207904783974449816900,26470738773792303852446314537733285060667893852727860119861481261591690708015678858565,18243142149101263254239512030790928213681382728,88065599347322942453250279134097735329159825696076,155293827203559825140271033760055067890560757409106,29856964820280025507431367442867540,17886357465129476995498776216032806687667234135,20771693258128516459573154268423513,20771693258128516459588547431212378,2505882019121206667235688031579,20771415959560749822319662706828636,19148763794327903555790870506218845,2466209906472713450907402610014,125340695066820666904153745401951333546862924794141966748434999097022287211010195120989555,1272167032451425969285095342342310351730804835870057847,10304662541233058949428265196561788,29856905399157844589162622336017789,34400779250852296318503270167586174,38944454999495332574027354762487167,9808665949225319182732680076674106003133787120304533284224,32453846206774059805589187406079361,265862476112590165051119548339342288258,32453915510862602085682100201497987,29856974723799454148540271345182109,4463144892632850238577248662192684825362638366778803725744,299516583611992548592468276478483936512192754514982297368848246205,949371670946581515652810291090099836378150227263207846001704978234574553310613207612142396927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 274083142172879635807837318452164227984143200256390863444609736306754900235183140530186180255054986884859179505502147564068835452564258684580588913140160477628806982985088044329622549296992797826836069434219205344518517791663978115304366800398091289051371524150502416953642238916295581397249223734926387752839334869198557077299708407740219753789636453406700350529471272681940925378243338592673541822171649235747657940116780940728071754211261259107341673060917673703392341363372784078811482857145367811732849307620039847046596407577158100177385713290363276046670840933797616312557557558917112424786957633302697505733333332426476266298771241258227126028937590793118507430674438335974675451273716447677649805300425297137168016436928456003165138444845504935539608438131104451497945128942204682975750181370404315872816360004558310978527502437180606859880856546717553481052503560719033809869283058184054006545062474384696119221651303247880387174570396381426923331422497914431256340449399725623159592050047682704803283638515990004121460418179466628625861712854524505006462491014755048310439812561046497674212559493091625534600799034507274246341926833517455064985624734805688387437068046260980725149934911981441752745154513907036152598813850383531920943621011050391943421999068123630848558367074129739624563144532032998373112096145524509773223628583930997655805288064879685275008012453293248567147085661650780007015670476565852674770222065583408518993054307472591800133399075307526181905121717800298602392700603858766641928968898610352625706805966155667121674377037159736767446024675735452244508525369553641711513496848618741728432555354767058390136800734407485377310145268054196806734128949440964274317651091423127957358367033697054795161085816439100756059218299607813185175591123092048332941773250457958140415178805587417914239564269738684955720785751628379592200595864427389672897891583005229826274408086465733016145628836957055812343690930313965230787383297031774148064622966018069482982754575458612832092003910252963123091042584148309928234391773277334821265265606788504445768090315828341915741960705708259606668259717958113024861119023650768968618339712517678674532958286630235287188200930351483097982414899414219171807598547697384523162356852747564674178960718653961640422897168296279902241446218656397527728166158253538020134649501429076923556369748413325949901440958661273327253132086124755161399855132088885651810947844208767266622788574100292944701987420676040086659666657408883877903141079772488901438958466010522645761698884684119836053843428481303168107202921070272682204660330391343294566795971387942839670613313489296086745261172594794096789784783340161992390650860284535361665064577021064750824960270852130553130314350882161575246061149829916806827340884832090478605811038925427158792891034441825846922019610640242738566686424750163949008849360523890242158600984097483368110494968034931068527321649997553688136427704053432787384930192292982078278559413331643262152311848654042071273444767439864883669907722418328252271145822567194836961117988611875882942503047371459506064904289008562123457153197943190440878844846645740784079601941881910992377529740582178752784354569492571256051825429140068732831773682499074632169374334725235767969902283781788515299057054067670315651317226411263930390844816768893873184954751297015583153756232169837183285344493312760441229397739014407101558712991031164208933126741326348814352873027340905046516977960696713188843919014889)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2177956700724061824173497184906018353063428,1682393943668225981469333563514610338811361454398594503440598455524188249712502282,1860289496390123328178712321330127194258640577212088823978638440869514255385765562,8478221253774110272788183344460071077946670975192753592166955245531159838593238162787974242215685,37731153544923278006670239240267047188457086338075359305825612155505311393102152304534408952022691249750714885992,1594620322626575964954100869029,7780116269235404036231487786191434840839663052083495333001950773764418348668813897328324028725132627925903342,368628377719335500410944402769064705074620063488074122550225414131,15421794618822139765328246558590604999066440152905735931195239788509319919749250000888,1366734175297431946929009242917874998814715,60186032319123908810418001603492625978124624694267692397131730437653768191]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 198827269100100168021268138088530540281510682340194964496984067106088090322361288643285244989313120857678614293440643444486823322301354510810438773734535846823337633532796213679852557047895051415218201724969345419976140704850431386572317568821009854641646993788956170372573071831481332968840442812524527133978643378499253873083660601140601955895514992901676392501786788871862316797782643855330460341939915230276610957325010215624753893050766117917536898813258595114374628175455075545343121874167093872932819406457135046891716369075799812824643709132943881771674801667070406596689476535914494935036322788563950662404962320181342901424977816414304806546860443477666021244447617267276108389454869364924308839856791344447853833945046380080151893326884619462504318584429645820968224697878755393887128854613451776365972494240466327219353442142171205158997748409337732928717865960438636982580689463430289967357678164333175397616493478264096349488139132027293423994544765959435797641640765131066255603156079147698515796070938102772067406636912409330960043101962050733741135930187919857460521665224016804272614917344446479967754940255390326049355204076738915812834387234343858938461930969344206548975296625710092673185385745904474190687165317740179739368345052674543726182017013914518078963785805007678568656956262298472524783631642811800301804908437243865787183889995650396753834710589549713161154138022059723242927694881510485680478559924568814695236594251840306016984485560651276488602432632245063609158377048920304507697322059667016060589620943770297869390735457271600417014673592390650392563554524711885592058108878318361571074666165938266056795187212372061470276901750417858687021802354130998468398982150861300493163749684156374850572244067392618866866387579368985096058037199607362841122063105158378751002128882769522670749457013330588778439438227921271795862449655388517198994626304184296487375987411275890837806265382661789405666663849231860925850443633349044826857061848634014066969604998216188477651310623010771688507457675743957056594579872656994652764207402249681860348735905449664365551238671649556399427676229563968538114205045970391903930148614987423841549471238045516415978061405216942864358843017307702217218517832841403857089304019600860253516463072663685450824526337687259450949797986080365105437638927232085427425583284090515410535275739576213720604371307915151347872165407346824163290100242102300004362182837683836706111873695262791301522345343129297099668941159627348272976935128717556140621336040290026026103891590396397823028523463722775304612840587743758767028230456751223235653623806087219201661685852932947442601846041750567545941741668721403238524975386189894840000093769546117694619955291368317795997843800404377146268751309483330666330150446621254014362567673957133445265420533886853947046539954947265096746580047253272518689585373)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126335341539593192473600227427753333958828575459106222105894009953960782688180405773903994,114988607259156993642561879448536852605,14036685339096487350910137164998783,16414290452125322260833136203534195057142376576,10304583255039596280149672106502273,10385831735697384044527094212438148,1257883698124860639201553131653,2386981745434548960166161262728,10304583255039596262130874476767369,14036685339102980784990061744203915,1238076657496294537207491438738,2228525420406020251993724528788,19554154458599824955626611087616152,16876678292701649848690133898373274,30845568350570460850355,28484673504423233202356,244591987909763624186192000229035124919,14037101334110782242777370192259259,33207904513509890304189,24942610376724702669007,22581427135289880062160,1911588587403604474133458987221,140912934811337505180836250700242757853,13470597561009150809586003898015605265544095969,18255882156631919289726452304980200,24989711405599679413222321401997546,16414290452125971327658267554754575744226666731,34400779250852148744550660891584756,36750111921336394295544,262359483833059698100775167,319032975336057515630780924444168268032,281815159004971260743586283215930370308,1713513346447682839760635177221,14280529863435858267098835233286406,30845568346171340597511,15421794621538114623728370131656511189225845260639207208668104607028731342766456547592,24942754491912778524937,15659733708020510527004126686488845,33207904500300449851662,303084186428627364541026205500344740114,148888221705976965809479565802021169435,23762162888793997191454,1350361405726922347851711104100805563230570,12282960395663125387916645427744884890069682123817863169839109101674513588031737371559050728286594,72151889094243864628375491111562952804218117708201090332631414183922714133437215453806103157786836922928201836934,7405641093360489883882465197357197040648943738854864071104,9991779311361426509055499837740075707781458374,12282960395663125387916645427744884890069682123817863169839109101674592818612841144888851003713994,12282960395663125387916645427744884890069682123817863169839110431308405155447090268892242590673381,12282960395663125387916645979911565746830633997185460106899453455943449339225260970877200374016507,3033293516637862810019400787147268529835897656778065948040427291027967]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 67651795786318716524645743559779497069859889022091414706856908159857423774462222775799067435770050663604917149135515770606559637187494324254945729146333377841082808896848713499508213198642128241773214156714718724588584700888366670026816561412592051754121888997537803183273616405771965557235340744800176676887220728045743327699874624075462770707298163447777341399746178903561273226119349728104947109963970350987550183523998973233413703297751178775319250402716630529793819822896803704350872853114719611577200565294151742724595111916920375506925335739057054195562894346755455707724249917729910985552475260953698516355480939063700440397183908812286032955094617830275546877684536701482996888377099622006690389296986119463502701176829292609734475158505812741165577324770012830293358964143885031872356476434070105951152624803428973728643368113795095157797081682879856089686346960113922286788922833818958972934106790355867739465500956250743422692693018493613252777090865463522030697127984301683785530512540710305281080630943441221216884620040510440642106212157523679073417095434544042275737647081847459808611450262527626086930722917034758993592895468862405418192654780176179764989163074490072058794254816077519768743661113175847594770720814073613267090035877659659777112297684389227825369761231210097388090782355091429312597359743788615087826709078901104310114868060932726058694509219183991667235487316272394242519895652088352161391043805194216140666506311003251344267648952617931432311575170050847285947014649004927315492335681726673796165493697320265870728104691572002823713995956458454302668009112238242431835904058280325457483817067652855348043118542099392146260294711271259798606350302988660870362028171180666564772894056465237665469462989392010166656221990456578112474730310118819505055086739106131924299778267394402483642650681644207112068555728420669039735434382410052668153998527636346102178125169183094600878623088996907391967443443500420315596396866679027903509849700167369628233082245893899124643994707176937153677830905240757353623700822525474613518314454051193337415798258232459003088102422583495656558269284257508899422191677879074990328705368734226570422711021861661370209405410507639708726737462213798140603901761883753814733470026673368725083742685691967986144046408931919555591012636919518231150562113546932848681910815185109630209740982991537995906689034373461580478025517175746705469576193555527817170591855477451525133069292242941739941179954391705013191873551832560817726745561878967153880679727865189632069011579619200232257242355139424661088616536524059687367514354772823929691216476271219191808160074009470370675510341932807116533700860927950059119649576401538538054902609749635989486122058401107329424898330800720588729302263669855813654292737525464789095242294652036955192264149824232833310711055898084186759623122912312260490269690633307811900707893613375203623326609103705624999085518507940793002989598733119126671626532571728751698426190916079619506718407794631310328503169920262851736651455757758530609080489205375738825950064162500659077215739647074848012977714855018739652383339297864371650759066104186650793384464522095168273765751807941844081975104317404154857371502797337187387444480530280340912381558178248749408348508704017057468973235136315882543296010256235392302886962899752592289916445965623842006354770523785452889778314673691595973)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28052081000227866985596892754869716564184290207978620945232151708688296725]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 278 s13 10752 (Replay.Compact.unpack 278 10752 197578403842989890031363951203766668458438049073909889210924085405306559733113784485720022773214720975664647679700965731643882290570347617665485255848205409863517832819222271531469801430237461961268495247176196048304036576565576166725567171176630699250967670155802360594952624201785861404626952770163302092875650362318389902492064432557364071248623487008648321198893943731028011446295153368470015660262547251767351713563765054263573374990229207443606832283249301753771209143335706690907131099473885132113751423722052898060869886660498024784475925144523847278389543238970327066171366805834502671890821742247874427205199791802199997238597757609700669820628568550602872441823812492974863971654299164778460410009359917612153152246848822587024443491480738690231524807634007781328846455187051929498951160337504569559359309359487376856190725609189392164261555633387926393843580994521181179682527285583562669389538368475958913098515149186655813359819858353839009017397680731676754605840823442210509802507482359046779265288451975681198125749345516544849465247033689389706418034291517089816094248387484246334021380899909945771395024501857017862704555640984954684523431683156877745994926595410880418163568887871616176499350872631492484316051805879352468968331319502752552848141093616478500709918634218402771003205524505148285671751249243874141973436211429413226725426294913904386494705406177968376291361524922953691254813424847137599932433984338714410643661697998354185713140358293824635655810863335445325446936627249411757222617278532844997262646652592059771560342901967188670939976234448237672209360726173677)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084469863708097705257218522233058336888695867848511782920 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11029
  rw [show get s14 11029 = 32566525313674753300084469863708097705257218522233058336888695867848511782920 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084469863708097705257218522233058336888695867848511782920)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b49 : f 49 = true)
    (b55 : f 55 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084469863708097705257218522233058336888695867848511782920 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084469863708097705257218522233058336888695867848511782920 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=47 ∨ z.val=99 ∨ z.val=110 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b23,b49,b55,b56,b61,b63,b65,b76,b77,b86,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b55 : total t p u 55 = false := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b23 b49 b55 b56 b61 b63 b65 b76 b77 b86 b113 b125 b127
