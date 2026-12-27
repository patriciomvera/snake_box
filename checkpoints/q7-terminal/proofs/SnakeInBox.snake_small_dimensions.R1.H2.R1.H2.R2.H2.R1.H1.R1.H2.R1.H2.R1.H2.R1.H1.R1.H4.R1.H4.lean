import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 37933755179011)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 43433863553039))) (.fork (.fork (leaf 44535522664463) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 47832447000599)) (.fork (leaf 31339772583959) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4260121) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 34638307647527)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 46734412161093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511778662864833232900) (leaf 44535388905541)) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 48933703852041) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 822053845287203943693542834188) (leaf 53332555735117))) (.fork (.fork (leaf 4243789) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 44535523155985)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 831958574084535202057401466896))) (.fork (.fork (leaf 831958574674898568059919368264) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625522710)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 66527500509225)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4276585) (leaf 67627146567755))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 65428794531939)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 69827109511283) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (.fork (leaf 70927023808631) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243663423))) (.fork (.fork (leaf 69826975227967) (leaf 69826438225983)) (.fork (leaf 4235779) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 89619124215811) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311090339971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 78624276406403) (leaf 91818415939715))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4571527) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128106594902153) (leaf 4424073)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4456847)) (.fork (leaf 4571535) (.fork (leaf 88520417992721) (leaf 88520417943569)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4538773)) (.fork (leaf 4571541) (leaf 118209782145159))) (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4538781) (.fork (leaf 105014166282395) (leaf 122606352326811)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833)) (.fork (leaf 4424097) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 105015105871919)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745903)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 134702591025301) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 105015642841143)) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (.fork (leaf 105015642742839) (leaf 135802505322551)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 4522425) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4555199) (leaf 4571583))) (.fork (.fork (leaf 106115557171361) (leaf 106115288670369)) (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108022117865006071876)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 128106595147973))) (.fork (.fork (leaf 119310502125705) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668906121)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4506061) (leaf 122609439695047)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491791)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (leaf 121510599237781))) (.fork (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 122609976631495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 136905775325399) (leaf 4473303))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 1183547452611514839356069363806) (leaf 4407775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4587999)) (.fork (leaf 123709890961569) (leaf 141302345474209))) (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (leaf 132507191861423))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))) (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 138005018534011) (leaf 1252872095844639916863203786938)) (.fork (leaf 4588027) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084220674327277207680)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 8 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 12080734260)) (.fork (leaf 13422911560) (leaf 15033524320))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 9663832080) (leaf 10939924496)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12885426195) (leaf 13422362643)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 19 0 (by decide)),(jointC h 8 0 25 0 (by decide))⟩,⟨(jointC h 8 0 26 0 (by decide)),⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13825064979)) (.fork (leaf 14227767315) (leaf 14362001427))) (.fork (.fork (leaf 15033171987) (leaf 16107044883)) (.fork (leaf 16643981331) (.fork (leaf 16912449555) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 13423108168) (leaf 13825761358))) (.fork (.fork (leaf 15033720928) (leaf 16107462768)) (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 0 38 0 (by decide))⟩,⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩,⟨(jointC h 8 0 59 0 (by decide)),⟨(jointC h 8 0 61 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13423370312))) (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 136353267253326)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 123159664394326) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236555) (.fork (leaf 2433163) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 47 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3481739)) (.fork (leaf 3940491) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 24764350480))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 31475236880))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2236435) (leaf 2301971)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433043) (leaf 2531347)) (.fork (leaf 2547731) (leaf 2629651))) (.fork (.fork (leaf 2695187) (leaf 2793491)) (.fork (leaf 2809875) (.fork (leaf 2891795) (leaf 3022867))))) (.fork (.fork (.fork (leaf 3088403) (leaf 3285011)) (.fork (leaf 3481619) (leaf 3579923))) (.fork (.fork (leaf 3678227) (leaf 3776531)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 25 0 (by decide))⟩,⟨(endpointC h 8 0 26 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 41 0 (by decide))⟩,⟨(endpointC h 8 0 42 0 (by decide)),⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩,⟨(endpointC h 8 0 19 1 (by decide)),(endpointC h 8 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 37 1 (by decide))⟩,⟨(endpointC h 8 0 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169747) (leaf 2629667)) (.fork (leaf 2629795) (leaf 3023011))) (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4169891) (leaf 18322096168))) (.fork (.fork (leaf 18858967080) (leaf 20738015272)) (.fork (leaf 21543321640) (.fork (leaf 23690805288) (leaf 25301418024)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 61 1 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 25 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 30133256232) (leaf 32280739880))) (.fork (.fork (leaf 33354481704) (leaf 34159788072)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 30133354548) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 19932823606) (.fork (leaf 20738129974) (leaf 21543436342)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 25569968182) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 18859163712) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 30670323776) (leaf 32280936512))) (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2236611) (.fork (leaf 2433219) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 3481795)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4169923) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 29328212040)) (.fork (leaf 30133518408) (leaf 33354743880))) (.fork (.fork (leaf 34160050248) (leaf 21543632974)) (.fork (leaf 30133567566) (.fork (leaf 32281051214) (leaf 33354793038)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 34160099406)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 30133633110) (leaf 33354858582))) (.fork (.fork (leaf 34160164950) (leaf 18322554976)) (.fork (leaf 18859425888) (.fork (leaf 19933167712) (leaf 24765005920)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩,⟨(endpointC h 47 0 11 0 (by decide)),⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301876832) (leaf 29328408672)) (.fork (leaf 30133715040) (leaf 31073239136))) (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 22886088816))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 26107314288) (leaf 26241532016)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 28791668848) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (leaf 28523331708))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 37933755179011)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 43433863553039))) (.fork (.fork (leaf 44535522664463) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 47832447000599)) (.fork (leaf 31339772583959) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4260121) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 34638307647527)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 46734412161093))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 802244386511778662864833232900) (leaf 44535388905541)) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 48933703852041) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 822053845287203943693542834188) (leaf 53332555735117))) (.fork (.fork (leaf 4243789) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 44535523155985)))))) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 831958574084535202057401466896))) (.fork (.fork (leaf 831958574674898568059919368264) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625522710)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4276585) (leaf 67627146567755))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 65428794531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 69827109511283) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (.fork (leaf 70927023808631) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243663423))) (.fork (.fork (leaf 69826975227967) (leaf 69826438225983)) (.fork (leaf 4235779) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 89619124215811) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 78624276406403) (leaf 91818415939715))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4571527) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568)))))) (.fork (.fork (.fork (.fork (leaf 128106594902153) (leaf 4424073)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4456847)) (.fork (leaf 4571535) (.fork (leaf 88520417992721) (leaf 88520417943569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4538773)) (.fork (leaf 4571541) (leaf 118209782145159))) (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4538781) (.fork (leaf 105014166282395) (leaf 122606352326811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833)) (.fork (leaf 4424097) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 105015105871919)))))) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745903)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 134702591025301) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 105015642841143)) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (.fork (leaf 105015642742839) (leaf 135802505322551)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 4522425) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4555199) (leaf 4571583))) (.fork (.fork (leaf 106115557171361) (leaf 106115288670369)) (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108022117865006071876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 128106595147973))) (.fork (.fork (leaf 119310502125705) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668906121)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4506061) (leaf 122609439695047)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491791)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (leaf 121510599237781))) (.fork (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 136905775325399) (leaf 4473303))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 1183547452611514839356069363806) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4587999)) (.fork (leaf 123709890961569) (leaf 141302345474209))) (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (leaf 132507191861423))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))) (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 138005018534011) (leaf 1252872095844639916863203786938)) (.fork (leaf 4588027) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084220674327277207680)))))) (.fork (.fork (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 12080734260)) (.fork (leaf 13422911560) (leaf 15033524320))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 9663832080) (leaf 10939924496)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12885426195) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13825064979)) (.fork (leaf 14227767315) (leaf 14362001427))) (.fork (.fork (leaf 15033171987) (leaf 16107044883)) (.fork (leaf 16643981331) (.fork (leaf 16912449555) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 13423108168) (leaf 13825761358))) (.fork (.fork (leaf 15033720928) (leaf 16107462768)) (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13423370312))) (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 136353267253326)))))) (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 123159664394326) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236555) (.fork (leaf 2433163) (leaf 2629771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3481739)) (.fork (leaf 3940491) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 24764350480))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 31475236880))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2236435) (leaf 2301971)))))) (.fork (.fork (.fork (.fork (leaf 2433043) (leaf 2531347)) (.fork (leaf 2547731) (leaf 2629651))) (.fork (.fork (leaf 2695187) (leaf 2793491)) (.fork (leaf 2809875) (.fork (leaf 2891795) (leaf 3022867))))) (.fork (.fork (.fork (leaf 3088403) (leaf 3285011)) (.fork (leaf 3481619) (leaf 3579923))) (.fork (.fork (leaf 3678227) (leaf 3776531)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169747) (leaf 2629667)) (.fork (leaf 2629795) (leaf 3023011))) (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4169891) (leaf 18322096168))) (.fork (.fork (leaf 18858967080) (leaf 20738015272)) (.fork (leaf 21543321640) (.fork (leaf 23690805288) (leaf 25301418024)))))) (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 30133256232) (leaf 32280739880))) (.fork (.fork (leaf 33354481704) (leaf 34159788072)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 30133354548) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 19932823606) (.fork (leaf 20738129974) (leaf 21543436342))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 25569968182) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 18859163712) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 30670323776) (leaf 32280936512))) (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2236611) (.fork (leaf 2433219) (leaf 2629699)))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 3481795)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4169923) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 29328212040)) (.fork (leaf 30133518408) (leaf 33354743880))) (.fork (.fork (leaf 34160050248) (leaf 21543632974)) (.fork (leaf 30133567566) (.fork (leaf 32281051214) (leaf 33354793038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 34160099406)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 30133633110) (leaf 33354858582))) (.fork (.fork (leaf 34160164950) (leaf 18322554976)) (.fork (leaf 18859425888) (.fork (leaf 19933167712) (leaf 24765005920)))))) (.fork (.fork (.fork (.fork (leaf 25301876832) (leaf 29328408672)) (.fork (leaf 30133715040) (leaf 31073239136))) (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 22886088816))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 26107314288) (leaf 26241532016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 28791668848) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))))) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (leaf 28523331708))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,36348583872420101510567642270797832,249914984625695158228834904699001540618,337644439144631823594504201035474407437,305741587804228498985678562294759821327,186104251986539797038821883895200616464,204715715923834479875035254791665913875,180786690887054981592196098807461842964,38944762041267400733681391961640983,180786690887057399296261342489443831833,252573765106100831984798803976665862172,180786690887057399296261375476134842398,4536095224758256227553485590559,36348583891762914624401709066096674,329669314529127012267222960764056244260,334986226631124635566015799560618381349,249914984625695158228618696732784168998,36754123136655471211105567013670953,38944762046103104174287087970193452,22717804196366732980586534314741809,22068687851214777970012097658523701,281815159094122286975633414628268478521,40891873363221060489675871935041595,233962301564917945434038904101108486205,204715716399240931661029344854877540415,186104251986542214742670987781759832129,196739373710084838569004015051107209282,4753999269073820604872522731587,180786691055414826934773596026428461124,180786691055414826935007800800579948614,22717804196366732980586532435136584,3169205089899514502266808701001,281811994949073091083036218040371122250,34400878286054996355003299541553229,334986226631124635566015735788138664014,140940972112,110339657810,2439314167801031911181859215795346656301141,297766625527204496884829708158133866582,281815159004971260743622292214492958808,337644439194149424428049649083057311835,41216362200273177183272971102195806,337644682622678749505226878858565652577,147387617378,111951056996,42269670743487100654289191162679398,146314006631,139865002088,86177910889,149533528170,136650199148,20122051957483014270628282619662446,212692057483959033993285391561339703407,212692057414605377573633345066795798640,310722272073888647323062387,310729355623630548272943222,129667797112,146311647353,334985983202574757716887362800646361210,281709381577642519368962174,3723878398533872701730916634753,30506011848043778176203174583111811,3268289863133344097525284802692,304677643984648196863725702,28337441763843861024904,28558900489821458316007685877665930,34388352219162156208268,303083537579696611855188474320744878221,212692057929625910616795628322530791567,329668097554835392535778668967513034896,39674790119581311752153971198857362,3169281252668872079474821173395,1687921509493019135519189357513169085173910,25962752021863400093065534578921625,25962752094399687139706233443356826,212692057335377215059369014069516308636,265862476112590165051119559366939250847,24016036828635119678110564402598049,265862232723678548598829126245079847075,204715715834702797636837746145349111975,24015571433298488652639064568369321,3169205088866370713557492830379,34401264525765547754731697400451245,180786690857339584946068513693184037039,40242836255903469238386607994998961,244597423595527731132124822060070867122,21251964278985277608125,119644556286174483091781704285918695618,10348770910942380658216731542611372671253450954,30830530399284353119650688324735179,252567355894381476621443718037472710861,3208861485626584720714412200142,12332903453238093325509526112276695,41216362200273177273388948142854362,4199373111202938668743448072412,1782706200384914396352170004783,33265310942300775141890164678824243,32778473654422589195156423413698868,32778156741772532137806049237897525,31317961906845500442008207579779382,37808808416699888321852770611728695,1782712243390789063004150403385,3723878398533908730527130325308,12332348817410587566824342495007043,36750328120510008365380,2545505771783886810379551609158,12332665768746270851842850261406028,2545508197900856370166179139918,20040823282645565698019474991583574,337644439194159098196006006725696950619,1505481382111040180887931162978,15659842680598024281787054619726180,329669314529127012267078777397937967473,165503895716224522584258376994270581108,1505441481507866366797620023672,334986226591504507318584238012697940413,50020360732590184926321473907912321838285638121488060166279628,409767598590451817187132237246346553668169783220360414639541031397,90986684556429244249268156847242632583949559370224,250678110812592001016712386488585417864396873901700047764484182849643506765465569930613247]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17449575040235110747351481033901462589415756926164972307158435999754245601345135742150239976269208722469679726528411603536240457184182099185196823839633131131995130339308268388729769728432613080527302245151205531815492814747739649459359868258102944434393741825038314359481425663528339309057464032069678268662308119370977547132210103902178574824039602160785596753780926920814592979935782021477266378642255591625235376931248587305519232252650310816259794748029743914032519206957550959631608910669278869278909305680220545159501900102587035826005866781453181986476892680409788706336200032302001354243615473056160085386630558838233642830838301477266165907467730348388302918578505066031323794843606265772787524049244717396573463289697598346513159306868612712091279243929638971346526186140281598136669770936543712756201432161731199581178585381730330698736070425196169229402343366355343187036565508113743455144437037830273274926003640110685064116194564117534296524705993207392440754315377655783895592693167091229904249467681681159074390738810781037514631005423293995597169375346682751262979941764876217183442367893730719938382004098125165120796746277172461355128256401202653990881275386507354355656414770785506473624024986608949828550679797986583889464796001020790119815831949225344966560452478177528453664552531064697655596565397302948749823235677536455419962969393697720137762900483955424567241893434858915308045218510757587663238894418955956673229242976253477616428764827985626569407969401771055348241882869042805248430883191172608806937128658266630261079248347908324662551530594685288807205896082524870036274512534951412426538291623882416081613920025698689589338323323971513419353812899945920587895504343896437556863242677817375705317944150771112277974702393670910664129731255093346669276496478141648863044871948213006303020076129968156942377698897764764771354569012134732011188674114361408299025330517443321575251149311982838606971604541330400368615916839940677909487374132829565578540323985752101353579645599952220203092472158746933732744271323397635002364313487935659613586951434965644313574970271465932332809172358321378174269139033145602125785563731775541091740947836999331561238376119562497440958379957430797322679402194339357905437527318038247235097686899300247876441743744123577046100913874362775810989804083811228746476173140289562911960241238916619529391050315441385872152427288205158386460501329985858864717607188827410128659709988853304057556953783438913494245895660803387197019353091904452740440545462642443588425869095594614220107682059265141938287101308611617963624560799520088222095201827999295490259719190000801608492689086378991641983230590413835491580784129803979054902947923082176053534102341355209785334919530449038882689321762272410711033424120266539255083714937597489956481749429158262467719078107613035428378863452264393580763373020253342622769204003059369331263782365937903786035649310944000426121920085066331944280316967409777905926301050600989674920801178099947768376179474011970884210136514281038190513055898015233134145438752598880877706281367938963050107435866030842086847703912461251285391227636154255913699517344777547097096521832233311024176157935295962813502175064057711408914228725148663830448485627731153794867135577276306417823711703724091028872876632719629845741547527595485170790)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22717804197567836786166188569006683,165508926308408199436049346892853777043,319035490681676628510171989515533554454,6155247453575660389152520690795822276679313218239310435102,297767842154862020708585894520412967715,35420036694237241774895,421299590461380414146933105016636974205236915108134103645748827135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 43047278815182725093750070837115614676421287457329683218528798964993712862038310737767163614728315745546027288898530491826341648222792802295710289576159107068068483320814491168374380336048304057495525626308446900971418381661416515888888482290037204013056947263400592009091179181277685938664042653568342439230134025141947131729822129665726611209049755423118361823152345184144990811085171597066852484998422596516213558774302375480653059893923651173526891765911203467197062732628985462818396201285803116316279266821948826181054722958382263007012438249332362290065846948335416658784546463347127249590327890441064637986386861864343670258299668738465681771582241232257522633944176509078057986813700005598865863376509302707731715741469559719868649427939162070309008284413866901560095796567515235652107312925939572550432282605201785495342273743428170597848791273834845991147524229249294246313521179622314317052182304060865244287672800357454243786053089734530909497518234859106911149203503503264728316965518913347024649601696277620514993905791765853126997675635240060606795260752479380538291125137159857900917655926676353885472811571087800354628519184496140734373301627285751683280748293150242700984640209904536381954776520422112310275881888288274438539518200833913004134322494544963346575719825001167998909558581175904627944002750166934546536476855202521593673678676488618245008784666944456883253401066397038416479329579789273284223831434543600423600604576924471114309912861802255470096870871068750726803077210343221098859622348211661200300704056475104149539451259744301323898490415136755744571626098842755357347124149343090008599656390363277208077253283623349882683360222718977301687710975305158952183764508758172111565815004866854355198650895768888973889141438631887816620949524367682956220854012962423684360612541971945172792251495196256357797010287412832673428688095299713626583077683161249757601450083860616472302036900432166346390468895335683498523802401521932419632733226311201989729731197024132291017014382926936192997482345389031363953109265657332194307041075347476865224350727583606897375955383563247348771982576269876153096019890562611402766896004383089444572555150217127213672561445096730083248130928995702082498468022342295948501933503125931371172444090135672096542501138457888601228533082942652691308903986489475169452268235452762998785713733488684846820489287762597290636073993269543818679741925227810820690851913852871838741538263936878744742775321726818389899771644310354940226985947875095365205232105662340474629565135121861436042298372844133836717281631303476458082236028420173537429911927810570983261249529379980305145538284768921293564438279729759531982602340982046127784878056747206298141485232409470686729157463309502831954811922505405430424047691198918480205185513234507288552370854129921160774668280962752908380096)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [751372979860485321827331066818765517587503314496492552,212690516010896621932307325074059301910,6155247451017095756409496099706143290448167558127028376751,5934523216631897545218722287661325828012691576040091915441,32454242362093741088905258800256181,225985959678009861941595997354538439876,4912455596463784758257670165704,38944762041267400895810977473238217,148459853002,6155019963536249821004851355909139473289275294046048326859,751345210392608620727400963598175890784986213092791500,25962682735907564155164629111149774,17200444091763938610147833189340371,4437082994599965164110731023572,1505441477966001415057699869911,36348465030176330186136438178845913,79660492936459243168279190775188774686678399423707,180786691213871151963536491380830639325,38944762046103104066176506045404383,149533594848,337644439194159096572332202881644893409,35420036694237241775330,6155019963536249820998868693677414653539300640854816953571,25962752089563983807211123655054565,4952060006904763897976056321255,22068687848796335998934887491474665,42594189297145527381072347183256811,35374632025900666463176820036080877,4001278522268382470111868065013,4912455596463820795857493038326,44542568424457712653901311507502331,40242836246231324181125711494944000,41945152189828673927506035142104323,416363076617914997764791393537212502624982666956253239169484690693,30506011848044368562085525836174600,44542092968426389558421815418262794,37240425511111788205800804955297035,28558900526089675608296528441283857,30506011848043777671793419247850770,2373977959347879584934389398718513078211861,4476666848432088471460024292631,148460836120,84044997826681856538151039407935639937595235472668,5031294213457524220588436395293,3486193907448872446047302980894,24015571422417713554258430401975585,1481004570367263352856031381048371540399395,33833218411203021913760687714833700,265862475865002157194043504385235359014,30506011848043777960030392468935976,38944454997077333451023074685097257,180786690887057403723516010550748517678,44217812128272677170821680373273904,32453915510862602248077773164025138,4199373112531194322840518399285,43486615319706200879726026239841590,44461201043516497215909047388706107,44785719597174923942692203409282364,45110475893359959425771834543510848,45434994447018386152554990564087105,138791327042,138791982403,139867362628,139865789765,145238234438,145238627655,145238758728,145239283017,43893055861109536104855503377110346,43893293574614250444038524352697675,146310600012,146312369486,44217574414767962831638659397686607,140938351952,140940449105,142011307346,142012093779,142013404500,142014453077,143085311318,143087146327,143085049176,143086753113,143087277402,144159577435,144160363868,147385390429,147386504542,147384997215,147386045792,147385914721,147387487586,147384341859,147386373476,147387094373,148457952614,148461098343,148459656552,148459918697,44866611522084816285204971438839146,44867086978116139380684467528078699,149531694444,149534315885,149531825518,149533398384,45191367789247957351171148435002737,150607009138,150606615923,150605436276,150606222709,150605370743,150605567352,150606943609,45515648629401669738771283479991674,45515886342906384077954304455579003,159523262527675440884594720916302337404,45515688248320401180953658309940605,159523424806761728873311335728447427966,45191387598706732722388990407087487,19148456740462739700920832449975680,45110416416619516040888584421905793,44217990394058842542234905365321090,159526507950930367488157768059916391811,37192095212952838641028,6155247455402983565071610911033346925756930822484516771205,1505413674000315851896185263494,34401264526974030852492955592594823,25963197756440607443559670334100872,40242836246231619887554211526120841,26286993318058866233089087030531466,4001239836642154801978277467531,37159692081219635016118158491751820,309729758638744421663963269552419739021,5031294213900534324130001360270,2931508511770125558515583161743,37159692081219339868212979138925968,4555910727129671834804542805393,32291636424574613711617968346076562,3169281252668908119266956416403,3169281252668872081673844430228,4437086614293784211702045218197,4437010451524426632295009490326,4437086614293820249297304688023,30830500683885788332523516058834328,3486193907448908483642562450841,3723878398533908730527935632794,3723878398533872701730916668827,3723878398533908756916214699420,5070913132336882697309108835741,3723869935610413541557664486814,3763492480381300689683561190815,3723878398533908756920510715296,3486156430305742534773857850785,3486193907448908474844321944994,3644650234838872628229737813411,4417277155518394959670354580900,3327698894432680633322242053541,4753961791930654664802058638758,4753999269073784576075503768999,3327718239459457803828834080168,4516285764802221305012859180457,4516285765982939033117443495338,4516285765982939033116906624427,4912455596463784758257938601388,3941811461496542637806823085485,4991683760158784831759117456814,4357848779192263241168394655151,2931567749578026538715247285681,2931509719957967308410813945266,3248480404358026903089242707379,3248480404358026903088705836468,41216362200272439403626001102968245,5031297842006212819711761978806,4991683760158820886948710454711,4991683760158820886944415487416,4991683760158820886948711503289,4516285765982812925730270483898,4516285765982939033117445461435,4575694797429831507103957063100,4575714142308998702820923479485,4516266421989107470946063881662,3565402728330794740662689600959,3288099321908733349558586054080,4555885338949590164649665762753,4555904681762703998716461061570,4555904683533645479585176229315,4753999269073820613670764811716,4753999269073820613670763238853,4575714142308998702820921644486,4753999269073820613668615755207,4199315081582879438439014733256,4199373110022220940639400629705,4199373111202938668743985862090,4912455596463820795851050587595,4912437462133768681051288769996,4120135273887592216790255015373,3882421773158037992859834127822,4714346501600092891192249685455,4734189810298395324043813131728,4734189810446059357424277460433,4833217762395335503453114078674,4833217761362263787724288038355,4437086614293820240499064182228,4437086614293820249297305212373,4437086614293820249295157204438,3169281252668908119269104424407,4555904683533591429792578016728,4555904683533645479586786842073,4555904683533645479586788677082,2931567749577900431328611145179,2931567749578026538715785074140,2931567749578026538715784156637,3248480404357900795702069695966,41216362206317068411627154429089247,34400878289681773813847194585011680,24014927634359034497631122274653665,29856964820280173081383961145906658,40242687689799242252902669551703523,24015571433298488598595869039924708,36348613544294680262278551577204197,305742966938750860027394045238614332902,265862394982951749853871815225852302823,25962722379003041012127721604519400,4555904684271605314527447881193,40242836246231324739633639013783018,4199373111055364716153771660779,41216391921713714539212265485669868,4753981135186490356633856153069,30506011848043778176238358955202030,28558900489821458225922484426282479,40891843652658051479112226904380912,40891873368057206489992163032307185,40891873368057206489992155247580658,36997502145959059064354061806736883,40891873363220765035519318435796468,75275987959132319964838033264057550741677002921461,85507570030469993820345026951931635611155334534647,30506011848043777960030392737830392,30506011848044368562144912617510394,816255437956356820151664304670717593302690069339785824195614086655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 173717195994120354030648177594489708190142105925901946577152035240883552760558397076932050165774387687517375292801783975015641118443720988290754690231588577716115756264489570890605461041988571775977220593300455283408580048176760686575902499574320819141543345460554913802690795168442165655928889905718803865120973483522956825482526199955974806907734801692380201826854428505850998678174313545913107524619745058652095144843279501950304123303675899293928216127323048019541396205628485657390379912356301299502845927419947390907488526425404378813652003124377859159817041260476157775634664884512848792562031138530062356441454688903021233964526675121182246609506599571937654082095270691440574845740375735488177608182775298684099336900289765150844869144233875238414925676538449787867993384613470102375121092758746328901675488408235277705534216161457041074557007784701000363346331965120379204645147061729874253022285932547447637016009063597330736961570001983833790974610580266152387159678433723126816656913302652123760747728222297971765647687343543953913447638661848581966507893773147569863834070510358522190652652179990942296622661260346479738627275976253958002659771012451552144322258583243261437437441280193766461811681981694390074293461779741871657932967573821410641596666437741561087420783704697614964954757347276779906716657401037307631722938400179740550334788562593090635938949873356625896714724668789103425779388066417253462297804743672119575624702798263982583308075420355748146818739296170867668180953701041747098906332957735661461898557751949624338890984260651579422176641138910737734266266189021005549016367543068338381827455581249685562242126348586815400659687192282990361535742935715764679143020258908007170874173594607465148754800948484096413925662664101670869418184407027867847174769764086733997606866695061599344790203101195176312724593980508578495570561878269018659837897906944551955580086711518363271281676911141245731181476310298815775203068442193818112932468792635959476654826558821757689400673645277069722261542548919316206001228648337284376963413260649939033400836967987950021693748620163240798151663369850695449513307300172714110091357457345813182303501496389369511607212940838752201682013962703146503000518932460088602865034369839958158335734043010231097304811478895341387748796351485014521372965438940988734364216414800266943129060674035092324162747162312357387668587356434683707129896598840942509771018236608255193781959040993581714959588153366526394927802421760077951084148186123529119594363594319761748324025368914247241977676821596018280227537372611459328658918365423739134774974069001201974389103490145733333266733949846378649023067436987678946457925588199252302101667400907405667598180060920684886848298983687003704700542022041192409869470179460132484081154986753038197662406611880044367803762944795139297530968344089337080213754468182315444899879086519978068115543110708136380321031360538510358215586152961988948778065513475010180448635383906489452425229691274808537321020886004943887431864841312258176103020601297812037197561392984317051300151516676037497853967244604856389131513436420607973029129208992679329265553009226379099841174753300916267657101007461410722863157600520903411391344544443295687896791130359679483758136791854470660420920348706823994629237479856823161002887325317875215478026720374925019243464609532373715329315423393151112537709183180364525377637342332813964210545832065533983526156097790254809142721653453665267941497601418947964088543020164562133393078900964230827945888083330165581977833103835258843906625064211335460545337268805445872656161902382930334059726592604389931682444037306808542937043120155156677976886401848396282610299050265238920902134275150365268797943739139106150924405001423976307737505528099664983498613068897930031873679808439957638631106700170929144012644873022846993528104041283034271249084821788592540293462741306440327386760920)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [35374939035030261663501614721930754,244588255807735177291915140219210864135,196739780002075858878131113176787588617,1484759992229295328477018051158059450253077572833777162,30506011845625926320801142173079053,305074134011438337128841744292856305171,30830976061325863755319075576911382,343615741612568160409747186292697929240,359572481838628352907392330193072395802,108679582387246384565439311781967595399858722047480149096109598,265862395022569459069324686621476656672,37321812696675042520708286523020835,6155202574516585540812355049533258839207030161288077088294,36997244631460116396829827500611111,37321812696675042628810070742701609,11770942771933746296432997688884831961569813430539111536174,38944762012251852933385782236812849,212690516020836410021178806148493481523,212690516020761455292052988652118087220,41216362199064251453774318968149557,38944762012252443301271329315493430,30506011848043777960030392469329464,5516526806482755459275999811131,3961659608259324773984574412349,364889393821759551409513062005471811134,36348613544293942338457013966607938,372864761796469046646935904367153878596,416363076421755568533957488977645265887514107243790423416812181063,312388539039925561306543380753816426056,38944762046103104012139907586725449,37240900967143111301280301044536906,25962752094399687139712835882325579,10125621908139062083067630774861919879709693518,10259399148764875065692265552726518547069113935,41216362206317068501699146976499281,4516285765982921018718397142614,32453885830526723783090145503745624,41216391921715633288841700593538650,37322139533397595678552304642299484,37159860451945310204367207345002078,366885183194205914126007423695959201376,38944732330706457938591391767598690,36997581374121130480728698708563555,265862476172013705378482625205320029797,37322139518890485843187749662103143,34401264547527393225536329593558632,5031294214637899650934769096298,92449970498403261689264237275154865040507854755437,11329965592705742302116361449866802615814821487,37321971167507623768772758745552497,168821191800840131848027118312841203506587338118772,32778473660467661069167947305031285,303081509101040877041981006692003092086,36348613616830967308897256181634682,36348613616830967416983647238526588,30506011845625926573037906215736959,30506011845625926320820933382346368,38944762046103104048166506657519234,36348613544294680244259755021211267,4555925234239507208155616024200,30506011840789484884347094132561545,163707095806940261822744491173639092439244040738444,41216391921714895220887385137387150,212690516020836418285482280756957943439,36348613544294532688325962169226897,40242836246231619437187652528805523,329669314608361220295993045049566205589,2931567749430542671314674816663,2931530272730134617810258925210,337644682622688423272516633379289798300,180786690877146625427060645501893613213,180786690877146625427060665297129739934,4912455596463820727671933408929,36348613611995263976402144514283171,22068687851214777970012093631698596,40242836246230734317731287641003686,38944762012251852897356984680978087,27927636695058674518328282908005013268621797345091675579151898834025952347493285598894,40891873363220765053538114991789744,30830520495764334128664042811561649,40891843652659379770786331343197874,40242806545342526317200218160273076,40242836260739172444787531461334709,40242806545342526317202417183528630,40242806545342526317239799772649144,38944762012252443247225932884711097,88431287059663199562113333663126607758584455468730,319035490404372015524014714357975717563,652583508372738039732870895018889753183289364921816765,19148842992262549350840910433326783,85507971509219776392542182685097958881253405595328,2337505251030925999026462627523,3054519426182400787348346178359408170997444,86177519301,289791500535351403848500148974770362055,3486192698523052831418128275145,28558890586300848794961913619977930,289791500574969112473386972039515608779,159517745345789463602844991597086512845,289791500535351403996074101564446774991,180791640716103037802978328794078910161,615378959296248039395661524,249905249059174629048298761330619094744,337644682622696886934710375181049501401,25962128096455789640779783964759771,40891873368057206489989958640244447,40242836260739172444772137492322016,110286520431518894177185045504494482933579164513816785898280676,13462710013611808217151497037671869543427146709141792855788,204715715923878005484186006542571312877,212686865177196978851373818865549481712,7400923369115981050262534844500032091759692650620798788935593358890742,40891873363221060201438898713958135,36997502145959059028320866741262072,25962752096817538850997489246410490,40242687689799242252957645939316476,30506011840789780536655439535544061,30506011845625926573000522282571518,30506011845625926572996116450416384,34401264537855839094671104567023362,3169205089899388377286107469574,180786690857339584946068513695331817223,5877887139399834095167569058277640282284994991622369881217373697218318,30506011845625926320801133582128912,24014917728420868575359661779752721,25962752021863695313034909334673170,22717804237470210811408946257205012,22717804197571378741176723944249109,36348613544293647100473243922863895,281815159054502161532197105640876185368,3723877189608053087101741963034,24016086405474498940258565040117532,372203474579310141894088338353777874718,329669314529129430118826156826532681503,4437078158896686718790319642404,3723869935610413561348873787174,24016086481643909323871688017057575,37322139546697403061859105378801449,25962752021862366931282223063635756,24015571422416532836517127920326447,34401432907372293315395946845312819,29856974723800487364426160070465332,244588336937373592489379103296399382325,30506011848043778176200975827375926,206045106139284562441307294615890335545,25962752089563983933305310782461754,186104251956814728986137381747525162815,22717804197571231167219736221325123,37321961263987309521768161523144517,22717804197567836786166188569007942,8653636594143071885992098474903933357184882505,37808808427581106160151766300727114,30506011848044368562078928765491020,289786957275600183955413381805773592398,40242836260739172552926703639762767,24989711416483701102559725712349009,34401264547527393225527532158752594,36348613611995264102518327780742995,24015403004542750683297541253535573,41216391921714895004714603023603542,1524566032273753859441949344028638220687195,4437086614293820233901189404508,24014897915335315691232747059418975,40242836246230733993472114470328160,212690516010915964745421141548668557155,25962752096817538760938691644266341,4555904683533627465186666747751,305742318060122840006759277675078358889,3049095516376232303599166139747339716335467,3723877190198438993646545803116,364226159017851685929270266100464588654,1377018815095212671564847581162046186099149934054971247,212690516010925636152086164764332398448,244588337016604173298076585511359911793,37322020685109933053746711951349621,6204293319849893417429793817512894948761965077322581776247,265862476172014913714006429475520649081,212686865157322237048653658938628544378,4199393661761154389335370635133,6155247469652178399792452791036334884524020817008028391294,170161630516349590460695502751419078531,11419337386788614214228180695774776784344160136,4912455596463262281318677256073,4209230689088692711951000246156,162184233775764140360870569237741705102,25962752021862366931282220647487376,24015403000915973224453653729417105,40891873363220765539929073771059090,22717804193947110417871014550149012,4437082995780556760637812774806,196739779833645886687998519554443843480,22717804196366732980586534314547097,2931567749135250637747737106330,717515520338587668906927355420782432123262434069992700755181082526,36347989616469661018706706166716319,30506011848043777960030392468412320,40242836246231324739686423089125282,40242836255903469238423998906767267,22068687851210498055109441380161444,3723877190198438969444136556453,1137511577891686624730932940520992638815472457087588262,30506001937269170889537466087020462,30506011840789485172573072236779439,38944762012252443247195142530570161,196739779348363719586352536799605430194,38944762012252443193167342312888244,34401264547528721481181629229078453,30506011848043777960050183677712310,30506011845625926320820924791429048,3723877189607710771739761481657,2931588303825807262225699215290,4912455596463820795849171539900,36348613544294975410161736666748862,107672401642208914668847549764440535324932992090149148984907716,9188963373917519526957767732428900237021124549,180786690877146625427060645504041392070,3724019843740301400874963179464,13732644744760477662857886165045544297675492750495447062474,10691898205311128026979227215259562333936097778129074493387,40242836246230734389795478748698572,40891873363218994328232227413596114,204715716191277889673106604438822950867,28558900526093217473210867515955156,87588520700018228645914334544618897518685104353560840748439509,281812644075325390720066467934923659225,30506011840789780482614431218178011,957917871879097840696426147088698624428615961395861471,1305153123558599692064260925846475610854763935309633504,116933333969600480352173641170382078465030152787937,3169277634155644630609611986914,4912455596463658604682418624483,212690516020814649356425727430185981924,196734181581587359190634474882099353573,3169243775968373949579543353321,40242836246231324739686415571916779,3644646608061341673967591004140,14274088619335996136739944808491782799710492655,1676348235444394245954088388606550823215453091420084209,30506011840787713996911622384949234,24015571384941455868053897580419060,4912451970867007538901256017911,4912447133983083493446827644921,265862475835275876673440246468148991995,11062503686205093260427672151650747025093367804,26611551471292030678585444024489981,244587769029904690242607232778732312574,25962752021863695313054702423021567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 234252796087052112856919979597114285452680958303361310188528763091472056772676846298811675207205782809756753041035771040855986117070830555134804242724084061903335247867512106473093435284469026880035216024685209632848416908637701902462893252228036996019298528602240611831984555409186557768241959904404858184923667882128834624835599698883660180033347346068480720220740633368473513470651515501674160188792261151004560374290868347427558652633962269277184910578680827825522913712480304561722883527419079904076310648716801222584119321988033764219559806656789589343490051956715671664588503011606768144340158911882304954048036030423681492519223118387362701991358094557210317388736551058396463364736947499397819844012123920059948491814114768996407406035892244900005673628492436971740583048315717886284307696317431517681073652323811181954017578610592044200232855894631834988694403763193535569448365885728153864800888113853476592287499324882219506722737270385093445437856454698665093639923896835156972288748592959652371573617599944067897695181163432011768508042783025092360489384847390162459609393792296559188447091734562019361746563014413034118191870660220917486850480608614262171631618445127373997858726859416483972880780353692670897999552078677374691811607631966204714010805234298350567800470394233579331606857327949415378798120928643696573442989549392522578084225983810426019938558859056869448390660771849444978946883698877634398596402421647018810428695875189688244843762910790153196812232164658672798128257715585395481289104701192858022839402749956888627276323786702346312997334836991552154729354168212250855619564009952502795463571262249282679198045429006109456149847833456368651472304239925101276312485013403779923348170716101051065592161790636448722789802463400459181076282240539931271057168863068142517389041288226838222550294667191782222702409863855936925103848583729833281938542217602674014346718587927020320616492987738394112987241143309422055477898197516301053562902713690218697779604805465442628581623421429791474095293135304176696111196248647111066042695831427284041774152068980258552196413289265878102403986700500524466776983803621226301821115058454377635871342422546369333125369645968971805832432786083978742234870326396847530907051932409789440485072684686897238529775925306301687346331725003759676943372103504613389800064010081392739475538205755301679993298902703987677056827489377116057742084057505281305607737403670164894202160196400799932164341707725613437330215742145082308307396420685867078867007518365549885419451927622920675670505457383892306149681467921603651947515405678438980462671808700022534605956010102602694654479998042415976575074582215702571543943703718255366757241485635251618320764674513304811470759218929736297153262883488716266176140060169814376441390798087863622157092855097985473879661183937756783615011664471170343622195858020137517615107443825848046974889376302791973624288495463994420129440600913241434402930162300640694164729942342978195192852521632377695222718649817998849697277497636624339309076260552171271490836831837385903378706763687088379918900571571444599631321976345020420434466825713277256108780691140289352491579803678927167949655472717468919299243216964923856014931409447444442180886184861641402037384213096140740568125527369098573684015902448484132547993726670595633891633408414087510718763093965651389831139700073304573440792074980534428258430855282106139147207494748783921489732582036081217493848997734679094184597383796245274020194421338760003733315254519368588688135792182181499961675388628171702832287372414058339795762775193429327552093462520920309866785231978417047309410145773536072032761492330885395043857476488989886531777028840188359016292159962452127363234546993865363938355919642862168844025076779439017166319493153380852655953931095694102048570892537459184214177391568463040861291613040175692668732523627670077351586348836693121357431746189688365386427270307455181969673158697)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169280052597579674625787074564,4912451970867007552095396337670,212690516010925636151978058582066206727,3723874771756197643273661880330,134471353617587270650332175402950000004034529073166,34401264547527393171484336630306831,3486193907448872446047034546193,30506011848043777960030401059362834,25962128094038380849515685307488275,40567305290751988882081101416896532,30506001937267399876005604162312213,180786691055414826935007816193742739478,2814900154965600207172963535608499517069338,1005799587227802531683960924766967008064160680210864159,2814896166956965548166833973446692259829792,36348613616830967290882857672153123,1436889230426796463632891239348912034877925350083237927,186104251956814728838563429156238137389,22068687892318255800852101250422830,4536115777825355249546074101812,37159692092101738334143883918809142,36672854840491326993900825301063735,4199325962653197797241613719610,29856964820280173009266984083822651,25963197755239945819331059543709757,4437086614293658086721343985726,3169281252668745956693143197759,4912451969686361943163406817344,4437082994599965161911707768897,22717804197571378561028340802918467,22717804158882210558498054978410564,22717804196366732980586530824525893,32453915507237153225034192329906247,5556114288125048972284382124104,4991680133381109777699910096970,10437984803371554735417746909729934941390215243,34401264537855839076652308011030604,25962752021863695313028312264906829,25962752094399687139728229582411856,3723874771756197669658719721553,4912447133983047440458673821778,3723877189607836898917606004819,3723877190198438934259764467796,3723877190198438927662693783637,244587769029904690242607232778732214360,19473074317231656356605387662170201,19473054507772880967357754018109530,10259578825830626402348473134475019734632470619,265862476172011286936547585587996530782,1742442458415038590910637794005344580048991,19983776343620637429534239202425680615553013856,79661072799406498990828966677110565560937590921314,14274088619335996136739946431877354068587583588,204621648525601571337586618223614160771671452457061,201698645310836109598556115135171973215076668250214,181245116238927652401969836634248923741556356683879,13266550584380662178397688712712924400904820987909940811880,1643327064997196478836894500729042973174178612033198186,1676260544721728074391595157167801099542558120644515949,116933333969611782684845740232007153869749209798766,62721344070318981486705,26773830569670458164952863059581043,150883524122283533243702548859871402100,3169280052007283877461758482549,4199335635830786269336103491702,10125594672256211347094341081024692541559773303,751366040181198361233567988748171905341772066311477368,110286520431518895649034228607515610245922055599810004455626873,4753999269073820613670762748029,37159692092102476203906832300873854,212690516010896621932307325074059073663,5437313155211261957641855047811,3169280043742926342063968491653,2373971973440353332822661843203198518171783,24989711405600417246976269611571338,36348613582981044467807019990554763,24097958833301447425773591923267726,30506011840789337598651277476894871,108679582387248942639363106292808206479808244286160801813338267,22433420661209552230558,37340191655671083145375,41216362199064251453774320310327459,36348465030176330114072247071152293,40242836246231324613532849448196263,25962752021863399894898354881599656,122778269925268863730902738883275895556554373732523,4753995644657599039016400853164,35569376273392911095981,3179184781248341409571515668657,31436873228929464899764,359572319579343058409386526011871041717,42270324387911640448179327707257014,25532906195880575080631,212690516020814649356227553649929001146,82955770043,319035490642062546810317863971134740668,319035490681676629395759824617163299005,33207904797183890266302,35569088038618712873151,33208120996354283116736,33208120860014841272513,37340263730857307117762,33208120983160143583427,33207904660844448422084,35569592367010187679941,37340479798086304635078,35569087902279271028935,35569088025424573339848,33207904783989750733001,30846577304221549959370,32322425044052719802573,34683824458269656193230,37159692092101738279995128829876431,34683608285487542409424,4714346501600092891179362195665,25532834120694351108306,25533122368662688864467,34979152441463406172373,34979260527854463064278,29665913599521821661399,33798056470364287506648,40242687689799241676373721484990681,337644439194159096572025925095593187546,2177940749988112413645503076523699211868379,265865153113343558693827989165887199452,319035490681676628510045789747369580766,319035490681676628362580013708703537381,38944732330706457668276424519817446,337644682622688421649203181259380594920,303084186616800300898057299273850657001,265861907927817856972708107699985324266,41216362206313673724240839773362411,11285380432537194792749423386975133786685675756,366885183194182940403309992635133434093,40242836246231618824566134962493678,329669314529122175530332284175172344047,329669314529129426428918825336045148400,329668097554835391945482858590282291442,19148843016443869053687161038674163,303083537579696611559932339797715687668,1481023850501630978185743650274614725318901,337644682622688419878315750183263639800,329669314529122172874001137560996911355,2700651024622628291533423300048898119801084,40242836246227044068126224663812349,303084186616814806974820963500683794689,2177944737672099768393121896163227806046466,2482865657495024521249288380165442782206211,175756099038706969950359742076466681280298733902084,2177967334548028111962961260883252571904261,41216362200270815513598770016786694,319034273459790959834652666715211143431,38944692706953794195363376463976712,36997412994931203487450418257697033,319035490681695972651595413098894825738,40242766921589124758391021220960524,38944732321035051453756143542737165,30506011840787713942824443169249550,28558900523675365833977211120032019,34401264526974473574346326309706005,30506001937268728167679700815878422,40242806535669791468595893162776855,30830500683885788332490530710001944,212690516010925636151815924593944467737,30830500683885788332508126117271836,1643327064997196478837300178636513390580005619718789405,3169272794910591327533938546975,717515520338587668906927377198853915063324094692877830873753884965,116933333969616434252208668891460359412122296523046,23728934877907250036687133182407866278515841320,7847263242607742227210763747446380634049648053007063193901,329669314529122168299154502512848509231,329669314529122171988503317254758832432,4912451969686127687807693789490,4516285765835365080527230212404,303082807244581361578370069700687796533,36348465030176330060011458282920247,30506011848043777960028193713592632,36997413005813306805456352475453753,40242806535669791468611287131789626,9817409272856838612226288759904571,297766625527204496146905902017716164924,63215655496866571367130965926639344966181195094334,30506001937269170889537469845117247,32454083870705731396463146419362113,25962722369331634455210688206870850,10142324025361441522929803233073477,329669314529122173021575090150673324359,2177940749988112413645503184742046965012809,329669314529127012267078777379412875594,40242766921583958967374465425054030,25962742190879372856670636689332559,212690516010915964745403122748622674256,4991683760158784831759117424978,25962742118342052648240021454494036,116933333969617100732574493059120497116948065425749,41216362206315444395499133776533847,3169280052597579674625787304281,359572319579343057671498748664979495258,108680367075860835000281059097808230744737917873310405797452124,18418339508705483100053110328531295,138253991913213185178547718289151760737,11062487347334487942603347811156493484757686626,757360023860510168089579859809052980194415648904419683,35569520287437729044837,73348596419514594498919,291385510536963451721619817,44461359549416339686764894381775210,17850580627670784019371763130014059,2337482280554747354984036800876,2337496788550026446072191752557,2337496788550134532463248644462,168164624139949414139414454985749535087,2337502833917084354158994758000,2387005926754846318955273492849,175400535984487510605502791084166538251583221242226,17850580620416196084015860346886515,2505848170378668872755913005428,20528027062451702244878707438754165,20527908220208668718135265504893302,26395459679054079368978700293987839277494282533767538243507912499419257207,20527967641331439860103998721333624,162849010419214244934315483090580511097,19067644053388833872621995821734266,2337496788402452493482515339643,167352598515650383520173945803895060270851409156476,19554421889920217617165332783929725,19148773691802555110586853605611902,914774713109143552295425461189450590853507,66264415958163414030724,421299188653405356102680122682033643697288396060444947494830971278,1393956763677402781213046066760115674519952,20161115160430789889337098676050276585071810961,90988870160134440631723768493414163739895086487961,114991852791363937016701158514015607195,319035490404370806155329124538576902560,15543196623104456135438962882942125511903641740320576518646456465941041618470878943651,421296576937757648567987743767737654105529208330125226651215829419,110281689945695266241797173062863237086208015316711115522677167,2444703515812942031221985560496924745013690,129613766680392173766259738898721937852,1219686994897088184107344830799966133033434,13462171238340134492622881656990468549127444458930342304220,8544962707468901618695899907109195609433091333553506059952873146544136008207971110827204242676217,3027308800286335962962602155105495863106043,1025926686136442294763696186812681727120061330906578839599781989920985969174215762881015163497857042455039]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6437045010199262751539144697247641748877968774939613274731144802373644378979932165411165020527843907063825015457298239906586255998644486570289214399249108593796389851601936824736096839737707139175963973328849113676454727614623238706396529849556628817239535195655384261787215627643261944331575399574738731108173608478292779896220104008357712141733178174996031720835967438154117678106882840238523598817093611330195531272115104214011892904503635676506781748448723825068776248747929121561096140135794641730206777968781131922599925820896927672204429778106984791301924865767160463318822220982414060418102588421307858929646670373116471644331239509010223349944205213657061275869142136644313730926449058527115676347859460387511855874287054851237222905450620882915851002204965204069642293301103277162764923155282370752230560915509505582790234363546900894179815443234018086317265781536058687674656330006873063260516762521427207404768839399467330591379421109779213261306802699480193100651768716903184189937676897870670097948355440078978390861148354064306444564176452331767158323384575743737184454819586474309152584359684432915807255641512229715383948413753023340508779755510436282197601025271993201128487028201817212176515183437983214689955893650854260269199771978903726311502597183866752835895556057876455650261092171904171780098086131396675714083392509770665351784259061324012655193145447165157693960319701814221750624638724773235210852354428024840913076710559662301092180339912990030527350368376833977754737022931319786343581847026696807586770288507007159376830238380420565098303279921822344243742232323556790421037828816510260122444343046994679161967748457745937868101561559133539874149452088353666218545707438371564804394412922060302658669242537326631961653364861345717415853623781346652790333211704496743162882886913069237996226123569437801846911143165184657471566191417875637989835960901075943502594690660104274458123280838966490750691276798295613150969219183216161801734800443288246104053442272389265471762300235981324663216058886030523691748336902711044998762738804172771796331595556883880857471703710109630070626512475699075336137772423183298017195554027528266752666675876955951612476615609041652586692621187999940858598236998856008597487830846539225955495652716944523595209743207080884438246995134924325577177256461233763678564699425462280596206926337978216149557241645966369701406189088309431573359534771757089810770252892722192758953960086675704078688704968804169450204341776031115955984758099692058911623523187281622310739180493349599444966540684493827139218339246029773112171925424383490695028007367955907747762631457948108327553094607387985626642047893063948913130924430427858310549818615929642224710572730995415648599922794989593180351620344004835944251793107709857194035862548432599479575588535860845366814466594611955639550019600467165372603923784922252135352521775890962223539721682323067624593051682716497914671379544778609702040453849481677875647052449224030437468699383051820913607049436414927608054677138648083971644950169461840741387947235311150813941645517158746683095739220686395636679711750406597223240879217716969508813105148737504274413175707285719140774207217034889536245335539470423489510452929459127790674376350267497453727422231720493365304619125817140784229161577476776245064211353298022963540369812610086445320082212988319897702829195926696227807949170700530291333610176584421654907337856611282888793782222731216766329296135123987502017431752272765770158135623240979092924460934960505480633614839794601079415834874351642958001930716816841873209309829756131493492206923103393473406738802927139945548098507229268674711256867719501719162928453018632633193631613084975452469918558447793412154325284867256702837893476269737618946486802848622368331247529637743435914356885064672480238605491683935986438502346891361509099962771153727371578403315119887977714645824212435126406026790739258576749707231682342528649832481481777847162585506130488348036894058770965998078328057904579643062869143966924705316896814720691380209866589)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [196739779833645886687998519554444139107,421300192867143239636273261069893311123675598345844335421227113135,1121682348206450054021066522562751887874737,38944762012252443229207136328719026,4922313169478949761892550810341,1897355630037836677540402745233933970746635368030859745684172050325544641699093228,1882543290639373294445270649810947569240499862861083560767799107976795360030464759,19148773691795766096273781121719033,298429941084437560161376266220387015463,914774713109143552295425461202645267553131,1023690334131977337424957654909690617371520,11329398400880495553821682148899623880243684068035717077899,24978212248225577971147242550317964785070709644,372204610394231013751338951270805904272,4697654129344948360831901095516507595937468690360637299543751162271177312698143774740243776586565757060619198,25732406693120476774927493111869299836395007031432078678156291130457103304,6277856098600452394681765742616981391569035617492820827082,1350355423794887020073715765645985611783116,51428221664702167967177041978345860703274122984393303193295824,38483182627596004423018504829179897061238837743892818752977254107079054137875038952400703334496077582926295964664,835991847411516224041315503538554433769228784319266562951801838591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20962127603630622190825925692809535711461735901318495100666387076717665356904880755775353871302459550009974662569402446358460504076560823150073472158539872112836291768323234125996791975012966119238690395754109621435296265532371995712815364910292075165989652431086266101684626682435071708714851938961423821088618693945571730340083151602744365331941281925132437501997235714724375360446484842181599082399557050430276513870933900155142202881212431054958125294427010049927507125053421111830292284073001396629546344070709296433388049338552049299854553059190788935094300202607357452396473236104932601576052553676573873506870395442126576410496684450555825801771066886200174835523943324518697044238385601215559589628597212375797876095483627717917231840764915327403139649396316145583695850999094637495875243202638457557559336063176526667856661708585170236467978085138920223482033428114282932183682401625767184925045353567815871307750225575159082361753420220782328733577854199996140408721585561582238360128482042700332541849330505504923507383850149128728290201665515808128064794183539131736200328915296753325457144825626765809775988147560240121334152385171445235607752077595488521758013345155786683818978811951503341445712710074878646096413260223316035041365977914904479957297981157556527341263494832917282719764866348395978372255160221214369740160306991127363003686969236825460274514958914110834472070390394275455677767661075499183934380282660187642205655930388373549793490317814670638490278059255424260895709915900147758715625701310013457254141072435133402612650764930352510270325911650399610404170808289482597830246835429314324277106104035584414855692206453028472215347668855682084167429217167603007044381779873727157289872990586161249927424481054796297472099716039970263268546686161737234237308370663493770159441148002511584020931690139546427405919406526349890536737641722366285111048296997167259801573803429064951397549140934836538462732367280854941111804894472813782243008625167134620136054203959846873164247887709681023426485075051133295301894721160882015664120930068419337685726955621809265466548646147732375574313844508496779537520077666456558230283426008070703773324476799402761765102820526287636328658543711253901397873887451761898228703161867472700806201691268369876570748958485853372003946201692186664017044261509656110456253884360439088227728999386970409700739116912783373940640530515446954067523151714246675097687647228055732223092032753546812548376522136622210631550981979861374865977768614540401270896656427456350003119968660858157721712629705322373010556468518616166950675984194711107904383511111614783412563981869280991563780269116624155463987108701385697351419091312648583488961877445372169707830067561979279883100441523468360958844693013721474372140042420059816266297699886565564794880415364208705329176373220845708018818612326520668586039743285107233015355434988)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [22799092311653384577741966363106333,20121814263321703611332048770866215,170159439808144519276027544681862929449,40891873363220765215667701577129004,38944762012251705323402161348516924,168167139327113413424997687334223322272,36429624379151879446610879682550947,162185288827504661027269398704780057811,8544983082801897327648295859974509941707708440591227007723775016032298871113279303273488475856092,18256278336133659118347871094152414,10393301633906046635697429624469956466291023081,1154357429420146075486035416504971318566122,93546855033419252019039353671930781261170902441198,136925088326930760595301629074065333488,290168762307049859929578737,290166991419618782470216946,200237143482908529048974384255157272050238021541108,290172599229819406377262325,17850580627667980114272559278169346,146231956214627402597357637595424201990,1225144806103149778025903184647731802643721,290172600184580312518860043,337644682622659405658518898293504318732,70000501414313142908280107027690891355147261121337232299838445917433286718121525715507736747406630158,11419359154224326066785036818588634087145708825,60628391156953830693701291447828683545478270664035314311953963009704566104,1268718896567986644965181799329607226858841,304684726579609393750842729,110282327556636851590672898490038928365098434868959504572718445,2582562669242356110417309080294633004055132642536371060930416536786456045368518178465185799327101106568786012838017146315,1679253699004284626604915870267971656987377222189424077,5546274849882225553863759470030,1643319756909136001988120106928896417290687504227868112,15543211427302223297353440919219860894368620367597132627528626133540067372420876049883,38483182632078228471455032908279517078327785211167716163468011961249615508911920268435086441029921077791453453823]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1042588126910893439047165798869507987014614616568920039392676339806997946485249495144624347225655461777229588038155310929404228250001581658601840629598113591878300942479321896622001068583006300880582062612452849737602258146057052491809112414198509935557678107306074884961981766300169371739919031872004614331368810549001821621073732957508521801447935665811586753010483242436814110032047226671791481893419097183740301835609961742514175697698520271245804583697111807597515932244616211566183564787706556775988213671061368515858604866344828141713430185372332957112551263023383704597449543620097873023052708532683729503347255502619577476221572842314993205834753657058746567089842240662890900296884933785224403806705410090492198751948853725529578355252028460515948955335681722166338292342364985321300203256581277528784648964740352602315896243673359323598387630888406401029640727741050961950974340001802525489286254749736414254352853557696681764372957879584792485294432995725878708174099485053505190243381308902541300331106432269115622958247921337126597175623854903280061939702078616807105810110224342671854385270277796988903470667132264454361088207862417501139440228174403185305920289188274639749751090861845633441488232788111806287355398527672643357999320385001265892526514979352251025791314365760105645052991538149962315329740245532627178102629489161921590479428241286995785450954772924873892903997428272034155078091956939985298562436893263361368554287955738936992723553149992858950102782879394950724771459034383931582867777620040963584756876646372780155582775156634130905166156109899805152425490781571059392230490973277453622666826850351934927040339795745191814677424421951418991297503004655218658338796621940245740483500891703419126650348137997052074053126517345855481601716560939482641630212546737907059348204302206713882663782076108258138662994814346571137198035364934456915667750953250569082324468493695058488003677890593501986468852034726208948808923564203377644684703521550985312058185980340492069682568899953716821141483108741675369850896205524386535854323400704544072416030697622486830608282566912791635348456183367898327756746273706696721923863809134075552060340762365884769808016062182183015432604180942682368268626013520071138521167031459442025760460050154963282752059485186042792678816612358530950626846573572565727152843722570878790574744983124431533244957489545088923052667462459480877219996378938826952928895879562639489361993119009218534092017670610372274957213557101798664503653946706997256956332860865194469492468468372761136197022871813801522141130506406543225768388623557588470591299544344195208393043163037959529991538599407045136600086062191477587604459301776216101923808357380121956074886880042064241436516796037109539136162467445438405993430084868980755902606015193385731417862436471951515003313619103105838168491930392551738064181215225433598040089232225542819605732216344686558548732174250089996920559859404077)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10393241725595814410084657579902768812715974376,19473212919364259627055729905278698,17201147288861444085591524917419758,2771374588056567527933193808795536508624632,3666837447949246022593428155663726860773847828535575701065194088734473,8544983082801897327641961271373743685657024192283599979268989777499048751781434547363807204843314,718434751861541978048576510792503835589794725242642249,70000501414313142908042953973424501788526466784259594900063538734145323044994491063728162626974359455,10393241711638920454343040619264889498808917926,421299991607497006860292103008443049117584974480766839278851956669,1505488639208435419909559263174,77467080656571704037952537594187807417183930720227,138906976878931511641506232360327235886590724273927129857991849770677964250836260986382932934180052970,573443286766260673794583548087130624280613083680878969037720478491664757434333612372623933557132952641535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 936451392254225615355578887977116583935767730696384868591011884692189210253849086121051134051885207743142844086284084555686367249885338794364654534074024852746043850225240900930799183870838995608129508641329369711765641731516000025430129991055385712546836483074957443873900183571395537996056930224466804965634694151225182380593614235220126574665927562820213867091760667305251815636241995118114897195410057447699323370245928890361354982900824368041901938293346077341035470157257798576929490944427848804076862333058567247863229181760121014060114755963671869318941092265634822973257024122987752093823140892587065597029701589094706897980420188554285441532912543256590050313063646272989521055783671452192516734826163875182435001504355108255243673885497031821984423041524390868203638666141771296894323061758215512695449281173890556367578650359078875436613640331257838560431804288415592690279184567063851988429276285627608769017473945174113420740534239267341662416494546004721772912727620189556105517191224417721358349047968657748433173206163621403126245855659137316276027613189174595709270425106670500936169733143541633943780522164355267513243006101745609454099604149154595940390309448130349621929378687846424086944557703214366215150858788130334821803406022108184221997529080942498759856215776064420716474745694050567995679124207770454841699616687132296906957795558688728295689903989648857397714962734897821221641262776864392164991755091957355707195543520326321093728260325519353693024295537308346436204262355070605132325703648371934758125553722611400453035290259449590969805479349099944499432413846888061812489718158841876532934577719904228988391223362532348584621201519774158949529228869497215692166676066093661430478737425763796209354537797313463289713886764437422231686987451473958587555032549104888059220201872846190691544569673561232998409730433270992830762142271859889763256667622792256045989925170319636884203187985656267938573233273917807731384228223250226713448066799635046000316380906563304788967828767562673148855634659234205897024951831819722136070967929077972763702956788050943644191869393480491365378149519135874563365088406033310609106654461139213422323816459072100027839634996177133957778526813527855288461209591724444090045797452411308640605158588099968984292133945628548216518410641396884634147016851636922537930880856807017139703694071764429678312489391081079669680123553097195514905457823138877355525203171762727513400957203116246300582348990970832867231873890118164238717014919522067510121488073437525813071795643079332489419454392852109364935358522133261306711309302504764190235512160105871787374946606073272153125766706382885547219740749495236709927238703708986606657340247444916285712301257239499863224797703951847235409449323656889871695934827083027956618984555692792102223419018101122731582313826144829563741943524461767975903257238873001137752163540038068752355294)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20446332821815833616573721490268187,252567355884477956602740941975022903362,30506011848044368562120718799249475,196735561092470088985931060166139617348,19148654842305228796392688241451078,30506001937269170889530869017256007,24989711411647997950219589423767626,19472896056278242406129368826421327,20121933163596276451316398278877264,30506011848044368562083334866083928,1364963618125977752894378819125243626642436607531655267,186104251986542214742670987780149223533,204720584246881338859006714030102192239,2941563158437869562961677033586,204721233283988656893051901059554648181,140912771720077915987149649561845801079,30506011845625926320794537317671032,38944762012252443229196140943810681,36186334530542978556260243550871677,281815159004983350592168292084633477250,150885228102207156482906656400770441348,204985953417470412298690804401400174058477997105292,12332903467744760529116894865760399,93547345628035547641811796743501810342506040762514,1393964076459769102956566077935074203508884,170160007765086287672575442036093198486,3723877190198438932060203425950,25742260169479206296930497462216653679831044499975552363150549616251283586369664426163,34401264578959464535507890432221365,2297891170954439507351533887670,337644682622694465540305390667305689271,18256278336133068678422324312645817,1679244930395917617550144853392937194804968439681753277,1393961418003945892970163009980745885786304,282481720757956802662868950435412680899,2337496788401443546426616946884,30506011848043778176170189234282694,1393961418003945913521901943429441855791392,337644682622694466278175153615687754037,108680367051915592263503531128601945531216954590673278299906374,1487686276389514534842249716874403010519696007903158623,8029095918612566411823950622484069674016579946,319035490404370806155455227527166534002,1393962080670386801436028465437770632503668,329669314529122171988557422022938435957,15421794621534580929608686792590752283520429859631898213826165085216854207423924248967,51427927413588259894050189672229028897581144516547249793769871,175391615838862574185930956338293479766306453037457,2047280963992665930242344507577167357190546,197405124166682609267432548724068098452,30587993255696332305465015570047385,63215655485977535625849138250885489342331608408479,5001541331993214099486094762401,13266646371565043334989264459072192851646088193401967714722,17201286002218911280770969779347875,38944762012251705233330202360160679,112491818297709584037130106434107558729649916969038770103493033,2858456298256038507907365901228752038338986,11240626494975706816152561358705283875308347823,9456566879094474186757689256878847938106335668,18743927850024674369973,38944762012251409959220845788897718,3723877190198438932068793885133,573444107586028821277175458170003047362340952761299989541590865574465629082303701826045066570521494266318,12285202685218730614917235758190536273357585755642979262928,1075199970830912878466192439539543162677813152697706543160045866535957318311972475527611939425384867078645,618761141749933208950054928047997286904044807379868715102786658815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 45734737464237990423777429749254592488466966427010420306091296764758448240029246703874929522260911965843784591981035188009277088582177704636651821812486417942938289438307627439044214520293744178936218067372378728579842481974470490807720353822614902250239514150380284219840227027322589242790174015896471183063043584604046736708984296052039432717541979837236601500890404205449119785728479200802948034927560520668644121353238073518321843689395394160225748923901965593267395528087285750998283460161585841676448264557164400392046941081281741229017648141152673252370412662467997721285871344444937099870865467490785870334267331905820410466536468887128408178339561914941969229832101476616865524341452199671626170547016626665749296964122513341815458324050568845250958028354049603133361236116246497540579447089645065675710474515002437962782606349390784611917657576920959810244045782483752135434927318640627938939302747536802335584739049551951691989536367509123756806408012241098691056870905845220496519142088607041739357555525461797225036702329214496841475163863799671540911756434821254694199770876866598839830812608924600383350798631928497491583080144670471743487913111647288869336103513608648796380679032774998667773954763320525704336263966149447653255689103433073210666332143454579268597688342905638321746922931867440505767912127626980133825319872223243837146535737571409316799387548114474646196324778497740740893486175595501939604942501073466889086877435474019194415080655523594119320483307523139866432038642593129699448225194339869174785339395251299199909950822071901239889692076015870206559060396601716428946425150537292394154717171855896933875900780740898257913411687141295145397942590037004636791816877914100716543588398647737211825849328655047586169830974465042311691141765251254368916404731851650339793631016322610038636422993200243847825927911450660994241798926023122234714945453937450869955081075164145376357080039008993938863071904151294337473625615414535009926679181092383279079269564928687751053861852032802292447950910463982491148314461250205020341611931454972999225261179833435024269303728008688437462886243892127148316412602448712681253716000841366959269538578682467960581182330353264330799552110915520401706298884498900609974929188412061423853113521758500183061922684955584073158786061828053453711537399517565023302432046915432425644304724700738961196775855456353040941996842308608958571519419014414350106588868315472966457780816334856461886536499910853384039236901591426834005858046768449735582357196647551328324102681859707794181837061711272700406592530975238034038773249327499697581962466254116101170700916823251406707701529301005466507207746479591475505797530974892515161560963143717020238567766099037780921359902100932533540998225431321992714332899828155027534801303070532238845281574967740202438798354248084020822241365220786414295118781638494888511536431451046129890087689901637231270670652592830933930471431470174777789855297021601541958090947384270587543309154039880550946917556573816726122678792012258269214504409222577763526148768628978659812946659661406555498449030860538135474526478630744784537)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428197060951279733289915740616754636985047393275168325935701,1350361405726991632593307064793224102290015,119640661855513133598888466599236903656,17201266103293869729780190409171690,51427927413587528830988414364906824581005163807710365033800434,20121952985144014852780750177346293,1075147476746760331226419606130149396300206210089209018511725192200144313344974839220847568190266971104020,7716754820065617141827287383943127901741294361,1350395301771100469311898187089993470845757,1075147476746760331226419561658748798458156321435730401139400025114753957084473056102450618946479649301368,19554154459808751045490203254072186,6470808497697525659752612387196115909194171968211856349532308200072078,1393956765705960650600754801656270355538839,1075147476746760331226419561658749129741980967382792198007681414411975674737703720281005266747642391667667,238730696710380494731008416262845944274548990973130369387029283799706868229801753073787877,421299791132599243967767544087797916050772000042160235445435802599,1393956763190624938634228165920604576916459,3451269785193927568852305589992359716129030213080677405108211156558845,324943386133169425940555753180455807528057096139588281483084244396586772831493107870101817728529963848232866930929119265892180991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1138019301591965613540866564329437885254092398151252659586096219973652746426332785185436154007575490596561628807264787631324309991001933772895151876836602795703185557296729662145071261286923100207727367166126473896394524005938293733240422982209266698172503642487676799576939682111092586155526524121481400024860474035934723802772753493283182078035254544380307109029931003040501662988414432915847171923734541734310513976417497338332834442981003168688457478571537245939594177870659496656162872577355829030712754062669362527289936373239618273577839373924072406069471374738374724356892747679068596455289414735773801339075006538074105432372665809659305048575957717995851447423282574687901063393992640987593155547167323344751270574078778618781175309347738358684170967436487160706649321896600197015406569799599587875032245223120189635128867229279155195368251085878097662592880448606639464766350322586212135600109702675200729400944991926195327033475455603399546985579566463186681976713065388057839062455734388915493035386730557453397231264665295188000162864560103822352346506765292849845860593933063307135262576946392506878464255003698479587949786106609782922956594656180616991533365710096777268984934512458220476414602168849734716644618619508439158273399333296547942893026000452870703828559139122354225468516512284933068352192712620916145441410105485635802421534876676108801667669029091330589288818298902905328966114519333988714065952130030803551873353284066076268825949137111886067294874017798190815922984314483582803005494070297003660362374770822748098602978314762401976240661568266746312896473782004624621580702582073860109499255349939294244465177000666363400152256354046840234440234068906186328220588330294663806670589060198690910955220626269095475116591208770955275564379842281466585800935116587831519058967719698449323610577155780301843914351891286539551530252372501632829266882687473308006428037821366358631924790142100577310332251807151826841885722876124620918415072154253734840514996730374814233720976821994182740993095589003502222287164595020081476590480358996122782163589378012502165782756321756846611274858390192543486373089077909768321184200949174349965877579264051042699928776454900794217763557561269951317174964832541848252673983687767182734544295918800358687838277557126484110426840958182346037452785888616056074881679563231401436099664185036628168024747602040018212571397674170972993851375999669138811917542588777240651986382956823726549277822612566530504864936212572882407705639222026703240811905246309791863761704946067031310604701177892888203205333643048498360315087568779543806189472041099035260289123368607096337271961380831281452491871882742497416942272484871752550887904467720757351702467039972873918229293853049037283124750721645642963948569680124161500356195016055087128785217503265014070854381388171686409406690658446472480990591137997470012786291853885785216158361791181228540)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [111694650957116006356741573428511924901310845115220704864347253,1043088755224796516407534269908983909610558801981136881857812671701058205101729175535383323766,11084312856437897085170590507099262894285920541019777672311,38944762012252443265240331392656680,131243588470063516995412536908582172754275833289533404072421809064764139327938091808946911085808690597,164064755065876165766170552690764055188991575172543,131243588470063516995412536909686519569628991372122451677923850686233000856346410009204117720642201038,434248607576842105915768819927023773685557624294432209840962466376728139376126,4912455596463784705472788407807]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 47648817689015260003494929939416062513345208039030986685338875624618863523602498549707319560569070966487032910177649315013266563138742484616605524345084457503130468837004531729103123325222064164421430105096100695790968664076977044903307729710080550082175825019866557664001115666841189122044154592254193443322413406976176635395772011338639489713449887319008076095986886684977257873115737460372232339598549687697728018653589083034119227928158794066045264555857627093754071957708634123249558708006788259909815605385042290123026441162896808115504711460892138626623781759158569563599325321457095242429424958024378313732010473190865131787088627132832830993646007071631877135919085343617422070595566813503560005306597963562585719598440851044826560723726630591307249389873981413392188701289683267706411718363294312611287728435527139212005725623999196683477568687696591727993189636742467258089042983461650988064837387226975344934193579080286763797342657682638888300353107329410934106840980176970709943782550030866684143713745778028862587785402015934416953714767500571496122263891716514542904497816250442489763713905168850385863001706140046511067231841895255297417974642637954249118986935356088133485692456697571057507818535021325806932095905338105559441359148960026910807894540754194997390283424088816906060237527321502367653412547519957214680171202251914356488151221865820156996620977423243316381874637248041237096638504064567387965874448057750001132885096161353748016969520392972657833391945939270674964905793608999049284569138568720373745048414300316704288954791595081642976802806847952593589336282806205322673296240556565610576605849712066935703378255086254398011170261277166517872850033524939201278642733272970155750013351519162642282533227778634490479357904210272014666148246352022674623179706139828924494667389232019424877668968778190168292660725560202283989043403334066316308213822061311227915905440160347506266513394208411774948968080958896886270833718223846719207219847912480586406733766993317345715592568921834261543091101273469806139961596668056102710042946635710559921545161783456454731581667631886379847596287911885436074408953156087057512183205687419985701053285275059650231360500481490743620692568189833030635467017294413864722421225321061274623496434373126985173408688996351755133076290773708481764458604051673284781848332662008923943298043735183358990708170677254089276772957590886165820961171885422442986426108626006343766265301163149402849444037299646203967637309825331200776517547968879227346359354309413340798603707193296653844100781139951452946511078961356233909592076137130702602590408770589062566946337879065809270946902747546374491167826892784750955732257457006034425901643419081767101253522728280410345962050567502322375379061333176202273242601240036125163982405748040486540124558636499033282441184879567392969990666008785524413219876371900811743149)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [17363406565690657448978704881198611,1436881191097197457862408640320889276559123451069703703,30506011848043777960028189687064088,15421794621534580929598813162448860108434040535836925828496355311706804456699835033115,329669314529122175530638528949833541148,1393950783611646293367418692644816489653790,1393950783611626486326790126560417566795295,1393950783611943398976847183928390371092001,338309296412583976163744493639943431716,20122250090754181502035651380160042,30505982130228099601588701602031152,22717804193944601282332836420134451,18256278336133068786508715369539125,335650840421014144417936879519382742583,1393964076459937483353647823101156454409785,1524566032192485535472954087621601756718650,2297891166231496493352251139643,149555026204089692279617155246125065789,167499928210140301176461889275188520511,136925250427825018553661136607278278209,136925088168548189340297745028731119171,1393956100523966182942823176541846603671114,11419206691770613081462167525221415474873083469,20446451717255293473909913005106766,37930559479656249828944,36348544258338844324355649970382417,2613518133384937025675110008124862416660053,37930559479656249566807,30506001942105612037756732144658008,37970849813664483375029323817428570,4753999269073784573876480517723,329668097426052149978749583787324712541,1393946129366549720583935413966923155220067,11419206691770613081462174756345092369017316964,319034922496894649172777626191346116197,36347989616469513300632329734071911,289791500822561956476607513468725765736,40242806535670381890522439967319657,2482855021561657932582475191222454838732395,8564428169492852752490744392756567036241159790,11062215080894223042062364382381498169832285814,140913745711578420824692271570599323256,1372133491951551531699563201354615676216953,46408252841306608067134711225609735357974847694461,13202983154834619880150720365777813916434867842,167499928071442651478546424434592327300,1154352777122041941300697570309846831474309,50021464246120340026734893918545456389522822193365324617328267,30506001937269171051664865461282445,304679709065221345291773582,3179183572912907672899575457427,1355834505812867742546922933721295384848024,1267729188228734577747379725977,26044654211032669898192229187987100,165507141684209338528090227418849715870,305886569966500165568833183,39025822326019093788656047695177378,25962128094038233149460105430836899,766335836255375443310293401360292633074156694531581604,1393956765705960642133549950447943930095271,30506011848043778176200983613023912,14274088619337943634302816026735542658883167913,11062481902149406496644640757956538939677910703,212690516020836410021160769756261557936,1350400622172083952077447678711702598821554,1236055111683270488197654453512067244205748,170161630466852544761167127295084996277,9411632335020900025727687879403192,2314074303036024007701053567077950998292159,330333928368538962083078478170904176322,19554471368832030211571950102783692,319035247173919140918604195990038226637,19554471406312863212715522234001104,19554471393010546603864521785747155,126335341539599526841210312500683355580126715203934748654224706962027660194877184640394965,126335341695266612183930106190469851902861141351373230400804781960711612486946054018803415,5199499298584370930953417959128,3179181154470630322318047225561,941986672533550431836393777442716497487580,319035247015451933343945585107155920607,2613613838774337763069360065053523897329377,14767376979867085314798589668501221,167497332071614554076065851949775333095,348932653486757012514218377358037034729,46606769980852931309274322062194451936825420436729763199559405,11770239292735098172728945991197003846673093949913727346422,2177940751367316266693816665352112299321081,10660992255356860966833104092456418556450023162,21409940550683245781172361810811812132835305212,11240670043142655615148938080450976320584165118,8965841583069081484818366458791246500974831360,34401264525765105032823350836504321,16815458853089688723569809985718076696085145350,167499036239723196731544487686325151495,70986782410246733670152,7293415970952355767294051039823568622133937296382381840787418670278412,164840985450638665220941043397907982094,38782482959815115313539482408298255,204621425485473173642898786000565763412912027313936,1132574708316795968929658889488231364568850,5278692396346439946563261835027,26043871829302539854562700788279061,25962722379003040868005932969010966,34753566457001765000205591243335855942991116989399214265509662,742365745046656532433646151200736955153149967227528996,159517501897453097896885473851262936869,1268706265006981943353786924525320686839591,10393241725599221924223923662074427873101129515,14317775400159909676661431089548881203557082932,2466258267637100259436623669049,10393312501007092286119866380160614130851620672,1154320875163365297010624036938659954206532,673533403548472718080841923317103129172443521842947920,126335341584106212258979632445946277798016457870563525080357984468413538570894586016802641,942013257093466083001464919707118929454943,1306799277502701634944726445852501304190836,3451243452299239977646752326459157969972835558287234550177767635920770,127330109466320855940169127461716644939766825213323155495257110580706776957088046655317911,13631037151859157076774522910156715,51427927413588259893984844159098815965541833156334055133390768,15543070624121710491667344675159894631289346962229764859749727304955906079647928461245,340167534936708154257348307765596885190658345532269320729885578743378535360450,422939871072388906971174101753518859014253158877707949628988106701,167496358505978722265632027459172968399,1372133491951551541370969596137660952127441,4660951427059959954941578740431506223370969012100438897856905484440019518131234773412300226326085540404897791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 57579573734225180978662832373961271286218164218561388158638763838284509137080691827727390912292617209144161563297704712827329042142763594619354151816707736032406922422576700185971741907997879995713011005793094751456649255986351774611149742571751904853223125559676671297148591487365451481657882644770925831431694071042949219110159327540605416158467186155476127104489520431677352916613081234576819818362020566115341958237994321171343358400372140785981308840973876873832499733777943609408476333778352412665057398172935458245354309582225488474192866465018586916972720688122831909363757486798002613571497602036065795465588913195877190065281723385805031570074891726792721205204867987044343986993747626368779378008677294091068566055227445821515170912074538712999180519684081775940650002745462568442285503767533945865667049323944639783315855290477350758365140799361249659268800274000665420597935389770764338444994297680258364352575046763790125357506329256679356596052497501916691031912597847965092163253206374749141517104705306147035423101285982745468731459461582459834210698252215191324907661213905463258836245227619340699578365757261910565418416281727515787133353028551602415866170982961505972204226116152068308175021114195586621087227303969730462515678258802873994743644121401804258449355362118091695064931511697253437748246865915566008143837189824025477983645240714895077223953421609680842534809365981264224105965701902682198659969630800171078530179749218608349477795375011517771693097860705355372078179739192426890519726189848521525997740029152311254564190831134974489457819736343980311210572404332160452943716293942115336067209339672007681481791844155710060878041720770440711091079431571175048123224728503163357022667712431191812807412393231818947341878689095424488608893620215343823110875732008662031350034253522275076222494161566798876101402531600098554223193341346455049264081559284956234875162881800590769462915927610612877898447750391288667580601584996907893331084883039082417081020649083002018841575991437376427787483773830274548590610682634149814156751871541450254759874600230384813456188743107122460415153017853606969728989295449768913442854400380750191257834816236027889409261150120360296340573812605236027074454398442182390042290039055670747047838874794253431777265186074649286341057447591649279321998139390738740957125148023776868196516184400408852291222389380739244150236897457870810616245296821766556271123693956032009852312524932222846896586865855515228695793744926556724187677525748909021209115505760037573903912554497995093462130419268556150167488367409778642585118798081644417664038923487668117224874233312496953156745236197343136538349189553465172532673174227391081866360021920097399693095102310241874024675709268033688022010993231385921044653354736120042845886939359098112303757980145263485073271147425887288559789166825801453999325944905357061394410699133539802976781991616824773300285466394765524378468324523222953833774656461559928468568358067609865591161309352805552876425124475789381395590081792567001471406529105839394234091864956956006663214771601496153774482540031331267531942758977389045513926061227433317657734543823614929830274413212866538368347072226183471897773899791389007503680699102022874920935722687677420174244139921488487308701504749693582857472893103513274776)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1154352777203310273735715086635880154146820,14318232740326152272909852840574685522705557509,1225162750762222459611466916202882492114950,1393964742453248214738399575522564147423240,991017241000070684029577974789762752227338,1043077812656578988831793395204714000423698716708153771922746800452177097663845859377274791971,9188849008467150185662195464142657959509141543,15543070624121710491654178428646523780245828888426970885661930090749190953245289785422,8544893441282695076510051493517017091470939884276751655568256525069641460097755533847038487799893,980114247877510548318353347471198300416086,6470808494483232678568161747824794889990948387457202077801453460236378,1305153123558599692064260925845266685197276701481773147,1523600852026725780373125233447983917875300471969261662,329669314529113709507766067627094026346,422939871415667916895258241510994513556033396785659089603669829749,93912230382827713696647095873020366250276633225334,164843743828624522414027886624747858041,37930559327922571192446,455006021947402066751005867076299385007142279253174408,7716885501122667688311644490340627705468823700,3723874771756359772853804771477,126335341539640238089956123623494251444838619763730203023289846202428677738607137966368918,92083792000852692054268268996832419083339674167450,126335341539640238089956123623494251444833869704981129952736000846278057308562128476678306,28272694240519776354527525678990191252290952956388730526702389288050927799,85141436216108161470453413581068330545047111510203,304683694895006758135670973,6277859091391188464404209551385939965498973396360602626240,281709381361361985115269314,4922353070082393895314600863940,159524722504614782244198385374002424006,93546453560108005466929032448054717223269059635399,127328834552805052347631034628204795690690574955741079490790845757124831941704021413832908,30507170559920549075961097220827345,146232362140139805980761949803211499756,370279908980934559328804843634302840717400921511791572615650978041,1306799277502701634944726445852501304191226,238730696702944466640930800892177674994903592923801874986402752839534940891038070677711141,96422560430810396070163425851520110429163866483054791709272370,7895405798250812106660111866841832797451889002,17201147286443001844329123433720172,154872262983045312566622359407538514289,1955681866176353013081424492058532824735448280298059207203959527549263701976171034130613021078,1225158100005700395479864765523309837789622,1075147476646562605622478860029281437921508615154724972450597901199470696855889440981205245034463754725828,212695952221593251947708497679944264153,1955681867269163568603251218715888480417547519988136535768422154103311335527415875050345703926,2765983245878511705034564538047157202692599,3557364591281571871298045974203951995308692248627026841702310144525395967546501630,114988526218650262012001516039529146879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7869156591491484951212086905689011810634560983985406535586140035583966128435988297492374627769449898487860148090543545025161775774403726251408298495364941651018240031415082460787521335752831557540567289301641106910903189720464248555538627354627596859036281157428266964115344817190666052716145505102000319081268381620038179466837575831828341228295376659273669020074381982668138773662761961654986696632090370832299414674291951262307469155736975760340050165854176360141605035839161878066634029411374072444796434652529860388869837049000453747030653025040576243326413657256726531719664946790133208384660945950495519520904808423894394779455230609772144755063227205838198960077783630779714196772861597035448347334937366157535807729867067198426825662082560472709136341314924404387340779480955410441747533153942802410991027386179756262061291937660864938194956201322767357405581146148956988896798594558012623850677242113103795984881793016663791464767509090330383475879082135778137798703908172232679486937982853825898016194496451247877742403981144842515471030320145781787686015341122550087959126152815257491040683570600464798309340846141236835522587481894652513246332601453167226045147122298587493995569797230937657575268076239928075867735274461065303250994805662104841425541730400717137425839979571574282009797751107097848185255235849856084859715986720679717367638085420425109006006087074272872874758514283643152902785349433119001829179527694810760639654522973908308045006312168928295886865987904479440697576535850666210195807299499804157052616592567127243568109893794780230097181830994319821030245869469751272441803870368850262793308345637218848923736358834138053387596488333888714599874227893105434159515221640052261910638326193955494086037053110947903067076762421121290202840722546150568898433657760414506133738516966431111297650502913388064604260048244521727879913157317136383315979492119849410996600239370363939965200436287219484140796174474012593296123055499885697260571926254300330503832203858612873607042404783107338812874817781044486788322707536326705597465518822833690735192002697134907597775162783629894338671817058009681189808114918428566021871323938745289283480699002949534383270113782362950806963897652894571177847479199365308684248650156311704206113643398208954925340716027978906868257398316276571531648913807896180196336583612690741027129511117387340022144718152474965451864952385889268868374259308211912134378849539553015712943888406335654582860036364939623460029209499763828460898669734013009459172276694560544549588626823230743117858101281611504536651800752576300753521470326706843472368918134435464188870912380014283689207808974395655885154552128242333539965843452989260685663842275130169840406818384549750669716038329258259065350351503405846882859020679290815142773531382768060927832875912362836779482861082509043968479424497437880732082999358904214715460952094520365105339053275655420112334244854401025436144295437883842277777739758875013873419396281436759050164223800434414794800045721531227460)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [16020945856668987953997833431459530928333268409886343950939505696445674138329794091357991894264354,34388352111407866849827,7895405798250812106716934036730906774973753895,127329988049515091832169606378337265097306042735125878708802866548697390236906255297391153,23059662072136977555857764647288069954489887326,3557364590397824763591849870680792368375584688929108820912547944497613656505821830,8807608128688607490461910557139836117238839676095716307057136183926533526118324078334818044975891144537287307,1238086334658776081172139715248,5689302976178336341457503609913122485403713321247340866227,70159795564502065585208627953426781821760076098255,4199393665450719392253900008398,16020945858162050414479070330420230084632993714326322438944267715312718254619300487373180419288024,348948393607172572963913365000169499610,156867808887407513103613350941406374875,374185711529297472809047713623548278699617947176414172,7563015470566901302037904264077732322508498997177543103237028867222501,11419359154222703137200339343394245258229951465,51427731233197440354790848313021304849165555681327938605263856,434248607226296972028888509783921755223791114259175287783484041341329386089471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 36350213130647196251607981433715219828813236532235294350434768851866920459418150588450194147626649297593423812596122334969551569023746781746145713728035773360715219988072758405324059274500507133767518653807065316825044640515433803098340531665414436765628343363807724736033905143902513521609717074879655111642497099679000523007424165323075848542101303865819881599435679439003432794546978091285946224950080043063213898656590564126406199647320445039850882606434748986638130573911574637256563165816870712044053784829709966562097615772677057138057153235040415980395629363605517796056801099509997659599613882780214668467551142608112211923864911040651382704881113906957460589463088023394063266286219215616571735520352209694487546017071141113778572599208669711593038417502571963709577238286944505020648177956646203157855587707912753546516330124981891068331109723131983464428016456836099470089671841472297406588378053507507137087812300391402671270149298906346360076833824933994163963858757094483889376067417011248342196965579123900171563511078947584059534424112467547001975323378100553784558962320664618972989855837147621944192095119304069230115418396488313694383227523536169089490515708028117065894527761350582189910536817866544371804113489990799811550810527613687870738411063599151502707899158824657593032575485504115378128733124431714193808297520213862422974635786356539617832123920049022650502585976090158330043358950316071721948701054589996226555011390516574543619071643330067315659913073105474567828126275446456058844008957325914284472149878314063313300392180064696810389408517072233188573370102024393031716928002501295115016108534656906975603690034780669314457208231113031769669451097518178998447602297204195548814458427748612747756117650526674231552119026900560630451575917653544192125373471556013608115715690222383620927945448821526061734556992510460761307466977216948027297813419761812711960825003986486396911515706220563371535147006390257264600343946137268693850394364434635432851505245850485049647654549162611962750026860361692437367670037292965236213929399159726190462634852859576858654576401624327516355700268499261432169702428117001926369923479281433444789256107273998051980702643074697692014258309425119778197474766113976009855784870120209270850498208889654149956880985861671931915817264963308216162896966376691168016350384038346396417113504701365000266723670011223794486604212901794506107159506673291156259078852485029909647058834485389599050714676702400353808796535141602794138876597487418440480075538108194628206240874047462997909059379686715642950852518238398832793299518718834972490222003622623368566092539558418642884818162699614273942098667394972155138510168709473125695781030610659290486554705601706877456983931832302887169680466835938906309666213253966549179626984868619545138383659509753)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [53008863186803829593370181975413339183638906869227779017892015780026493953,310727143599617568053799945,2709759342872434478760993734734128907234486510187179774595246632053791,93911516475835858951164075378335909811463675227258,124241957405901633640371847932138683330140999625914,47375868976515513855228,1047162825720448976310457705000865617264950077990279086402936065324911859219590232681633393921,700482399175885653210298252422379993181732085902191875,238730575271319126349584694457596011823834776829712375700762642502569863992933569343368466,2307763246357019331863099223319,1393964075891792305778110525996418533535001,304686055790143162203974951,18256159460035093949570041095138600,1955681867451422174259564305206970507809628543328629692770234528104402071411835014652258528585,170161305997829789632150689120737570123,19472896004294431820426746929130834,75275051208031989131112765999252855281306521152852,93546141218988185433327597893661256209047386434919,35340392539019986125906693531018530828469531936151171518843894427042819434,231610794641870398896259533903147416283381639591962009358547855835812004932975,960870468554843087590405362240141636374753388996111766,1955680872622646283055797668697172599567364223167465821755808893969520976382646583146666110380,1350355420468571855956650094310185738710450,50623747172829768610675276428849714758742094243497532621368764,1742413216373330788728028773611039539899842,1955680872622646283055797668697172599567325310686193415161831792990179119024701875180850490819,923184304344209399191226842349535531063613458597141940848745000391,3451243452299534240743516160160511919853998638792356411770401190424008,766338759258639204778948300533679445051936180267494861,11240517593316608688813128459157977131987283408,15603934656999453661068155998651731320750944783217089427802287940777554431708795874778,12677928587229173487986414861765784494454101719875469487580,754362846835142129422873241934839333327590850548248030,4327433491459143419050284975623132059515571041438959730356378059517410,72151925796942049122553237873767581261789068277235993109991805523302290721822990072331449409575462073498995895805,72151925790217072561863971284089611583881146332534841502165744141980492414411292846832031121294059612465571311103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 126336009273803464854474710330454058527338413543915155925976418472789175072383442703841688154573511011428179037089126196014986415663979987918804224405982802487267445472123187867093577042676650088866696022808700906326166806670792051276221083484190242293183254369344211542790433047174986433476384779852446261441527720366721616942704648319153528231338858022815575461190040360465313558724088189582299380297964819619076323394920597200743858789499329552354847771105657313158938837229970917989402859243417348621063633444883128483170260121062269240779154066240099038442102616351875097990769037176055186403697798065272847475777618428491860476426283067868973057705781613887659113717522672899699884301258014747528166923061093216077273405705496052454659815285326977341957347753767068260447619167691313342988041563550468272092463407754576934902067112303004361063764370172019867677756475057205607896191396819937396836796007359984141375425311024315123651875393894618052200180488823117785488066205516348207643679495572836979368656576708494345646449043998475400827229149061974758160395240747137181974040216336286195976398859077903365722154456765091025058590713219077278671931789079891274354759696973186523016727238927916115908163075772800113137696933585920651745099594995781647080966879335546099991306016227388042359301257477783120803289761889113974783648300212044335135041324025758834762086906976507495106050960106480215312843674751089185091402579633936821604671644293609606352062240960389834293284293441008932365016252723333604183363891492906729903736594201791591919544410327941485626141524421432610217234875160400905547325041182144051663477163969326942500010166091263803036840782897780737312632027477969315474776702163774570747887947373205964598150258188205342182412570664160685422644058186320308457489863211665931294365792182258715463171694867074169411152167424235319604477521695497866796711103046280280867980898253149100570997571029222889791832300712438977610407998665928435870686470595384764233769749148228131695605632332389800110955755019912577343284363090292767705837933452324564650098059696649669847964284787467909466146753650582566106334114546194727746608471983776512469792585413428374340064348798429139672061120131426261865989158754075876574142614742932480336703202941721459409775461785392896714871140076549748119954802984624244661969763481404279462992341966212262104314114991617721706742115209154875078660115909418674057411029388793717488171726179672134779756053705879736811753567116665589466777025293937772942631532634708148996473279341584203486553168246744505823417403357240646435330364225791384605427986069160564731945979674483820178042707513016026416453046647385499067110672164136542436890571723192088652568981233317149031215497293837938024083578025103976911381075465957926424681029829540439011665424066660299280555338440248237796681235038704723751575696472668704298514693730975471504018525094529527974056362008364551554140015112583777292416764280231176045920)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393964076459699774683456567123281388875522,8544893441282695076510956450740675768598005703064174720893207242369890557501943257611930553659218,12873923434207370923425086677047763833776506463918190342077,154872262983111804077141192914364051393,3464723425633109551656998344767512456998691276440404662608901773045708,28383014334054234206640624932320665516096451255437716412129943549530189794,238730575271319126349584676354635327095620765464623219624247045042746474490320053122215912,1955680872622646283055797668697172599567364223167465821755808893969499215422421337876274982891,257348275587146456494553887119027610195788156264432693574204952928822076148322761502402935203796665209974418127138776908338029120622398001316899926737018954137893277226315244744703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5320751715190358438386304286545901910832368924577343528424343735596222056895225199319861535684538839006120826797629722037671007599618881974061491594049204235830406949177320259145056498952349322929300340582483345477722003949619239331233150131770787135772584389344743706647170872636209025742145421618419769619487581497190139241191877939811212343338485414335150904053638885582839124728851834744460890748985377743812645863450907789350920897191387853678734884208929589629893071002407606777022293745926682638234967750252610501460752646830004421035320012565362579495439128273588457444719261449570121947555194859005294510669705832598749906469231585594241781394052842882994588701341152152777847663163542701394233895928808836853493472853766414128824613640366871141472360271087038642994725727066379053700667455409402743628274312670807512302501387892699268348850379290860167814145196710220594849402257085485043247877868539040277366074402897270923952405572231830698145974430625621785559554959658785589642967620476482804385836026843128902931559339118815587417840400593466425651089868443841804722810956551276990191400335813289743367927437225695131735594508764888995994023085049390856198586097421191331767060422092114232472032583008290273046257812091271446689260263424920442128027801678967499275348771225439126059411473431503383605492322693089878271599873906626416205642771383375250749913728959432602219443240514907265002281194801209065662888340859012074046863956593713753035411674444658009688585505760472617989806108493921086744849943111799113044952477210356988782289016899515377624185482916640451237857660332324873817232071455879815038546064029167381319251707461030293346882488542493855447875588747310269099201970427880614425217419656317761847392919546489669643548865230632268620035663151488748495298297457855912420264861917110413648319602150180235968218548825996244505532317438980933216781828870842444845855193196175088771145854344116030830081619405539148463670355870529309826121433769395506557495165750256208930326094537440058671857726039650115749167489280487003878889132387614204394232285872429996509428659650823924060914433350399745692657024158996429035538254597610592953260531771362485231394883012905106637156488111460768552393317735356121145253965226736456995751051546430354813609339582668670340061276807776914373968768754211467821496625213598066439493097260644429254494869221514028359230889157328596691159392444648796725379995617037105213493035575176582072174339375796866462469570302288594080789713143988450972497242582504262660756917272042019782564476767100004714235283392934969863947565264503305691501560150125796958270894474745752830308747463552149607615304357119264109711467660704170807798231374892344572158814017824055104497871222789241036466562811612450717045549736569952907346023150940788151366151878951854059339047261320710048557854924148443060)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1524607248402738305877448117557134419931315,709460768663289475738041495536285934441391732812263606,1882543288761976928857085468911602466041635973671295510783216829706506232758644990,8478221253777267458082269570810756810703936367151404799452885239629552920763070478511440161517835,1377617894613785801479872467228290512957858,69453588535388801925590827301959955862788156977895387021132425372559358075617416434569880351094714809,3179286331607538891971055366609,15421794626966090363644974663664672929952853936042074200554298379664364438785292874229,568963797081648126644524231036705525848919526718078567768706460567346831540782474759710933722153969889791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19533217728187549933649906440595364746026145705734988213902470518100585518346883194827354596358738021917254174927568902454086018269616809183092477132616012531954978040579412531715732556287336443978920982326950287522537738662336876552933747839557893938490013098526921737616242857486971385943822360333987750418587288212091074733458472904295949318638415358229747604979001068197522549945658773920662039627621763538718028769395276767132691382758542380066217741115354799597727616811592234537032442830472420605096805433963043019582866887170340891269765877575480386030989417800054934292621202921673920240014189016575671113703487313698248907461177045907153937206275435890938970311140292455665795808150606737125050079275489156540616347212852067042072446719452874123789960250981527341412805926815476674105283152515025293939660607354050241834380864226690289536796604589407986713513759955362971959635716608302500500449028616165768242852391477488089325251772674730013355836398183864759130286092461659410702044795697336748473479720137428834083979368974655073540399491615513003432000737124229943172328347115012316484576014154336366922929838781573972767743303264809706418541066333825531578580703070814671678591753270555771949137096840072658407349542214904328735060593755217411983407152553796472183727519858766557522639918626274682120068170349575918944146439004810646175888115556569630234630321938381360597036356559359564764344951926854036402643442274666362379390237125222586151804992984303342127763649299883111911433157197683985181602060118571403921360600229168251578687844058421925985104192289637392375361861845055644077706777560488656157310961832523520823251983251036274135377450273252850035983766231480169816990477074254690342867174768822908562662471217330333036880255740358341014089267050860921357811077326739709763394315969689673645712159512959034524450893645977502241588251247064514513886311640816816629542732966281156286907867289079717376161972571999403812590751445389816476051579793277189555039562058593004487179827617304400963634446079467245311368078873692725951332498528584105063654370576377958955408927957217242726956163926463649929796151836765698216529093693390867485825844659246909817061465001153673481718116046073935949215544708780603618763706312276638380011125430368092594634460289826137324393311821611098879867312377066683409378615107445085041675596672954899785190868849614603682162812701672070661801621776956913009840296306907103585114354884334237227148596656461589411991644581091176486658167771544504911558260556602965575901969181544190420216960044172723774656986528773314369686974740161100408909799332006251030292747272332298701625384893535610485734798883078272119572351934777193146971348402932701176806084135506190933873342707918409844961414346407989234184518539503271524458329106531348490844480149853633468628548537205932900708588120245429752)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1034939117892732841290969150836676551066488400652766706343312326160195943077223938738580730371,146525977127231042538583808618966706179886974874120,622647204156911426622259796502209390886190977064120843,8807608129509460653778184915987100788795632238189736886368819847257432390094385015600474061040887516234887790,16020937708524718350793094501886353157533467017880544582036733021760521147476072948928117473391234,1306817890426992268032600041264443717857925,658243608369340148419805653023389854245082364151501599084957414026,1350377354109785388286170198856135483077261,1094469065802366710125348641449952131166863,2499167305821762278881357267500279601410771,1301387997877779336116382485652008050733850,1882543288761976928857085321783043403794520768864147212037271266663945402625143616,16020937708524718350803048476780192838375541457250692519539699825948962070537264051989254611514206,16588317414578542199581222140145026186321086327357077929434282305984193199848150652523560554312546,5885456407404666046751709778044058190530227046260325069668,16020937709520821884590912783505635933927108512042746801043575963536080334243363853352809751753575,131243521708234492729778573121783339731972636485053205859719694899023948245077754256262842934586618777,1075146929833881409869497766921818828865136249874611559017686342728529486707447625748748105413975219483546,1075146929833881409869497848446686657513070088474654800217318958891627223551327514633947377842403563123675,131243521708237476790710186577964679872200938534503759792108591733678527476968096091880596814715532277,46807588157612592039036777203407356418122474289693226017797119]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 76400788143858232810965813310302659432041631663344171072468422364065024424700550365481064712025703590452988651188542611379750083086781206775710174342155601487190109974849070445527402462717275789733204768912932792172472891510502664504586659535204088806800685342361694759402557580588741106948696707956539497771450582835380914253473892129009107067275943671612577978226052508934665082491814431895676477635013212480144213022720526707271819769823320780173811163744651668205897464922882163040646499288604312587850984374175712401281763714525269686997266700019806293202123733109655786764126891079117084845910862279976013809437066766622798111042880072970377083233322961902431665764741636578807118490380815871539918974278244409980819653287387370953879591431914727527884011893851068408909113842909001668101542856390056468155048831813376563281673209110815990628810369624157516848240226047519346495296908531068460868575750658421585430392546821002293065478114426477681471197123766106098260469245155751927384602875950550897509352278162135733964715870071535462513604535207722588171451818334275299373518961498079865134287981981883640812795136690437475830924684077371682383946302556059819697226764528670692617350649757074043916229536738730617585575321745387725381553496821185043241127456461745261618088352652944204008727678525999118872014618219141060693935412150041114391200659633661476225344108185926184910673282266975287961840465961726108637644396560179503292120667205060761486618680528041874944716419646141052541786795335093140565082657101742823494161992624001955399398929938804763859766354595904711136060287963391024374171429930714558208248682472950017837195888879085964653920661369031305764203414101703779475063489877483490149438729264668083541676901176820671637159516728019783010644570866187695106864678277611910465276401299513975258554470269326261347028544572093468861918550110224688438024446016074285115891575361486343605845949183175546587866950516331841867700238492281242254197593695529342904982102113455260026905835785459599604662735630542835059881279817268978844619831003380274903914813432573179070759718799287385412120588140800984798665437047309373427736692693228657601005685691143618861911469213493599035923653103829617977047570432081536062519669567337258494483734838509920982196562409370889711476931751557865234535725654266725398804556601667999231612792990351570370374558835553926186721705065604013056645265116431502704737401087833075122748229173129961338816458474888021865522351488683301523651509090470299356153920233851697839016582324628322618274703136715590915392606026558202240499545910417842649512358823437459835567872362702599086476643175602114689833046162468219849757925775063381927973117858020423727800914720166961655028655976340323012910619171348098001738778829818742844478151741283412800689778377198359603316271656317248538737032916593055391380534971583294253267402016509604527533658010176385611278296237352796317101)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1882543288761976928857085321783043403794520768864147212015510306438700132234015893,1882543288761976928860902241005861414196708938443234984823570316614651824994104471,29141915926674698040738891862529622518878063940436020793124747648400516314041895990668,29141915926674698040720785687674566643039897106557604079751603237407453339752576693752,361875349042705645391349970544130866082894984523316720118470468012155123283455]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10912669933030092445063453696100520953469788650952290084722394533017666749640701805256281845409660822482271862921647428321505899847897852822199308466759877749081590106470531474558121414516141291027182862040943338726035838915992790187987193149024882787058549194315790614648630298155000649895365270641994974501705625480809559783242385704758775396117084079099737267744211616636816123840438409836866145341205615996707463115818617194326137373851622962481756305163396997815082393508076318144316164149175336250858857217248958329605898069787565394708135770898088315839175174892364862433602954177474375650667110843053443158304364444723231324451978437949958551655958633834470275935147267108928497328466570648813522697743019510103498472290466674330130248233215803586625108697672380940408231548160104091945507109931388998552827688674125247014999233102563608306996666872543106840842367588100352041968683043499108430194632172763177488122408229751812768885150916291185664053577124439614093916705710288197500111906325317915222192067808169869398856019898174578131407581310034334360163242086046502155007050790071463479254469487248147948533153339944931491968335414795390037204031839120204270005839231773009182338694727758990201876769192853092896717388778949181260863330317985443374254113663938182605173917823125519993532508136909174133183085878610413982899790512773074174655610585585653372492056285892441336983735749743681772547160981746397919427859265535330179056501844313383412685726245849271268056917368838761078201872192346772127592949476740753215865828693548408977085702258221888663777993508215878811055207446745652884317565928633744824391918732765540712478541314113332079175923440626899571319868134323700250439136096699901921170910597580624200919170524802077135079384524814225380107638461757265365865167625463497199089411864523708294665179898560014497743602710413101612294596441778087324092363859174397792146642089037874431391457333042569529381963790783648524173696808654781886886806503861553626324120750239263562923531244366027870603004199211459097413671168574420245890091394918805675641073696291446205314003238481655784717363294953107565436810089831653159273676635764199840865655060009835797968942463610108697590565328794323533454512739702394615858905201988109723874178475967779210555214412778209045341231393525550270656527876447720575437849428403436173580113842253188057806025207477612851268179566864107932419234645512734983775705083749886105159482155457552120475760063031059403598156103739563894961931772373493925251123945357643838329693236934262361691207978179259188134353940837745179946728980869026720900665349766038187654290848624045171183632449373834795531548713197006006184059269124204214616418251366117761222476990218247531001698922714522768863419877236005414743590866056973862486381661497511788)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [229802647553952261823374673069219165502260836042986720216737097953942886790687,751352153462153356460746664349793862601755980223067680,138253748573827632040485981406441780771,2416733410593332912086616520228,138856393785606277432975212465941412166211096688174,22433420678802275153455,6155019963536249820998866746506669162651306649106480477753,18743927850024674375226,2060145019191591904061881333307,11196226480323051828628045859867456637720180285,28337225423931683944000,40891873363220765035519320851723871,22717804196364962093129069918533223,1137487099211262991619707323668681674467907830341547626,28558900526089675518200334020032108,303082807254476418674640548086367762033,16950243382032016258489582540312572082906773113,8921354427547468002462916984370281288921888383,10660992239404177618896116801324510784160118401,156865780468090684512390237427472119426,37930847710032398235278,22717804208451710937560003375281811,28558890586300848794970707833960085,544757697290793406114646210199,1030032611427781456270528722584,4462655056206179582904378732361369,114986659840813822900603067730865272480,10691958093263943926501220499410545658641550913202723337890,35569592367023072589476,289791906470754029510015992413751490217,18256228812486867714883781174867627,2109692846564936687389403362989,34978143527394735666862,36750328120520745793199,33208120787447073846960,30506001937267399876005604162713265,3723874771756197669667310646963,1882543288761545523632667622369245618705327213847280984923871498011084528405296820,114989905333371626168841353757800904379,3486192702064917774358735533769,337644682583045319678876023686871758548,37930991930773590357719,28558900489820129916229593095517912,1882543288761976915693049010341954128801882513212491470921329904637867325969774298,37930847780401142413019,2535534549853646707775576323809,2466267937864200616824158140130,20771653644047997377359677001152227,34401264526974473646414918148339435,30506001942105611911585577055336178,40891804018022546079762975434585844,28558900523671823842946676698167031,941944796090825178293905117800552806495994,27894738026043368126203,36159455849409736718076,431060048281340003435027335067329630413488736492959495,41216391910833382162625612026066701,41216273064960471637612154258568975,41216243335055682440810580035614480,337644682533533763769576553964515211026,334985658604792935447676625533161551635,337644682583064668247518231704147441428,2765985239882804286623818176166197327410965,1257893369531381514243792287510,10385831735697384044527094212441880,960720058781252303137454798617,2386981745434548960166161266460,1198443233426012505543415478047,38944613459446695713587870778898208,114988526297878423198064222939785049889,14036685310082267680159035093006114,1238076657496312551606000924452,41216391873348564340362195088553766,10304662483201372620683320763201319,751366040181198361230971632342559891938062422019520296,2228529045707235120633845757738,960720059814396091846770669355,14036695228109691816591184771004206,941986006053016187371786590454688870840111,8438344096902941780079754068211504,334985658634503497718475150456691210033,1851285632130309276821524684123872390919986,1652313475330600960702426500729174214061234527316588339,1505460823878492561062335395637,10304662483201372620676722619692854,10304662530355678051965987264771896,2466267937864038469641897097017,303082807244587406207630279030216439611,2466248595050924635571075266364,21251531981806541322045,2228525420406020251993724532542,1257825667914451500360324921152,1677026496120563267219174400007322886518594,2060145017273148534764532676421,2060145019929515718971820095302,1426200023318577680278092363591,2386957563523289040529119524680,2060141394480546692171391579977,2060145017715870166034166363979,11683450398066712142905099002951500,16308800550079037912151171608885071,1990816752280565271432715056976,5787361732127738496781212918785426049963796944753671812945,1426202441760548757486380365650,11683430591026231150753497205028691,1426224202425265783218413090644,16795825970994305251183345040635733,1426200023318937977042495977302,15421794621538114893357457492721288223145021548236730129757825227071851804324876367703,16876708003262297532086269615028056,16876955606990470358136283273377625,11683628666268072516088013313554266,16308770834673093544594440758867803,378511650151609137191006851377143637454979185919802042931646838620,281816538684227137607647391347250870109,30506011840789780536657630504728414,126335341539610382349576310891392942946362452916819942571341310670741399507079233605318496,1030072509522072030516449916770,34401353679209041055179220847966051,41216391910833381586024113912788836,20771574415885778080750279213037414,1505509191833118855313507333993,11683460267736217798799774760449901,20771574432812362868853365308766110,8478221253777206579208100652183765641580236564673097882005917232321772835824678586697158970423210,8478221253777206579208102087787480250417476641030546263199351550170281095418826544008381247633351,2535592581244467261746941900746,1355829187359520482812750169327888750983117,160190797707605215301508561628316055504,1366739493993920462556877825276936962291668,30506011845625926032568558944958421,114988526297878423198064207545011582934,20771574470293638699949872411949015,2535592586410618537686426302424,2535592586705838500459817056217,2387036154918914060811007277018,2535592586705838553236375189467,2308635765473929265058270472527553338292189,170161387127470619434140467533783349214,2535592586704703454788411045855,20771574463039050188133225646897120,20771574470289948774674386519701473,170160738060645488082415470385593694178,20771574467875787366965415567276003,2535592586705838485066654267364,2535592585819259739250352568293,2387020433717107794705136596966,2466267939044846263118873606119,1137859782614892520340727450669404077275159042162573681844886500823850373952195092179522530062704329209832,20771574470294228869703456376076265,19554540724909253504416020083357674,2466267939044485913588917712875,2387036154327915611930659239916,2387028897231223062003377092589,20203666994134294659068690996770798,20771653702082487701280215880284143,2535592586410618467291375450096,903469586076278390281444193804735766478564956463989951385685309426,923230103500860143901008988888897334812510116872561195874096101366,835967341557325368220425353663726722933883554549562271544635930621,95710825581735551695649778744997328895]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 113190990164538531008225215374553704349889353766009895808263092102514922561977809353677199612273338145958091613207443608814810984230237638578595256029737780129060202661824348306504694697372138031398242420428322105652685980223202282575103070254949422144523984715826577951981793301088254021939578973702172687355295430382408234000084254931848300353873229757611257606174849005408075061143839761801330817309424035217077226746562372160081905009102763497103260331798849039864004431046193118953923753855456611021956104055813952883943562857007405532257987475276033716139957465810574769963412336964925549016760586633437786245696058433339150865154192584169453370023359221742662157286785681079790784269065730108082042930059653407470535836174886211653489479929443084259578772815820055989452506350518752960890216711328425989155154873386946124696458790495008125856918986217660023826835812449273883790586665904073067579616636684005213030945438653288945965140196644823381922839292003352995846390231079110802605687566132267140438512511225520651756479032287887556614013233382163650297008400515012540922133979082104049315126927194325396778441086581917893107198462034960482936948048422026540293784104154641143133614055654582200738925277279856255715727260614409982133062263946153387710250659873586139057628484387701009914332931367002999893076677673758759704139172405211231331363161086540114436638120414361571936079280883520007114805766460247451643643227974718888720603904647309485565470021247282771013356268590233443208237193152163023385961164967955078428840078627284961446962544586161187778150701018748533897992781668796187517607582515494499754825994251880920508298297204230150975749918522632809561068838610005622518275338994772836586626814819242111184731273094083002450610581676097670554917470184769316252283102734824308394414647476796048662759093504616155071605023186319678427961885867738094118351859495794266183422495278891726220700658999372104304552658187873314162487082888694026583376357539041348423690372329534391957027385671468213195821354845633071674488085052861574312518866640895245639306513638989453575654301830095812279749762793697725870362872224394802067174798788776263193977066126314933444753356015226625797116722636084026913356798743591725559321048284219250224228545938878547396034992238051136211644950504579726180070826392435275547930381647512569986000022455980422412091120133620684377142269945098786484424754283357252625982793065874932391891104773745264001816513170532650651982998359541125806894846721280094445473328904605483619302543752602655740700095377149085773804431972118743914857528278270080960996017045419213140854462041662330155255966503884611396009020531103166658266176914333359925446316896145920009017906526990335508071466599708543700973602698556212287511504939543298398174606849664641944344753784333297498866524959211663470511823472731825231780898442298287624073592432432268288147466689249528062820435237411758399624117015244667420762643224224891784924377438942914724271235995813311552194945613368833932342254821156917288708951532685731787721798731881190742261165940202620354712345725279061316437678072017191421430958996846312482510919057448396953235368746939197554156177327633281796424785007729847828232647575464381211940132796255638987573400828028249375797511414777859950904290435084699324920846418368266919558971266489740753003941795314722762365513003906147921982279302152112787739325881200254856898348725012242563256509719718671332163407692373524708386674610960262729445806719085131052219659642913620972503012828621956569014619620465757016092734762959665850868667796522399736815629698787879146052283732704891859801783544506078889688503540364934037484698736804713839483103606861815719702663854373150229364561624329863287320710243904098591977584997525551232857983635280785716542331995921800666819308668720305624630454001347359207758444752233849678502623170218389400942901574843835359183539608971986207497899987380402264737676)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [19554540707981340478602855676753923,1305153123558599692064260925842848833395939838993938438,2109658992509538397338682898441,24942610376724702672906,30845568350569387112462,35569520300618982995993,3486306341977837621598560237594,1257893374254108302674739443739,1505452361840152808872506144800,32027421276050601654357,86237830053032770209346343771851011987254188554344,1312283014820553303238019151062271435323497,160191122315273628791132846360252496009,160188282282728922737135710437791774989,378511650151609137191006851378473433576112869395639688514264119566,91719977747162269585076155192832754408290721053000,28052081023275778061257235282543715683213675840776156770168583436435044852,34401432883192596205320257680292341,2386981746467566628293896157686,2297891169773721772634578991607,4199373111202884625542819265016,7870218727580943113280360727296505,35374632025900666409102808116214266,34401432907374064148775029998926331,34401353679208598333321451818727932,16950243382032016258489582540312554485351823869,138856393785606277432975212465941412148612199725566,103902887648453806321856248753622503185505551810159944847137220240108319806482730864592155344894015999]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 92852288830192706661256370016310640085523589814892336614599525430878970007883919415850545226258126642705111501806243697621573891387191386183484786211815831213565101753172305343161687662662576943265357425022967063110258160423268508152030424427363383329682941658620877556243704792195569208596707434733184631082661475153545563412222927633133441751229889216038013206175046337397732565005710306580284346113713342682860818384569016889545961817449943485820491647889131719026665338197006589216054543270705088192116418693097227580618151629032643222056692174912106369881527547707400644329683685688104691396179379336141729563380283555641391989516543420041745665553560416991064316443836941108222485044523593699434983541234673849109021400458743960249759349558175713396640938370630771740769598076767831425623939752983817023443773127302007477480446725587157816847713595581160448635296344635365722508520852801626918172408794974024779003745624044300970081243245244409090857286983756284287985252293826934067536476014484628765875029182384843098700299393787987931081608636498353101165249946130438860311941098268658786299222453443872887162370170823259043575833655154766705136588070921182847764944620299574535268918096626989346978638528284041402010541271986438911785449269328331035802351912672477166963695275377221676563093494751118316868052579783398464354623407850022679190031761268897749039093925494650343206597736777668301715581359461318713723828432798174205720818766046133915789640991411222596104011785049410978030221682210057522278872788584610073417634824100115624901866039628867287625778628717870917363100375392541046231348413151105398493786184018867308161050662669852456591341172365511410217302133691199038332548606919313755802605821192959846741597046423830378927870921441774018419043159166921740421260925605398590427965280421619164452261911774825503356498342009101239570929470132851656429191584026210509279012099684922866188020143768559344648647604831944470629255329243130985946667694879867319292110760782564930847179261315212929633331775485365525100114578454825615388948187396584404733281426512034697069564083205284816721634899616130310947306218230817777870194206935710599063811548423563337197121145263282785116289883929593489180021296015515990346923742710511152921484306217203930270765404110494810874097680937610689775740967640142594637437270978482309248088042192159705134612134388425458693872582035972760847960533636785049994787166013917156842835081251274169481666290745137529594944377556872702036559097841024535296336155604415915804250320193713329192997313442387492905563675292780477023539836881295427060698135054962388792261400807186117181588482763948367605733526543853532112414148314919339350293338151213226666762646097076189826580998195439677901358906866008674949789019354991323151479075122707205810738641257771636802627064792196482708109819798116815235062688925504701281126767891539516358354899395945856960754245393722857171131875625662933513022165038473272328192656640)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [36750256177261958511124,2387020429584964965630153964061,334985658634503497718150761527189813799,38944613459446694974918353094294057,63216369120714918189302884740550218617243501705775,69453588567981375603969848684295637890421044217723278807788116749691705592812165628210196140330695610,28052081000229675232261393872698666236931119785533199337973824445338467259,1901693513631441251749557550055,1882543288761397243925998293811462468849947464396579563946746204347084378038451183,20122051956264496017970337870822385,15421794640537021839269786335534199555531796316392077757380625703230523303190872570868,1034939118742665284931872976498710566682440910278115533531048580441418405777396585578010622973,11683430591026083576800907528616959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 12913938764626556709287656679077938691351480257366042568327064536003233794108599152983981147469509647840534249626156510689341979300332244373028485270756081328536448106278510326832081636837913222746812426873639984688414753770534381571993272401323615464329872795357571470362392387234035071077582828721077059125489433961948823899985959435893731950526876157977411364196694145492757196376432215073678358895352611453494600691810342831610727753864776997824980469671618355160624099220862870381207918974601123335107346208250264999682309735939059283169409344879875594110256382653423763208226700664687098361626112445396157198235521255355269409818801451730446968353160620504082154056323722621746776410998921306725623204882597085111171742910803199686376775272625580016467505079324383895614935777148629061927526633728559462918202579987783631932040331803256551217322919713721844631599823615311377913403200549349469681217447139221580441624180020454131524964369611498534247433929510192237647805436578059018750054943617780241666407840726911751033509962720744350619492518417117764587643309502199465144905203645009353153451802120728183172239152192347024812052473513430466427831715026358135215997245849287821185889700213837809551104401792686381353784187533202845585560291384293494439505837507411851401281469294118618262962736846839978922543402368863835904024058836391284792821468153977327162566516900223992516774144210325477032223104464164761871739397291504165639226261024781578569948479535122815078663777758441554334320460641720165920291316439746964079063718040744050801626215278482668402039318400542497468202675229700380951256908282766214172461148037115604635399911382318209347968130944958797765242727686601830384232116304835465690528695894948038180547350731968388498806949066187183109924278882747938113340884824889669613189802150464928970601415606217229345183745190687776326964601420970115158718097003023072229780425299602506015276118264936686040222896852026526255723738377695679973218593048468138556564898590757838179510126102254411827035058029897746324429323440621819029621380342763760580988025923359004766211746056187204690088131839380879233255085755213930020373304457161487017414244112903310258306768907919927841994224634604874455655138362613285408454389557551805591051081044111607459219341954388434509284440827376406014227170287609661080973683207398377060850257369478641046361965675999488730236509848700899344646276358702102467453121147203721676270783807538773597214602281210904587320819854846153249989601027849968457178494685236432817947366338461141812159046052970612761866309966767843505050739801574123624481574739669582538532458179887890436818637970438418911633558147056896992634018557695796138687476384816464109789680168786162549426712529998865625294146598350290216880672869419975214981973948984445729062966994108168223838102213560823075705127020337442052912301225750918905477811703622563791929009199829998975281182051418540498379936768015584944237093212458730781533020501669370301472086166606096622715611933952989711248402075254689135588385706517914682)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [418008580807266637468247109644360287095273854205731520062278450410]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 235 s22 15360 (Replay.Compact.unpack 235 15360 22660844445871432698831512540581186064905787789157816862626483141960362107273832726724268088216925265311521385455919256346822640979673815519539684257892627423351189747707683183554597431692926284968326962014633995528982536734911162924932750037275729166095935479262986680896581242782930722524616228660490414194597924286625911859997773359944754502423551205016679604666462854318437082805419389291019009318869607473631763483010024422932711568576261223986157214723680347571880857804040744181133460773994836061031790387303606054866171433258351954965539050223162067138453255578700028820928719698929317824317791764565545163111778685358898768390613990079905366022319028046304870812877198678021975647693211761553721987951473922415224764464446182476586215131792158648278406284436627613236514429908313965106647421628513878230194867148725140993948995315216458928024146166774783948248221161322183175445829009931159945956982078442037285611660964532036479673222431000527588521716620579458639468246103965771386211342411128691512578979882347785865601524892788141639977630119428436837457487388464662933175695981628840590047169980821823205674724830248434197993589452454473845992434090264852972672588512143272258259040602728673633926618155848587610017216779748624004392313665421102530765167495631601170261075514688756256464654123359760913807083833046466039053)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084469863702388714486385596189322757062547958934404595720 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15594
  rw [show get s23 15594 = 32566525313674753300084469863702388714486385596189322757062547958934404595720 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084469863702388714486385596189322757062547958934404595720)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b49 : f 49 = true)
    (b55 : f 55 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084469863702388714486385596189322757062547958934404595720 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084469863702388714486385596189322757062547958934404595720 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=47 ∨ z.val=99 ∨ z.val=111 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b86,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b55 : total t p u 55 = true := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b23 b49 b55 b61 b63 b65 b76 b77 b86 b113 b125 b127
