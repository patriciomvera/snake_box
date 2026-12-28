import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,true),(35,true,false),(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,false),(35,true,false),(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939850883) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 79791760605869319544422404)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)))))) (.fork (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 44531361898505)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834057990151) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107132035269)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 130306155323533)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583))) (.fork (leaf 52232238784527) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883088) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 51132995624981) (.fork (leaf 64327135158293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 122609976631447) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772475619))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642281)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 70926084186217) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833451) (.fork (leaf 8255332411) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4309287)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4325715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4342105) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4276581)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4440461)))) (.fork (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 97) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 91818415939715) (leaf 95118293082253))) (.fork (leaf 112711552966797) (.fork (leaf 47830836371463) (leaf 105015105872015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 134702322573477) (.fork (leaf 100617327796375) (leaf 12953575585)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 136617030250594996665729156) (leaf 137221566956385805480247430))) (.fork (leaf 121510062301381) (.fork (leaf 114912724033677) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 123709085556881)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 139103053717709) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 4506001) (leaf 4424145))) (.fork (leaf 4506065) (.fork (leaf 4522465) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 109961363914776)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 109962840309806))) (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6de02de866f41378037a1ebd83af01af4357a0abc02bdc3978197a04bd045e005e87cf60f3c073d0d9e82cf00cf7874f034f40a7a093c013d0f1ec1c780c7a1a3d051e011ee1c3c0c3d021e820f000f61fdc0fdd03ee86f702f77c07b83bba0ddd02ee0cee8277601dc1edd076e81b706b77056e016e8737419b809ba08dd803707d741eba075c1b5de0b5c035d0eae83570157412bb00ae0f2e839740cb834bb82970097438ba0c5c045d8217001743f3a0f9c079df86e702e74073a1d9c0d9d02cec1338033a1e9d074e034ee1a9c0a9d014e872703274093b044e004e87c741e380e3bc3638163a031d0e8e068e81476091c011d0f0e8387018770d0e050e808743838183b020e040e800743fd81fdbe07ec1bed05f680fb077b41bdb02f60cf6827b403d83ddb83bb01bb435da0aec02ed0e76c19d809da08ed00760fb6f07b603b686db416d806da1d6d835b015b412da016c1e6dc1cd80cda1a6d05360136c38d818da046d04360036fe1fac0fad03d686eb02eb4075b0ed606d6816b41358035b87ab03ab40d5a1aac0aad0156c3958195a04ad04560056f0f96079681cb43658165a032d874b034b40a5a092c012dc3c581c5a062d0d160516c0458385a0c2d02160416f800b07f341f9a07cc1bcd05e6c07983b9a0dcd02e60ce6e09cc01cd0f6683b301b34359b05660166873341998099bc1198019a1f4d07a603a686d360b4c034d0ea683530153704a600a6879341c980c9b0d260526809343898189bf02260426801343f181f1a078d86e302e34071a1d8c0d8dc0b18131a018d0f46074681a361a8c0a8d0146872303237812302234011a1f0c0f0d0386c3618161a030d0e860686e050c090d0086878303836060c1a0d0506808307037c1818081a080d00060ffa83fd607f41bf505fa80fd077d706fa02fa867d413e803ea1ef583bd01bd435ea0af402f5e1cf40cf5027a823d003d43eeb07ba03ba86dd416e806eb875d035d40aea09740175879d039d40cea1a740a75fe02741c75063a811d021d400eb0fda07da81ed43768176b80ed076d41b6a05b409b500dac3d681d6a06b50d5a055af015a0e5a832d40968116a00b587cd03cd40e6a1b340b35c06683a6a0d35029a049ac02683c6a0e35031a0d1af828d008d4386a0c340435041ac00683faa0fd503ea0deae0bd403d50eea83750175433ab04ea00ea87b541da80dabc35a815aa02d50e6a066a8135608d400d50faa83d501d570daa05aa80d543aa81aab02aa04aa805543ca81cabf032a0d2a8295404a838aa0c5581150215400aa1f940f95c0f28372a0b9501ca0eca836560594099500ca87a503a5781a506a54152a02941c95064ac0928112a00950f8a078ae07141b15058a80c5074560d140515048a804507857c1c280c2a1a15050a010a870560c140415040a800507f9707f203f286f9417c807ca1de583790179433ca09e401e5e1ee40ee5037286b902b9405cb0e7206728139411c801cb87d903d940eca1b640b6580d9075941aca05640965fc02c83cca0e6503320d328299602641c65063281190219700320fd283e940f48374a0ba580e9076941b4a05a409a5e01a41ea5075281a906a94154b01520e52832940948114b802907c941e4a07241b2582c900c943a4a0d240525f04920092878941c480c4a1a25828900894384a0c240425c1048004a1fc507e203e286f160bc403c50ee2837101717867102714038a1ec40ec50362c3588158a02c50e620662e04c408c5006287d103d1607441b4505a280d107517e0d44054504a28051079141c8b03220d22829140488388b831101114108a00441f8507c2c0f08370a0b8501c20ec2f06c202c28261403083d0a0e8581a106a14150a02841c85c1908090a088500420f82c1e080e0a1b0505820182f8741034140a0a090401050f02c1c080c0a1a0505020102e1c040c0502028201000161ff80ff903fc86fe02fe780fe077e41bf205f819f904fcc03f03df20ef9037c0d7ce0af802f90e7c833e013e608f800f90fbc83de01de7fc36f016f203790ebc06bc815e6097801790f3c839e019e70d3c053c809e438f018f20479821e001e43f720fb807b9e1bb80bb901dc876e036e40b7304dc00dc87ae41d700d7386ae02ae405721cb80cb9812e022e401721f380f39f039c0d9c82ce406703a720d39814e024e402721e380e39c0c7034720a39011c0e1c830e604380839001c87f603f6781f606f6417b203d81dd906ecc0bb033b209d900ec0f6ce0ed806d90d6c82b600b661cd80cd9026c823600367e1f580f5903ac86d602d6406b30eac06ac8156412b002b38796039640cb21a580a59012cc38b018b20459042c002cf0fcc07cc81e643730173203998766036640b3209980199c3d301d3206990d4c054cc053039320c99024c044cf802607c641e3207181b19058cc06303a320d19028c048ce01181e19070c8186068641433010c0e0c8306408301033c00303fd20fe903f40df482fa603e81de906f4817a067a704f400f487ba41dd00dd30d74057480ba439d019d3f813a023a401d21f680f6903b4c36d016d203690eb406b4e0568096900b4879a039a40cd30d340534809a438d018d3c08d010d200690fd407d481ea61ba80ba901d4876a036a702d404d4806a43d501d5303540d5482aa405503953e0ca804a90454802a07ca41e5303940d9482ca406503a53834a014a4125201281e290714c0c5034520a2901140e14f06140214820a400503f920fc981f206f24179203c81dc9c1b900b9219c904e400e4c3d901d9206c90d640564fc059039920cc902640464803261f480f4903a486d202d2701a40ea4835240a90129201498792039240c921a480a49e02481c49062481120212400930fc407c481e243710171380e2076241b1205880989806207a241d1206881a89f0544014487224191009120889802207c241e1207081b09c161006121d0906840284c121002121e0907040304f0d040504808243810181204098202000243fe20ff007f1c37e017e203f10ef806f8c0be033e209f100f80f78ff0778037886bc415e005e21cf1833c013c411e200f01f71c1ee00ee21b7105b801b8875c60d70057104b8805c079c7839c019c434e20a7002710e38c18e008e2087100380fd8e0fb007b10dd882ec00ec61db00db102d8826c006c7c3d601d6206b10d58055880ac61cb00cb10258822c002c70f98079881cc4366016620331874c034c40a6209300131e1e300e310318868c028c404630e180618810c41060006387f403f440fa21bd00bd180f4077441ba205d019d1f8274007443da20ed006d10d68c15a005a21cd106680268e08d000d10fa883d401d4436a305a801a8875441aa00aa3c12a002a21e5107280328869460a5002510e288314011470428002887e441f200f230dc805c880e443b201b23e0590099100c887a403a440d230d48054880a443920192381240224401221f100f110388c3620162203110e880688f02880488804443c201c22061186840284404221c100c11c0820102200110ff007f0c0fc037c20be101f00ef0fe0de005e10cf08278007843dc30770037086b8415c005c387380338409c208e000e10fb0c1ec00ec21b6105b001b0f0eb006b08158412c002c21e6183980198434c20a600261c38c018c2046104300030c3f401f4207a10dd005d0f80e8076841b4205a009a100d0c3d401d4206a10d500550e02a01ca1065081280228401430f90079081c8436401643c06403a420d2102900490804861e200e21031086880288701100e10830840840104300100fe083f040f803783f05e001e0877041b800b8219c18270007043d820ec006c1c3580158202c10e6006608130608c000c10fa083d001d0786d002d0406821d400d4102a0c128002821e4107200320e1a400a41012087100310604400841002087e003e07c0f0037020b8101c00ec0836060580098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0b0f4d8296c11b615c30bc98df2618860a330ba94ef262b8635510bc94cf262ae20c4891e4c28142ea60ca305424d72615921e4105bd8a72610761fda98e4c5a2418960ccb062482cc43fd126c9960085b52759317f3061587ce2659316890b0a87a54189215c90699493263f0635491464c2a7414a60b930bc9876f42ec609790b15878ac3be617f31ec482d6c6761354985298296c3cb61df30405858ac3ab6159b0abc8570c3c2a2a498b4185d4a64930a530af987fcc3be6080b052d8f6242eb627b09824c77cc2be5204998b8878227f130b930aad8782c3f1609089dc4c5d4c2ec61fb299c4c560412e20c489ec4c2a743d360a5b0ae187af417252989854e8294c451215c30f5e82e0c4d130b931d44c5d4c14b632898ef98756a45130a530f4d8566c3be6080b0ead8796c2ea6176305c94fc262e5215789784c56043ae20d3106244ec2614a615f30ff9877cc10161e9b052d85d6c2b86290985c98c4263d6617529084c294c50121df30ead85d4c12120b8b0fc58202c3c16159b0aad8570c3d660b929404c562c12113009840a8281415093ff18f0a8310c7be137f197008238c3f313bf1854e8ccc414a533f1855185a8c3d613df1854e855e42c561e2b0ef985fcc3d360a5b058d8570c6de317931378c77743ab93af1854e8294c3bba1f231a7885d4a59e31f630fd94d3c63c2a0c430ae1855e43d3620f18ef9858aa7ee30b5b0ba94bdc6153a0a5304258292c2c961df304058782c3d360a5b0b8d8236c766129718b1c855e262e323b10fc18f9c614a6158b05c587e2c3be6080b0f058756c2b36155b1bd84d1c614a6084b0b25877cc3c161e9b052d8236c6f6315c313d8c2e4c2f26176319d8c20cc2ea523b1854e8562c66a20a9d0fc58d4c43c161ddd0aad85e4a7d6316890529827242b920a550f0a85d4c3e4623109e58c2a7414a615f30ff98582c3be6080b0f0587a6c14b6175b044d8ecc62f261d5d1998c77743e4615c31698c310c2ea53531854e8294c2b160b8b0fc5877cc10161e0b068d8756c2b36155b0eae8570c2f260c431a18c7c8c2ea52431840585c6a70630a5505c58202c14d520318ef98202c1a361d5b0acd8c98277a3169d059e8e74267a3080105d0821842b012dd190a88566a6ba31d5d055185e4a73a31f3d05594a74619b21f790b5c82f627da31e110ac04bb4614da08a3069949b461a3209190bf24ab462d3a15d9053e8336279a308010ff98772c5f4215809c68c29b43f9128d185358202c3cb520d185858322c3be61e0b068d8756c1736326099a8c757446a31df3068d4f5463c2a175296a8c570c6aa332910f2d4954619c61d5c9ca8c228c2f25295184b68c54616ea08f490a8c202c17153e518ec785b8c2c9d3651850582f2a4ca322510b2d4e9463be60a5a9528c296c64a31df304d5489462fe616ea9e28c20ec16f60ac89a28c20ec2cf524518b4e821f43f7a1d729828c7c8413a120518b29855ec3ef61ddb0f1d87d1c16ce15970b6a83274113a0b6d1a88496463d120ba9128885b5416da16c7064e878ec11cd2691846c87f0c3b96329184058566a45233e4105644f2463d12165305bd8331c3ece1e97190882b24113a0ba9060e85b54196617d29588c20ec66230cc70b6a48c4619060d329e88c32542fa52d118ab985b526a2315730be9494463d121653060e82ea42fa616d5054b8d8463bb61f469308c20ec198d3a11841d87d9a54230c1d0be94c8463ece1e971600832725823169d0b7387c5c13ba28118fc9821f418a520118b448772417920d329bf0c2054124a16c49df0c20042d1209e10af0823427bc30a5313608ba843f8525e1854e82a0c2d061d5d068d85c6c3be6080b0f4d85d6c4d8231c09970c5c6c45c3080b0bad4f3863d1216530abd85bec152e22609470c776c16cd30e18bed8269a41c30c0105b38bd043bb615610fb08ae8256c31fd30be94cd86153a0a530af98c58459413561854e8294c10963b2118b0c77cc140616031a404b9862d3a0a3d069e8314a74c31e150f3c4a98616b6326193608ce8244c30ac90be98b18613e20a950bd449186100234010b444a18610161ff29830c200419021eb719d04be863e321f589bd0c5f6c2ecd27a18bed82e1a77431ddb15d0c576c3c8133a1854e8294c734216031b508bb042ea539a1854e8294c3b8617c305018ba863ee617529b50c2a7414a616031d104aa8610020a9d0eb482da42cf12ca1854e8294c2be61ff30b05877cc10161e0b0f4d85d6c113621209d90c2a7414a6084b05258592c3be6080b0f0587a6c2e3608db1090c9b042ea61f73176085f0c74431f830eae4a8862d121d5f0624488862d121fff0f2f83122684317910568490863d120869053482b2260431e110b68480863b220ad09fe0c58442da12fc1852185f0a6f830c7b0b3d8776c10760a970fb38f7065802089c96e0c5a742ffa15fd04ee4e70613c215e106684c7062d120a530fc485d4a5d831f73064187f0a4d831773062185f0a55830a430bc885fd245830c890544877c4698317b10f2049306148617910ee185fd441831e9b1fa0c77cc2ed52f418b4e82d9c3ece1ddb041d8576c19ce167b060382774151215fd13208276262831df30af5485062fe6099a9f20c776c2af52e418ef98296c17252641860085a742ab20a7d0f208f1063b8215d89620c28a4193934418efe8276248831ddb041d8576c2cf620418f20877c419112f818f4b8b004630127818600859ec180e2d8105448770419b12d81860087f6c2cf61e410af883222630309bb05bd87d9c2ba209d10f4482274193a1da90f1482b2279030c7b1640c776c2bb534818f4d8770a49031f250f7e8236251031f650f128295241030c010fed859ec19120a890af88ac0617621e409980c7a243ff60a070eed828ec2af61e7b056487bc41911210184fc859e27c031e151700c310c3af136018b418339415713a018f2c879025403081504ca8281411093c018afc85ce2580330010b294d0062b020c490ff98202c14953001857987bcc2fa5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36a10b0a8fc22696b1793052d8596c3cb61df30bf98202c10960adb05358cb2414a92b35840082a7414a617010f808f0d4140616030aa98570c3d36159b0ef98202c10b60b8b0f2d8242445520b929e1ac2004153a1d5d18b88346c163609090ef985fcc1642177105b88248414b61e2b062d8f80479512dd5840082a744b2a09d51d6a8cf143ad20b6904578ab9463ca25549d6ac20042d120a9d0529832042bc21de1045b856243aba31711ff88346c2e360d090ef98202c15160a5b0bad85e4c2ea6168d1de24955610020a9d05298cf142ad21d6905b4822bc55ca35e50f0a8ff9470aa1793041985d4c651234b89c2ac596c7ad217f30b98879ac2c692f9597f287f0a6f2b0a530bc98296c2cb61df30bf98756c15b60d330ba94965610021689054e87ffc4a4a15690eb482da42aae0b57063b8573c2f9e0d2f0b97822bc195e09af15728262463ca35e50f0a820545a2a1df30ac5820ac1a121ec91e004b45614a61e8b0ead85d4c602a17930aad8f5a43c1609310b9887e2c145e09090578820bc3a9a096d0b068e056155a1e351e0c4c05614a608331ff2cbe645fcb3ac904cd4df963b0e0b870eed85f6c2af60a970463890844d9135e5852a821ac3be6162b12744c7962d120a530f4a8272415ca0d091e328562a55cb168913b285e4c14b6155b0ef98782c1096162b0fc583124121216150b94859e24ecb16890529899941a12158b05c5877cc1016084b0b158756c14d60c490b0a879e46f920a549332c294c664a22a50f4a8e19478cb1df30b158756c5a621e789c32c5a2414a60b0b0ac587a6c121239a50ba982d6c11b617f30f05878ac2c9616790b9483122734b168906218570c3cf20b390f1585fcc18960c490b9487d42654b0ab30be948a9614a620a50ba98785418860a550f3c883c410d520a58b448756c11b61df30f05821ac2c9621849992c294c11460a3306518f6143d612525840085a24153a0a53191c8af14150215e10ef0822dc2b121d5d18b88ffc41a36171b0684877cc10160a8b052d85d6c2f26175304518ef1619461eb095e2cfb14678b0801054e8294c2b0215f31e58877cc140616030f4d8570a7d8b0801054e8294c3ffe1ed50aea8775417aa17d70f7b8567c2fbe083f051f858fc167e27790b918b1145c8a34b90ef98756c2ea61e1512a28d51611ca0a5492a2c31ac14d617f3040587e6c171638b89722c294c106608a304ef82ab45a720d09102c82e2a588b168905298ba1411460a3306518f6143d620d090ac582e2c3be6080b0425829ac43093d858b4482a2c2d161df30bf98212c18d6218586248585414a92e858b448294c610a17530ead8236c3be61e0b0ac58296c2c960909195c82e4a610b1e15062185a2414a637f90ef98562c2b96086b0f4d8296c12120a550ae182e4c136608e30fb1824e42c7208d91e028202c1496092b17bc83122780b168904c587b2c15e21f990b94879e416561e0b0475820326ff31689042582b2c2c560c49137c882a42b8621090acd85ca42ae2080b1f00855e43f321dcb165c49be62d122f79052a829ac10160b8b0ee58796c12120b930b948dfc42af20c39046c4bde62c7208510abc49de62d120a530bc98296c2cb61e5b0aad8f5a43be617f304058782c12621e8b0425858ac3ab6168b0b75829ac2b361f8b048488ee4189216150b94829544f72175306218a5c42b8527b98529824cc3eca1e8d0f5848ee62d1209890b988272413be0a5505568205415e21d4d0b6f878d412da3c189d5cc7f0c4d822a48995cc31242ae23cb98eb88c46259730839046c4d2e62b16179b1c5cc34242e620b310ad1482e614a608a304198277c3f860aad0acd8202c17160d09169cc5b7c126225398f1a825b44bd129398b448566c1736080b0f0582e2c19160d090f6485b4264730c0d13ec890e45873080119b08560248730801054e857543baa0a430bc885f0c41820bf493ecc200415022c6895ecc2a743d3a099d0ace87674173a256911d88f2c412120d0911ac85a242ee20b711bcc827245eb21793052d8596c3cb61df30bf98202c3ab60adb05358fac25eb30a9d0f918777443d220a9188c82e4a46b308010b44856042bc21de10ac48ffc454b216a305518ebc43d621d5b0ef982a2a54b30a530bc98296c3cb61df304058756c2b36175306418be6240b3080b0acd8be66148615c29bccc20041a02097116744ae662bb61fdb0eed820ec16ce1e971ee0496662d460be915744a6666512175298ccc98643e4621e9138c82e4a6d331689054e82a0c4c321f23041e88ec4421221e9068482e4c1a622ce90b0a85ca42ae21d71138ccc464188615c30f4d8566c3be6080b0565858ac3b9608d91bf84c46614a617530f7182d6c2fe60c5a930cc20042f262ae90aad82b045ad13c19980c890846422083b05538569c77d130198abd82dec3bb6083b0f5382a9c77d31f0d0b264afa614861791050682b442fea3f410585497a62a9a26a90f538f904484121e9852d8796c3be6080b0ead8566c77e12ae98bc9830f42cb617f3064d4b3a62d122f710624493a614861e789c74c2a2c14b633f10bc9483a63ffe1eb10b3687d941a65276985298310c6d423369997085d4a46d31df30f4d4f5a62ab62d698f0587e2c1a112569840085a242d020bd10be887e24121e1f0f1024499a67ce20d089d34c2a743fba0bdd1134c5e4c78d335510fe14b1a6100216890640857843bc20849045b8ef847fe20b0b0645877cc3c160d1b0ead82e6c60c12da985c985ef414b61df30b4d4a6a617b617db0fdd486a63bb617db0f1385c9c62a126a99908855345553083b0ad34caa63fb61e409154c2dc459513ca98f7182e4a595317710f714d2a61a3624a98ef98562a715308b10f988568a61530d210f3c482a63c2a0c430ae18dca63b360a0b0b3582952565308e506244cca6159216d51b08855ea5a530ca30ba94d4a616ea1f749294c594c2af61f7b0eed878ec3b2e1597160085f4c16da0ab29514c294c16b62229867285d4a78530a5304258592c3be6) (ReplayFast.packedGroup 6 0x15809fa1c2a744bba08d913ce85f0c3eb217dd04de875727a870a150ba94b50e3f8e0c2705138776c10760a3b067382a5c3ece08971fee4990e2ae20c1506624a90e10960a4b0ef98202c2b96171b12ee82362708717531421c5a0c3e7130438b68824447ab93f839f418c60c3c2216d105858222c3be60a0b04258752c2e5609ab0ead859ac6205318384008f4f457f93e838ff98c20c101626838bad8987275071ffb06038281c3bb6083b051d82a5c3ece3211044b8daf2610715f305f987fcc18161df30bf98202c1416086b05a5856ac1496175b06558295452070c051b014c40e180a261d1b01829525c070a4305e14d80e2d120a53047283394189217530ab8876442d8a09b30b544e00e1616088b0ef98282c3ab6166b130e829524ffb0bf30bf985b2a57fb16891b7e82dc45e7a1df305858562c2da20ad1050487a443d9224bd06244dbf6100216890ac0857cc17e61ff30605877cc2fe6080b050582c2c10d615ab0bad832ac2da2261d060282954198a1dc91a9e4f5f63b920a5496bec2a742be61ff30b05877cc10161e0b0ae587a6c2eb6089b046c898743aba17dd0fe14f1f66ca208d8963ec5a742c7626bd0f1d82ff413fa1ee704ee4fef62f061d5c97dec5d4c19ca0a5493dec57cc3be6090a95dec212c189133bd867883122477b1e890aed87f6c3bb6083b063d82dec64220a891f5ec28a415912ebd992882b126d7b24ed044e49af62bb61fdb15cc8776c10760b170f4b893b4642124bd86258292c2fe6080b0ad5822ac4e792f3d8b95826ac4e7b0c0506624ecf615921fed1d364ccf63c0a1ddb0f434f4f62d321580969ec26d412e9353d8ab8891824a7b0801058d87c6c113617f305058782c2b560cab0b058c8f2547b3ddd04004c8f62b020c0505b883312587b177105b882c7a487b0d1b14ee877cc2e6228ac901ec244418913fdd8b4e856b4193a089d12768af7613fa0bfd04ee48f762f46251c9eeec57cc475a15809aeec2a0c3ab925dd854e833f47e3929dd8b448346c2e361df304058562c14963b5c9d6ec782c55bb089b0eae4cb7614a60d1b0b8d877cc10161e9b0bad89b0454923de0906ec7ba42b013f5d854e8294c1406160305e14ed7618921d7104844cd761796221d04844f57615a216d11010826443c22246094aec20041a36089b0ef98782c1616160b1d2ec2b442da209911f684897610020a9d0eb482da43e9e0a430bc8825e415a2369d0b154be763d220c489bcec290c175d279d85858322c3be61e0b0ead82e6c4e392d9d860085a743ed208e9066c4a6761892319d85c882b42433b17d31f4ec7db475392e9d943085d6a6d3b1df3058549a76107616e69d4ec58742e392a9d8b298576c3fb61ddb041d8765c3d2e32a49c4ec75b43c3a309d8b8687732413b23ed19084fc762dfa1d5c978ec79041a320c44938ec98743f853b1d841d87a5a563b0a970be94cc763d1e15b10544884744f420a7a928ec778c2fa5391d8b158756c7c021752908ec30042d3a1f69057482e124c3b0a530bb98ba82543b1df30f6d4c87612e21580910ec282c2f153c1d862c87de2583b1e730b0e4d07614a617530b418cfb2503b16890ead8236c3be61e0b0f258592c189217310fe44cfb61146379491f6c20ec184d3ded853087e84678a32490ac04e7b62ca6157b0fbd8776c3c761f4705b38565c2daa089d04f288bb63fda17d29e76c2a24191215b11536493b62ca60c53042985ccc14e617d29fb6c5a0c3f852f6d8f2d82e4a6edb161904ee49db63c761ee69db6c79041a220ac899b6c2e143f0a16190f314b5b618020bdb05c38790413821ec105c2485b618c61e8305594b9b62daa1f150be9499b615461d5c9d36c7db42fa52a6d8f7882b2264db20f10415489b613ba158515684b1b615360ab90405828aa70db0c7b1436c776c3f0d306d86008cc0419120cd9063d8286477413bad85b685f4a575b0bf119d6cdf04191123ad840082a7414a6162b068d875746d4209031854855e27d5b0a9d05298280c2c0615c29d56c75d410192aad855187632655b08d904058772a795b2ad104ee4b2b62ab61e0b0fc5492b62dce09dc9c56c77cc515b158b06844c2b62bb22ad11f96c7ff413b92f2d98a08296a6e5b0b110f2049cb612da38149d96c77f413b92b2d844e8ccb6103a0ac89196c2004153a312d0f0085c04173a085d16ea4c4b6153a0a5316668a7346f9a3f4d0b018240c133a179d0ae18edd43d36159b0ef98202c171609090684834c44d6937cd840085a242bc21de1045b828041a022bd916ea87e0c5aa228c894e6c20042d120a9d05298280c7e9a15e10ef0828041a022bd912648b752599b0801054e8275412021f010ece87e744a493f4d840085a2462e2090906848ce341a620b310f648272457b23b750fc18c9242b020b210b908b6a42ec6384d1926877cc6899324d85298296c2f2608331a5c4d13614a6244d8ead8a922709b3d890ae1877cc1336159b0bf98202c19963cd10ff48ea32671b080105298afd4621a2c8d1052882a42ea634b50f918cc9411820ac118da8ea361a3636a1055c8570c791b214106154b23610021689054e87a5419ca3c2914c48ec24189237990b94855c43ae21581041c85b04633227690eae8570c46d20d1a9886c2a0c2c722e0c9f06c7c142f252e0d8b4482a7414a620a51cfa877cc1096162b068d87b6c18921d5d1b50858542e5208a90b41875e42ea61dbd0fd94afd642ea36f510528e7d43be626b506418add273eb0a5304358296c14aa17930f0a8cec26deb0801054e8294c3c662b750ef985e6c14b617930f82877742b46276904588edd4649228c913bac24842b013b75959a8cf1256eb1689054e8294c10961d5b135a831242ea61e9d0b948ffc242eb08010b4482a74476a3c290624825c42e5215710eb88d3c45f6a1df30af989ad42b021e9d0b608da625f6b0a53052d8f6241726179305198c462476b0a531052882a42ea634b50f9189ad4636b1df304358f62414aa1615167449ad62d12084b0b158346c1892))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a230fb08790261b70c010b2987d843c8215db05ed87f6c3bb617db041d87d1c16ce1fbb05438241c3d2e2e5b064a8ad8461352e5b8f448594c2daa092905f2857946d35225b8ed68b16a78b70c0d1e254b16e7936385b122dc30346895385b8afc87a242ca6391b06678a2cc613616d50614824a417ca15e50544831ec2cf61ddb041d85eec3c0e0c87054b87d9c6d370bd90be98b9ac2e3a1e731fb18202279371f4706638776c107615db0b3d8fe2a61370a530ff282c542d9e396b0662877cc2b561e9b052d85fcc2f860b9305ad8c422723716530ad887b9415120c7b053d859ec3bb617db041d82a5c172e0cc716f54b06e2ca60c89063d829ec2cf61ddb0bed820ec3d0e1f87054b82e5c198e1f671cf587b945bd716d51c758325456c139eb8f448594c199e160514598e3ac2caa092905f28b9ac2e3a17d30f17829cc615608250b674e3ae2ca616d50ff283254162a17d30b6787db476d7396b0ef987a6c14b61fc30bc98220c2e460ab29cb5c294c13561d5b05628f9ae11c617529735c7a242ca6092905f288bb42e39326b8f448ab2c74560ccf14598ccac19120c7b053d859ec3bb617db041d855ec3d0e1f870f0b8591c198e1f670564858141652089519b185b5465561e2f040e85c742ada1fd90bf24caae14a61d4d185585b3c104a2f6305b185acc4d1130ab852985b8c70c60a5b0ef9826ac3ab63d4305624ccae18021e890f388c62c75260ac90abd82dec3bb6083b063d87f6c151237b30f204e8ae18021e891be5879c463163a930564855ec16f61ddb041d831ec3fb62b0105444df2e3d1216530644831ec2cf61ddb041d855ec152e0cc7056482ca4112a16d504f285f4c2d662593128987f0a55971e890b9283494199e16cf062c89e04162a3301041d82dec120e1687066382b242daa1ef114e88594460d93d4b860085b542dca0bd9057c8328411f1314b8ff282c547a2616ce9725c5c94199e1ee515054e92e126215b1066785c944e653c4b90c5876b46897384b12f98de2a70971e89052488ef465163f8b86008bc2c1911378b86008f24410761fdb0b3d832241512318b0f2082ec4199e172518054c62e2be238f290c5c30b46d1625f31db94da2e3d120a4911de8b22c6517167b041d8fb4c64212c8b86008322415121db104d8828bc3c820a2d1d054bc2e151209b10ad887904199e1725127948c2e1802165304568a88c3c8209b105448948c18f637c10fb68776c3fda2b1c9d05c77c43c5d2a0b869285b3c162a16d50663820ec3b5a20809c05c7d1c165222909805c30047922083b0fed859ec19120a8904988eccc3d460a2f0bd8893cc3c8125f3860087a2458020a970f4b8565c3bb6083b0f1d831ec3fb61f7b056482ca458a60c2d1da9493ce3be220f29c79c5b3c3be20d251079c78bc3ce215f111494ddce2daa09e50be94edce1802169d06168f24410761fdb0b3d8309c2dce0c8905448e9cc3c820bc10aba8a28c7e593a73860087a242de21ea10ef882b243c5e157b05168776c145e0b670b3a83134193937b3849885ec44e660a2e95d9c294c115a16ad0f17828bc3d4627e30bc985f0c14b6165b0ef985fcc13561d5b0b5585d4c190a0bb30f5987594158a16d5058a85b3a51670ca31de98cccc2f253f339d198e4ca5e671753042185f0a4e671ea31d99c5e4c2d0a33338b2d85fcc2d553d33860085a84114216f89299c22843ef13933852985e4c4bc61e5b0fe18202c3c660a6b052a4e8ce132a25e31fb64c8ce18021e8904e88574418a20a511db64e0ce3e9e0a0d1ca94c0ce180209d10ae8822843d821e4093e9c7a8c2d093bd38b928328c3eca0c8491e9c77cc49a53dd385298312c2c9617f30f05878ac11b621d3976985d4a7da7176d04174bb4e18863a609b69c294c3b2216790b15878ac3be617f30f4d82d6c757124d38b1582144420128d385298212c2c961df30f0587a6c11b63ab89da9c3224151216f104f8879043c5e17b10516828ba72a70a53052185f0c3d36099b0ef985fcc2c561d5b0615893a43d2a1e151c214b14e18022c01054b87a5c3bb6083b063d87f6c3b5a0c8905448ce4c2de2359299c9c300419120a890b788ac026b2734c119b14964e3aca3c129cc9c294c2e4a17650bc982e4c14aa0ca30ad985d4a752709f10f78878bc452716cf1c3185b8c54a21ec49249c7a242ca609a9054a8322418f6167b0eed820ec152e1f671989c5f4c4627156d0b8e4f44e70c616e3175e8296a4a271689052985a0c2ea61d5b046d877cc3c16082b0b2583124122208e50b9c4f04e2d121e9b04cd877cc2fe6084b06158312412223c0097f1c7a8c6fc70b65054249f8e2b3625e3040587d8c5ed923e38f5e875727bc717531970875726bc7093d04ee4978e14a61e9b0acd877cc10161d5b0f2d8db8e72a217529371c7c2c15a13ae38b448b0e46ac217c3062482e6c2c2224e38f058322c19a128e384108790261c716f10b2885ea27ec70c59047c4bd8e2d3a1ef1041285f143afa161299b1c20042d120a9d0ab485da43f6e09cf0667828bc2e4a1ea30bc98296c2cb61df30bf98212c2d560c49055885a1268c70a5b10188796a70c70d250b7182e4a60c71d6316084818e113a16d517d1c239c3c7616c693d1cab442bb238a30adc4ce8e135216d491d1c5a243d461793052d8596c3cb61df30bf98202c1096172b0b55829ac1892176505588c02414a93ca38b71833325947169d0aba8a28c71470a3d04ee4a28e2d3a1675063e855d27e471d9106244bc8e3d1215db0fed8776c10760c7b05b382dec15123ebd064e4948e1512345119084a48e18021dad054483224113a0bc10404827342ce92a238f448594c3fb62b99041d87fb416f61e9719088e9b4159120239ef6820027f870b93052d877cc2e5609ab060282b1267871689052987e945b8708f3052a4d70e3ee216e31fc44e70e100217a106308560243870c7b0b3d825ec3bb6083b0f1d8339c152e1f67064b8ff72598708010b44857cc109628c397ce8560261873a5d04004830e1322) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22a50ff282054199e15a30b9885b3c2c121e710512879643c820a191f234f0be14a61d650f4a8bf3c2ea60b5b0bf9878ac2ea2210097e7c7a242d660c43047187d8c2b8616cf0f178220c439e16d50b8a82b244a52082e90e7c7a243e8e16c70eed878ec2af608e715964cb3e2f722a0f1073876845d1e294f1ca7875946e9e0b930fb187cb43c5d374f8b4487a2414b63d690ef98272410963f1706248e02c2da9394f85068913a529f0a530ba98756c16b608db0ef985fcc3c16158b052d856ac2c9617931edb82e4a489f0a531d5b877cc3ab6175310db8295414d6166b04058282c3cb61d9b168b4f63e14a6084b0b25877cc3c161e9b052d8236c521217c29747c294c3ca60a0d13fb8b43c5085328f8b448796c2ab63d6904058782c12620a6b0fc58295412121fe50f9485b546fca0d150fa382e14148a333c9687c5a2410560c2b0ef985fcc2f561d8b06358596c12120a5517fb82e4a541f33f70b41828344fee1fc30acd8202c3cb617930529820cc5f293ff793bd8294a5fef1f450f94834524fef0a530f19828cc44d133f78b4487a24536e1d65184b830347dee1df304258fc5c76ed3ef78b4487a2414a61e9b052d85f0c2f260b930f5985c8c16c6175305ad8236c2fe61e0b0ad58316c2c9635771dbbc5b543e8e1ddb0abd82b2416522b289abbc5a243d12089518a582c5476ce309b0564878bc3dc61e1d0f38855ec3af60b7b13218776c2fb6083b06248761c174e0987055385d942f9a1e05066785c34109a1f849edbc5a246972090906248990c797129b7979b89d9c612d21b78529856cc17660b931aa885f0a756f168905298562c10d61e9b052d8242414aa17c305c987ca43e8a1eb318934bcde3d12169d05298594c1a86165513b38f2441076098706238e95c55ae1df30ead85d4c2d6625d7066785b9413ca17d3054b85a5c132e15970eed85f6c14761e3b05b382a1c3fce0d070fbd8227417b20ac90ed48f75e15f21f7904be8790a4baf16890f448b11c5b2e0a2f0ab68327416ce1ddb0abd8aa5a55af168905298562c10560aab04358296c14aa179305c9856cc16c6175305ad85fcc2b563e570ed08855c199e1605044282cc41892295793218885c2d9d2157928b87ce27caf16891a5c824243e520c489d2bc7a2414a6084b0b25877cc3c160a5b046d82e4c2ea60b63047187d8c2d9e1e2f062c87f14144a16050bf88e7b415912d978b4487a2414a6165304258756c2ea616b30be98565c3c761f7b154bc2b2416520c490598822142d5617f306358596c73253097938b820ba412f164b06244fc5e3fca0b151cb585b3a4e2f1e89102882b24112a259110314f45e54ce0c00968bc2e4c3d6617c2928bc294c10d60a5b052a82e4c2b660b631289830547c8e16cf04c28885e18b21fc49e0bc7d3c41f62de70eb28be542d0630e71152877cc105609110b9c49f9e516630e71152877cc16620aab04424b79e4ece16890f44820bc40a20ac90594896441892089d04728239c5f2a1e3b0b4185b1c61ce16d50ef987f9410d60a549873cfd9c14a520e785068e71a7ecf162b0ead8874a6ecf3a470b4e49d9e2c1a082e9db3c7a242ca61fe50b2a82254192a0b15056485b3c2af61f7b0eed878ec3b2e15970be987f4c76d52a6784e88574418a2372c9e33c756c58cf23690be14d19e127a2467843e8277270cf232d0fa74a19e51a20a549833c7a242d3a16530b7282064794e0895064a82c541592157b05bd87dec3bb6083b0f1d87fec3b0e09870b738565c55a21e050be98277418c617849e53c5a742daa37e50fa38331c3bb6083b0f438339c180e0cd915688576418b209dd0f028f49e2c7a17849693c5a2414b63d690ef982cc457793127852985d4c3ab60b5b1b13c77cc2fe6086b0fd58345414a922278b4e855ec3af60b7b0eed85f6c10761ffb05438211c130e16e7066c85814183216b90fe2827742cfa08f89ae3c77cc16160ad09ce3c30043d121f2d0556878bc145e284713f18b11c2f861fc306678760c628e0b2905648ceec2af61d7b05bd85dec3e9e1ddb0bed820ec1476314b0fa382a1c3fb63e470683828647a961e4098a3ca3ec2f7224469f23c5a74180e16e718564991e7e5a15d89d23c20644f452a4784e8857442d220a1114434b11e3d460cb11d994911e2d12238706244a11e14a6084b0b25877cc3c160a5b046d85e4c172608a3110348e1e14a608e5048885ce4780e082b061587dc43be617f30bd5831ac2cb63a87852a82e4c2b660d149143c7be42ff21f4f05068ceec55f538878eb985f4a510f0a530f9682ab43c5e0a2f14838bb4c2cf21e950b9c820ac18562d078ef985fcc3ab6165b1b714a41e14a6162b0f15877cc2fe6082b052d82d6c6c020b931103c7d8c2ea53c07847285cc42e72160906158a01e2fe61d8a9803c8dec2dc225f30afc8283443f527fb8b29831ec2cf61ddb041d85bec152e0cc70bd485b54183a31fb8ef285f4a43f726fb0bfc8abec67761f4e937dce0cc3b5a326a957dc5a242ff21f4f107d8312411ca3c13187d87f0a51f71f4f187dc9b044a2520fb85298212c7ba61df313bdc7a6c14b61fc3041985e4a46f71e89052485b2458f60cd5160082a5c3d2e1ddb041d831ec3fb6227b1d3dc30043ec215610f20489ee7f16091d1e254b1ee47761ef9050685a242ff21f4f19dd8312410963dd313ddc77cc2d061e9b0fe14ceee2c2a36d291ddcfaec3e9e09f91c194d6ee3d2e25bb9d368c842737716890ff28db4c51a60c489f5dccf6c56762abb122d857e458352abb845685ab43c5e0a2f18a58e92c2e12167b041d8331c2daa1ee506678a2cc2bf23c5b15d94acee17f21dad06008a0ec3ec215610f208576c17b61fdb061d8776c2fb6083b051d831ec3e8e0b670ecb8211c3d2e15870f84856c473d5283b86008303411c21d610f208a88c57b6314b0f174af6e6db61e8899edc30043d121e7118c58896c16120bf9186d8303459b608e10f208db6e2bb61fdb0eed820ec3e8e32111e6dc24a42da92cdb86008c52c3c5e) (ReplayFast.packedGroup 6 0x3bc8adf0d4f842e0a179339f0d0f843cb553e18b0482e2c87c3080b0535857e414a96de1951182074573175e185c9957863cb6080b0acd82fe47d5959e18afc99b82d3c30d310fe4835041a1151e1854e8294c1496164b04058782c2e3608db2b70cd0c43ab966e18b448294ce6c245610f2996d842c3e1f6f27b0877cc10960d1b30708596c3cb617f3040585aac14d60b6504428295416620915062458386153a179305c985a8c2ec61d5ca7b0c294c10d60a5b05c9856ccf6c30b65052a56d86142a08e317208e5aae6c33ead044f82fbc3d36099b0ef985fcc5f3e16ab0bb282cc411094561840082a7414a66ba10ef9857cc13560d1b0ead85d4c51661f6f05778be7c15ca70610eae82b8c17261ec50b2d8796c2ab60b710bf98202c3c16158104a58566c3f160d310684835043f9216330bc18570ae0c308010b4487c8c1906179315748de542cb60a6d0ae485fcc7ad21e6b0fa0828d2d7430a530ac582aac10d60a5b0bc982e4c2e466ea11459828cc7fee08a30fb787bbc181a386304f782cb414aa1f450b04824c44a7216eeb750c5a2414a6175305ad85d6c3eb608db0bf98202c14161e0b0ad587dac3fe608ab0b8d82dac2c966d2106249c2843ede7d210bb282cc454020a54b850cd514102a7f20b050c5a8c15c61d5cbf90c5a24da420c493e9092c8414aa1f450b048242416620aef19e852c862d12231f04e482bbc67a20d08be90cc49c2eca1f6eb690c5a24153a26430b0f87dbc2d461d5d0f5e856f416ca0a550554832a475594121840085a243d120a9d0529825a43ad20b690bb48555c3f6e17cf0457878042e020b9d042e8ae7c149216c9341082a943d4a16cf06678be7c51665c40b410cd77ce04148218fb682acae04316890f448294c84820ccf1623828bc3ada15f9266096904a9820c2905f285794a38217530ead82d6c11b61df30bf98782c14b615ab0b2582e4c1892264304178c4643a9a27671396547062ca616b30be985a5c3d2e09970bed820ec14760a870ff38341c17b252c10b67989045f3d52c18b4e8350c18b2359f047c859f43c854cc18fa782d94454954c18b4e8294c2ca65a410b6a87d1c118e0cc70eed85f6c10761e870fc38339c152e0b97060385814e28217530b5985f4c697e1df317cf85b3c18b2359f0be282d8c3ce20b930aad8782c3f1609090ed08336468ce09d8b8a0c5a243ab60b5b046d877cc2fe61e0b052d856ac2c960b93062482d8c52ad5a418b448294c162a54812a2085b3ac4831df32c40509063dca15f93820571063be60a5b05c98238ca883175305ad8236c2fe61e0b0ad58592c773d7041860085a2414a64881115287d3ca302175314a78756c16b608db0ed0877cc2fe61e0b04358296c2b56164b05c98312416c60a55132187f942d9e16d51e53831643e8e0819050c8df7aa30316890b2985acca90216d50fa38231c3bb617db0aed87e1c152e0b970be987db4697e1df304258be7c189216cf048a8316450ce35beaa40cebfc162a1df30b679620614b66881847182e4a91030a530f4a89cfc2d6632ff1d7f877cc3d360a5b0bc982e4c2e4608e30f5987d8c2d9e15c30be1878bc162a0883060687d3c5baa082f0ed085db4553a6a0137008d2fc172e17970bed820ec100e1787066c877142f096e018b298d17c2fa61785054b877143bb61ffb066c5a8061802169d0b298586414321e410f2c87fc457fe34bf0be982a5c2d2e1e970eed85f6c107616bb0ffd82d9c16760cbb0b7382764193a09dd063e8dbfa57ff169d0ecb82e5c3bb617db069d822ec19ce1ebb0bb382774193a0bb51b7fca91c2aa215a09d7fcfc5c61ce1f4e997fc5a242d3a16530b6a87d1c118e16c70eed85f6c3c7615db0f038321c3f0e0ce7054b82e5c11ce17d30fb68d2fc3be6084b0ea58e5ac61ce0c490b6787d3c18b235bf0f2d8202c2b361fd905ec87de411f216910ec18570c2f860883060682acc3e3a0c630f76827742d52167d0f38828926b7f0c010bc982e4c2e460b630fb182acc144a1e2f0441879c43fe221090f208768414323ca69a5fc294c3d360a5b0bc982e4c2e461eb305598220c2b85273f860085a2414a6175314a78756c16b608db0ed0877cc2fe61e0b052d878ac2b56164b05c9831243fb20b63132185b3c623224e90fa78c52c18b23ca70b6a828643e8e37df8eed8576c3c0e0c870fc38790417b2253305124d77e14a61e530fe98a2cc199e1ee5067285a242d3a16530afc8817c2d9e345f1557877cc109617ab06248897c14aa1fe50b0a85b543e9e1f47062c8776c3c0e0c87067382a5c2fa62e5f040c8586417b209dd0b21823e25cbf3ca70ed08ca3c2f26172304518f17a44bf356f06354f17e188a0c7105174d17e2ca61d871bf28776c3e2a2b1c902fcbe7c7f3f1df315574be7e2d12084b04d58ee7e4c860c4895cfc57e4533d339f8b298331c3d2e31fb0b6a4d67e130e0c470b0287f12533f0a5312f78b7bc7e3e1e95144f877cc743e1753046d82a943d4a1e0b0b678333c2c96231e944fc294c3ab62e1f0ba94fc7e783e0a530ba98e87c3be6261f050a8887a463f16890f4a85d9472d60c490ef9855c42b160a5b1f06858225c3f3a1f0ef98987e72d6221e9d0fc296c172608e3110fc2a942d9d3c1f8b448756c16b608db0ef985fcc3c160aab0ad58592c154a1ea50b678333c4c8608850598831225bdf28b30f528333a4bdf168905298cb3c3e9e232d0ed08839c655e1e530fe98a2cc199e3c1717b787a5415ca1e3305198f0a42f260c4911e98296a5edf0c0d1e48820ec180e0aa70ad385b9c72de165b1ab7c5fcc185628429cb7c294c2f260b930b91820cc11460a2f1557877cc10b633af0f9c830ac2fe60c6b052a820543dc61d4d0f86820bc2d3a096d052687934116a226c99d7c7a242ca6082f1028825b415920c9d05b38239c3bb61e3b054b85b1c4d5f17d3054a85b52555f082b14214cabe180230e70ef98562c10d61e9b0bcd8296c2f260b930b9182d8c782e0c0d1e48820ec3fb60c471e17829544fce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5305c187acc3aba7c2905c95c4a614a6162b0ead85d4c18861e150abc5b8a6140a0c49059882a12ac530c1904ee598a614a60d1b0ead9ae42b4531793199982a1294530c010aec8276413823a00a114ce47414a57c299d288346ab853168905298319414097429845187632a8530a9d0fc58f9c43c161ebd0aad82e4a90530a9d05298562c17161f8b0ef98202c3c160d1b0acd8556ca7220b92a3e4c2004153a5fd12fa4828fc3e021f9d3ee482a942c3d7dc9ba64987242f260a5b0f2d877cc10160acb053585d642f321ea5040a9ed8415dd61c98bac87a9415de0ca3296482054a6620a530471823142ea61d5b0ef98562c10d66130a964c294c2f327e310b6582e4c2fe608e31fb85d32614a609f90efc85e64fc6216cb0f5285e4c172617f305778238c16b62d28afa4c2a74b9121793052d8596c3cb6155b0ef985fcc10161e0b0af98212c1596172b068d8756c3db60c9b05358566c3f1669490bce96e247d596949a92496924140a41492dc897922829309f90efc910c2bc9308012c84930c488623b330f988fd342c421580ad24c20042d120bd10be885822a493528933c48566417f208010b44921242b026f8905a085824168a58498ab88aca414a94849852991b44ff121753050a9ed82ff1328810b228a2cadf1316891eb4824241a6233c8b3c4c2a743aba4b892dc4c27e43bf27e30a5c4c200414a617592f449f8c42d3233c5040a8fd343e820a5505a0830f42c120c830b1c823142ea63ff1062189b0413ea1fb2af44c20042d120a530af0877841a0246d10bcc8ffc4102a28810ba95ca26150608b8a944c20042d120bd10fe899742b91308010b44857e4a8e27d0905e885f44121e670904bb832943aee0c993f84859843c117f098ac587e2c3be61e0b33388556cd101670985298328c2c12158b0fc5877cc3c160d1b0ead8556cd7217d09840092bc48a123ead35388566c2c4232aca284d602488125909b104820048212162105908cd7411b1410984009e8243be615cb1240829844046158113fe82162f41308010af982b2c2b02085905308c4b2c4130801054e876f464920a9905c98560412b60a611e3e5102615ae0ca5066b5602610021689054e8294c194616a329e8892042c420a6132f8826f43b7a0bbd192482e4c2b020a5b0f2d8578417c21df3040585dac3ab60a6b0ba99ed842f66080cb2f8c20042d120a9d0529875741636171b044d85fcc10161e0b0b6585d6c2c1608590ba9856044ed21e150af0877847be14af1844c83264d4e242f0b178c2074767942f1840085a24153a0a5331b8827843bc20a010ac495dc4172608c5047185d14cce21df30ac5821ac2c120a551c74828cc7bc55771854e8296c2cb61df30bf98346c18561d5d0eee822e2c6e3080122b882e4c14b6095b0ef98282c2be60bcb2638515c610020a5304628238c2e8a66710ef98562c10d60909052a8298414661581174e85d4acce30a9d05298346c3ab656e0b538c2004116e3ead0f4d8566c3be6080b0af98772c98e31581053089202a8e352b12368930c4f3a270710f5282fba90e308e328f05c1c610020a9d3ad8876f4118a08e33dd88c5c42d32312d19e282d042c117bb1840082a7414a67a310f91877742ea6210905ad858842fe616cb0bcc5d6c6153a0a5305c98296c3cb61df304058212c2e5609ab0ead829ac2b360c052d5882854102a17533f18820cc137a15c2ad58c5a2414aa16c50ab88aca2a5630a9d05298328c2d465d313d98902c43b7a0b93052d8796c88621df304058756c14d617530f0a9ed8281630801054e87574163617f30b6582e643f321621159a5ecc614a67f910ba98285411c6533185c98796c10160a6b3db0574c67d5a0aa50acd8766c113e080b050582e2c3cb6166b05c985d14118a6131852a87c142c117e3184008296c2ab61df30f0582b2c3f1640310bcc5e8c610020a9d0ede823143aba0d1b058d877cc2fe6158b0b65950c298630aa50f5287dbaa86317990b108242288630801052d8556c3be61e0b056587e2c3b3240318b1082c8412115fd1840085a24b3a21e810fe88243caba279d10552875dcb6c27f9118e054f4614a615cb05e5877cc14160d1b0ead8256cd72155d194599e742cba33b333ce8517462d463b32bce8c7a9412ed59d1840085a24ab220a8104f08578417c208b70500834042b120b892dc89eb448da31ea5066b5eb46153a0a533fc8935443ca60ca30fb285e4c14b6165b0f2d877cc2fe6080b04d585dac3c360d1b0b4585aac2c360adb0f858566c3d0a0cb121a8856548ea20ae331a8875728ea31fff04e287dc42fda20e90fa185b0c2fe963518641883a286a320e936a885d0c19a16d51850685f0a9aa30a530ba98238cb6c20a1505c98296c2cb61e5b0ef985fcc101609ab04b585dac1a361edb0b55879ac14d6159b04e287dc4153a6051222887a74f6c217950f42832c410865451051a8aba2a8a316c30f5a82fd288a30a9d0eae82e0c5b521fb30f7a857e42f856051858282fe414a97f91854e8756c2eb61df304058296c2e361793305082e4ab7230aa5056b5ae46c1c21752a5c8ca3842af57391b4f082002a7231eb30bb189bc42b857d91854e8294c10661f2311f18570aab230a9d052982a943d4a59e128089ca443ede0aef060285cac11560cab0ef98202c14160a5b0bad87c6c2f260b9305718238cadc172918b4490844e1220b05068285d942f260c49052d8556c3be61e0b0b9587e2c140a15710b045c246b6225f11047182854e7c20b92af88c587c140a172b0655877cc14160a5b0f8d98382b6230a532688828142e5608ab0ef98202c14b6175b169485e4a9a2316890529968443be61d5b0ba98328c2f26165b0f2d85fcc101616ab053587a1416620c49060a82fe4510166118b2982a5c3f2e3886ad08c562c14b6179305c985c141a8a1608a108c294c10960a4b0b25877cc10161e0b052d822ac11b6179305c98281419463e6aa808c2a7414a60a030b018227c17de47e13af0825141a8a5be0a3f0c5e54160a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd25251c5a016153a16bd0f5e85f0c3d36099b0ef985fcc2e5616ab057199fe2aff31e190f2059fe6140a5bf8a3fcc3004d3f21e88adfcc5a7414a60ce30bb185d4c3fa658f936fc923e419116df9860087a24edf251f9058f857c43de21e4134fcc770413623c511f23547e6180244790ef882dec3c82083b277cc77047c8d76f98f448594c2bb61fdb0eed820ec3e8e0b6705bd87a5c2fa674f9058f87fb413e23ebd0b8e5d3e63d121ef10f8a82b24185216d4ac7cc5a74151248f9863d879ec3bb60a3b0aed8339c140e577904ee53de63fda77798ada820b2aef30c010ffe8576413b216e90f0c8586477a61e410f2c87dba86f31653066387d9c3d2e16d51a8885c72aaf31d5d13dd8346a8af30a893cbcd11e4191159798bd882ec43ac54979860087a241592080904d887eecfb521e40b73ccb70410a54e798b4e831ec12f61ddb0f1d8339c192e4498b53cc5a742bb6163b0eed878ec162e1ee7224c571e6153a160b32f48782c3d7a2adcb23cc7bc4e2714479860087a243be26938b43cdc4e43c8148798ab985872e0f32b610ba9541e612f663b90f1d827f4192e0852b7dcc7a242ca60a89064485ec413620ac904d4856a42daa171d29dcc32cc2dd963b98b4e831ec12f61ddb0f1d8339c192e09dd05fe8214a8b7315910ffa5e6e6153a1d5b0bad877cc10161e9b0b8d88f8c2f857eb98b5a87d32bd73169d0aed858ec3bb61e3b058b87b9c57ba0852ad5cc2004153a0a530b29875741a360b1b0b8d877cc2fe6080b0585821ac3d361f6b0eb585d6c3f8617c30ba9878cc3b061591052a87f4c3aea0ad10ff285f4c3c421d730f76877d2b6731f173a4c92ce613fa0852b99cc20543af15339860087a24152e1e970acb8776c10761e3b063d87f6c3ef60a8906449a4e63c8209f1389cc26c4159151398478830545e7941398b4487d94510209a304a283054150a0ab10624518e63d12157b19968f382d473159105fa528e615c66b58b91cc7a242bb61fdb0eed820ec18f60b7b0544832243b6209f10564510e6100216890fff82f442fa21fd10418821dc181e160f06878223c3b126ed92e6c85894e7b216a50ebb9ad6415c67ed8b9ecc2a74fdb26b590f5e876f42f861e9b0acd877cc101609ab05c58796ce0320cc50ebb8329412ee5ee9065185e4afdb360191e3482e4addb31f2d0556876b43fee0bf705db82294d6b25ee925ac89f8c17261fc30b2d88944c4315cd9a9ac8b004152e1e970eed820ec18f66759064498364d6b26f59286cdcda4172560d9869285c943aee208104bb5bd6615c60ce30ebb82fc43fed675985db82294d6b25429264c5ad66bfd20a52a5acc338c3ec663e8a9acc2a74d13217c30f4d8566c3be6080b04d585dac2bd61e1b068d8756c3db60b8b0f2d8757487326c9922cc8294c80b21e53392c87fdc9ad20995069287ecc3aee1eed15d65c96618020a9d052983334119a0ab505de87bb42f66089d1be0857143ece0a890ebb820ec184e2d8105e0859d280b30a530ba987a4c194608a305c9825dc17ee0d250fd8875dc4a4620810eb6820ec792163998ef88790287330a9d0529856f4d9321763067185d4c3fa67998a2ccc58342bed79998fff87fdc2fda1ff50b4885e442cee5699041d859ec19120bf10571875daad331e890b2982dec3df60cc70fb387a5c2fa60c950ff68b1842daa2e6b05645b266176e4c99845294aa2e933169d0b7387c5c893309dd0429858f43f256899854e8294c8a321ebd0f59875741a36171b0ef98202c15d61e9b0bad87f0c2ea60883310c857dc17ee160d318cc25b43c6a0c9d05b385d9c3bb617db0f1385c9c6a514519ab0c87f0ca2320a9d1fde9c7a414a55119854e8294c106617830eae8346c3be60a5b0f4955866153a1e9b0ef98346c7f795a198600878d42f621675290cc7a843c8162198529858cc1066158cae0cc5714132a1ec4a60cc20b4191254198ed3990663bb60c7aa20cc5a74e8d22dc1045e8314a90333a110b8e5c066132a52a8a80cc7acc549160198529858949fd25fe9b1f48794ce7d14fe9852997ba44fee08330bc98596c2fe616ab05429e742e7d36ee9054e54fa6e6d21792b1f4d0ba4add143e98551830f2fbd315f30ff9877cc10161e9b134187f0acbd315f30ff9877cc10161e9b0bad9fba2e3d3171b28f4c202c2eb66b28a0f4c77cc48997ee9930e85f0abdd3228935d45bba63aba4b2916338346aadd30a9d052985d4c7fee1df3068d999c43aba17931aa88bb0285d30a9d0ead85d6c3be6080b0f4d8296c2e3636f10fe15e3a61802169d0544831ec14f6167b0eed85f6c107615db0673824ec2c8e0cc70f20827742daa26d10fe05ada6114a0d250ec75cda614b61e5b31b4c77cc10160d1b0ead8566cccd14d6991449d5a62f0617c2aab4c7f14eb521612a2b4c5e64138979698f4485a741a860c1d0ed48ce7c17b23dd6a0b4c2be411f20ca10f285b9a6180215bb0ffd8f1042ce166698be1919a6153a0a53042185e0c2ea62ec10eae549a612b209dcb134c30043fb6167b064482a242de234c0ba34cb7042bb15469860087b042ce2096d0448561a63d120b070b838776c2fb6157b053d8231c159233a3064453ea658820a88bbd4c7a2410521e290544832747422167ab5d4d2ca42f854ba984798978c3f8553a985ec8321c2fce3dd6bed4c5f6c17b55da98eb187e4adb53083b06038b672eb531653064a831cc14e608f9044e8a384190d49a98556829fae3530aad0527546a6155a09deb0d4c2a749d52179305c985a8c4aa14ea9a55482a72ed5308e30ab88564c2c1217050b6256aa6153a60e12554c2bf411fa1d5ca954d6924176d62a98f9682ab4177d7ca9854b87a5c2b2e1ddb041d878ec2d761fdb0fbd8c8cab1531ea30ac95a2a610023d6904848b49c3e62321ca054c5f6c172d7f298f1a825b43ee96f2985b3832729e5317533db085a243d2a0a15048a9b8a2b6530be524105aca610861752a594c2a7414a665290ba98756c2eb61df304058296c2e3623e305c9594a6153a) (ReplayFast.packedGroup 6 0x1fff0b5987c54192a63e90f8f825bc15c61e991fe1562d6ed2a0c0d0afc9d8d4816a60b58b06856fa816b5f353f9ac5834173d5f35a79a9bcd62c1a1ebea79ac2a742ca64b350fb685f4c2d6663e90f4e92552966b0a9d069485c7486f21eed0fe98f63cc32a1e9d31f48d2fc3be6156b0bb59c4d4106e1d75209a5c4d62eea0ab30b9194fa2826b16890afb8312410860b910bfa5d8d62c1a16deab1ac2a7414a60d1b0ead87b6c77121d5ca51ac594c3eda176d0be98325418dd7c358fff87bfc2bfe160f0f2f820fc2bf25bd5052d8796c3be6080b068d8566c3f8617c305418594c3ffe61951b5087f4c7a22096ea3eac328c2d466194adeac5e4c172616a336f25cf561a6a1e40a9eac5a243d121fff0498826c42b620a290ed89f3542bfe17370b0785cbc3cbe1def0fdf85c943d461793052d8596c3cb61df30bf98202c1096172b0b55829ac189215f905b282a14140a0c15052a5f35610020a9d2eaa98d542e4a4b55306a9955413aa0bd504ef87a8ce1ab1793132887632c1ab0a9d052987ffc1846162304a9829fc2f26165b0bf985bac2c361e6d0ac652d5610fe1ea32af085e4ac6ab1fef05f782bbccaa95d55840082a742ad217691d25828bacaab0a0d372a96954a2aa15f924aad10e4dbca50d8a8aac2fe4fcaa16a329f45f9563dde0aa329f45b9561a4a17250fb78b604107632110b0685bbab4ab1689052987e9418ca1f9f047787a8cb4517c558be19cf9453321e9aa62ac30042ca60a89063d829ec2cf61ddb0bed820ec2bb60d3b0f038799c152e0cfb066387d9c2fb216d5064a85de416f217d30fb6950141a5217110f20856d43be215a0aecac7a24185215e5054482f6418f61ddb0f035e6568ff21670accac7ff4765969958b2987d9c3d2e2a110b8e58656bdd26b58a0cac202419117e958600857c42d420cf90b4a5da562ca60c7b0b3d8df043bb6083b0ab982a5c4b7572958f448331c2d8e083b0f1d859ec11ce4fa8a64ac7a24185209291291592561a8608bb06438551c2fce1e510b4a8790c19f160958f4492c54107643790514875b415120a7b04bd85f6c3c760a17064b976a2962b167b0b0b87c5c15127f650fc95f45618920b9106685b4563d124915041d859ec191209a90ad485b545f46171ca48ac7a24198e1f670b6a82ea42e397e15927182e6abc2b1e891288970541076167b313483224135216d5046385b1c2fb61e3b04338239c2dda171cae0ac594c198e1e9713575d0563d127499273c820ec15120a2921bc5a0563d120b170f8b8325c3bb6083b0f1d8576c2af61e670fb3825ec15120c89051496f9688f23a9cb5f2c30042d420808b9f2c5f0c3f662a1d0f4d50f962bb6157b19c982b22dbcb169d0b2987ffc16c615a53cdc99c9411ba0add0ee9832dc13fe5c792fb296014193d5ee58f448322418f61ddb0abd8329c3b4e0ac90b86820742f994ae5860087a243e8e08c706638776c2fb6083b0aed855ec142e167b0f8b82a2419121f932cbc879042de20ac90ad89fd963b621d62afb2c76b4153a0a5327d2999942caa72050f4482a743ffe1ebd0ade8338c2ec617c30ebf87a6c17e21df3064485dac3c360c7b0eed855ec2df61e870fc3820942c0a1ee5056482ca4103a17ed0bd485a443fe966658f4482a74cc8a1ebd0ede8338c2f861d7f0f4d82fc43be60c890425858ac18f6167b0eed820ec2af60cc70b6a87f942e2a0b150564875bc2d921d790ec88a8829f4b0801060085a24153a0a5304aa87554cc8a1ebd0ede8338c2ec617c30ebf85d4c3d36099b0acd82fc43be617f30405832241096162b0665830ac15b61e5b063d829ec3bb617db0aed87a1c3f0e0b870512820942c0a0905067285a0ca14a09950f8987c9418b21e590eb7879043af209410ac087fa43f220ab9100883122a14b0c0125d485e4c18fe17230fd8831143cb20a190f2059c96898a09550eaa96b14e6496b2585449c094191173258f448594cd24a1fad04369e914b00a171f33228338c3cfe0bf10644950642f996925860085a743ffe4625047482ba43e5e2c010b4b960142fb61ecf042387f128c4b5e4528128b004152e1e970acb8776c10761e3b063d87f6c3ef60a890644911e4e04a5824a212cce4c2b620ac8ac12d6014cc8a0ce3058f5c096f58a1e88a812c2a7414a61fff2c0287c7ce40a0c010b4e8294c2ca61fff0b5e8338c2ec6097f0ba982fc43fa60c89063d829ec3bb617db0aed87a1c3f0e0ca70ed38339c152e0b8704128289413ba17d30b02821cc2f9a082d0b86826842cc61fb1178e5eb16c8f22d80ad62c5a742ca61fff0591877fcb00a169f0ed69991419c6177f05f88322470da0824a262c2a742d3a0a530b2987ffcfc8a0b2304e9826dc3bfe1dad390285a243d120a9d0f5e876f42f861e9b0ef98212c2c565805067185a7c2efe0bf10644831ec3bb6157b0fc3820943fca1715058a82b242ede16c90ebc8214418917e45ae22979163b5a1fff33228338c195a097eb322c2a74e40a0a52bd22c2a7414a61fff0fbf822b43cfe1f630671955e42ea55c458f448594c3ffe57850bd687eb4165e1f7f0b8e87d9c1076167b0644960142e3e0bf11040879fc2bde172525ac55e161802169d22c2823a415d273852c0287b3ae70b558505f8824bc96b2172505678b6749b0b33010f728cc72ab0b0c891c36830928b0b0a9d0b4e8294c3ffe5a052c0287c7cd60a0c89063d859ec3cf61ddb041d828ec2bb6157b0fc38339c152e0cc705039c2142d7a1ebd0bb1827742f8617530f4d8266c3be617f30b9585aac140a5778a442c250ccc2170858f4485a743ffe6b592c8285c9415921def0b8a82094144a16d504c2825644c8d6b058f4487ffc3de20bf104bf8338c96b217250ef78820410760b7b066387a5c15925905854e8294c2ca61fff0eae9ad641a3617250ef9877bc3d361ee50be185b543d661f15383c56816153a0a5334029c8163aba0d1b0ef987a6c3f8650190be15b01610760cc70f4b8b9b2a80b16530fa98fa72880b1ef10af89a1e2b00b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d110416549761802169d0b2987ffcdcda1eff0aff85cdc2c1e172f0f2f820fc2bf2756d2db697274f53a659d3ace87d4c2bc608530fc9858f413ba4ae5063e85b542ae6539d0f20877c49831539d85ed830ece47217db051d82e9c2d4e309cbacedcdb4ed3a6e78b2cec3004162e0c970eed878ec2bb6097b102054676180215db06538769c3c82170d0ef887f32ed3b169d05f197c34f83a09dcbd4ec339c2dce1ee70eed820ec3c760c7b05bd858ec8af15c9da3f69cdb43fa6611d0b5e9a274112e0a3b04fe9a4b2d13b1fff2ad685e8c3bde09fd042982d8c2fc61f1f0f1299c74b2da1e7ab38ec32243ce270ad041082834100217593496828ec2e8e0ac70b6a87f942d2a17b92ac69a634101615810f858292c8b1a222106a08c672c23b0c010b4e9b074f83a09dd067382b9c3dce1ddb0bed878ec18f609170b1d832243c8215f1068999532f83b1da3341687e4ad83b0c010b4e82c5c2e2e08972f868776c2fb60a3b273c9a9e419ce0b970513832243c8209dd1de887a843b46510d055951fb61802169d0b2987d4c9dda0b170f8b8225c192e1ddb041d828ec3c7615db06738331c140e097b0f2085b54191216a10f50859cc12e65c0d04ee82ff413b14eedbdb6830042d3a165327b682a24191215b10ed8963b417fa08530629859cc3bc61f3d0b6a9c2b4198e1ea1041d8309c3ce958ed8b4e8594c13ba0ce70eed87d1c182e16d50eb1859cc3f254f6d8b29859ec9cf2083b0b398cc42f6db09e3259c56db63d120a2926fa52db6137a1fb2b9b6c594c2fa65aad0f4b90ab410762d80b6b6dcbd4dcda69ccbab6c26c41512097b0f1d8325cd2d9596d851d9a4b2d2db09b10544831ec3cf61ddb051d8339c140e51f4b736dfeb413620a89063d829ec2cf6097b0eed85f6c10761e3b0f338339c152e0b970fb38325cc8da5bcd04f1941e2c8db169d0b2985f4c3eda706d303682772e0db1da3173082acac0db540505f1941e2ff5b165336169eeb43ea65bcd04f1982542b624df4bdd6d04b4815a165336d68b60417e2083b0ab387d9c3d2e219cb6d6d0ab4b55a1f6d2cd6556b65022169cb2d6c79042e3a28e10aed566b6bd5a1df11070857f4d25a171d051d8759c2c395ead8600879049d5b15db0b1d8776c3c761ffb058b92b32b55b1653320685f4c3b620a973156d9064151142ad8b29856c415120c7b053d8776c2fb61e87054b82e1c3c0a17d30bd187e12e15b0c010f208a6a4101140ad86008594c19120c7b0b3d825ec3bb6083b0f1d8576c194e1da70f3382a5c3ece0c970f2085f4c3eda171d0b0e82f8cf25a1f9305d185c32f25b0be305da87f32d25b0c01061d8281c3c82155904ec504b62d3a09dd27fa8339c15ce16e70f7387db43bb617db041d878ec18f60b6704b382dec2c760a892df283222d85b169d05ae96f349fea1da30fb69a0b4d02a1f92b416d7c345cc20ab3154e8765c172e17970eed85f6c1076157b0f0b829ecd64a408d054456f363d1216530fa99d0542ce60a730b6a8331c2d8e083b0f1d859ec11ce0a89051485c72f39b0c070b739c632d39b1fff0f7f857fc2e6e160f0b978797c107e15f935669db362daa56cd8fa38331c3bb6083b067392632d59b1fe5396652b363dce51f4b966c30043d121fff26fa826c42b620a290ed8877bc8a9a0ce7057385b9c3dce1ddb0bed820ec3c760c7b058b8751c122e0b7b0b1d832243c8244790410857c43e3e1e2505068594cca9a0b630b398344cc81a16950b5e87f4c2f72638cb2a6c200c10a5454d8b2982834c21a1f530fe994a342d7a4c4d3f2650536ab0a1694bf26cb70418020853058b8225c192e1ddb051d878ec2bb617bb0abd8281c12f61e410644857c488f26be504ec5313618021fff05b185f8c17c61f1f0f129be343c8215db05ed8776c2fb60c7b0fdd90652df1b082124c6820ec168e16950bdc98e3419121e7b04bd828ec3c7649f4b1c6c79c414a6518d2ac68202c2b36175b1799556363d961dab22b4516362d121f0b05259f452d31b7e8d052952636180e718d8f8b947d2a31b0a5337468e70cfd1b1ff328f4997a2dd1b08010b448b5f42b0215e9046c8a90c3b960c49040582e444dc5528d8b4e827743b46530d2f868b98415662a9d0ecb82e5c2f2e1ddb0bed820ec2af61e17053d8b604811b0c89223c8344abe1b0c01058b8325c3bb61e3b0aed8785c12f61e410644877c42be20d12a986c30042d3a7499273c9a9e43f26083b064487904112e17970f50828ec77a20ab3051394436147a1e74b086c30042d3a16533206825cc2ce67ff5064497ae43c8216a10f509703413ba0bfd04298225c14760a0704ec5703613fa08530bbe82c5c3bb615e6b206c5a742ca617d327fa82a5c3d2e0b5d0eed820ec182e3062bffac25ecadea1e3b064b53fd6180216530be982a5c2d2e1e970eed85f6c10760c7b048b87f6c5b027499064498e641a254df585449d7d618f61e7b04bd8776c14761e3b0673927d6140e0c9728fac5a745b8244190429827643afa09dca77ac768c17fa0c52ab7ad2bd42ca566f58ef98202c1a361d5b0acd8ce8295eb1673373c5cbd62d3a1fff29ea82a2418f60a7b0b3d879ec3bb617db041d828ec2bb61e87067382a5c2e760cfb0b8382e1c142e0b97066387d9c140e16d50ff2971d41a4a172526ba87c7c3bde5d750b0c8277412b23440aebac33643b8a0b84a6badda541a4a172530ba8594c3eda1d6d0be987c543c0a336d0fb7585d61a52160d2b3a9b954121a0c91262a8dd9aaceb0c010b4e8270461597a7584da87f32b4eb0801054e855a43ad20b6904e7822bc5c963832ae3ac2004153a1fff203a855a43ad20b690bb48555c3f6e09cf0b97822bc3d5e3006a03ac7ffcb16a1eff0aff85cdc2c1e1e5f041f857e4141a1689054e8594c3ffe7c353e5a85f4c3fa661951ec787a74189263e93cda916d615da16bebcdac200418021fff06948d2fc14221df30af985f2c2d7e1f110f2082a0c10421fc313ce8560413360cd10bf485fcc3b220c2b0eec822e2f96b) (ReplayFast.packedGroup 6 0x5be38b0691d8ad7c77295064e85b5416ce1ddb054b9278afbc749e30b6a5778e3b621d6d0544831ec2cf61ddb041d8799c3ece540521bc5278e18021e89347182a24191209b10514876c499c670ad0f5096b8acdc709750b3a878f419695ae38b4e91d8c2c1a3211041d8309c2dce09750b3a878f476594ce38b298b6043e2a083b0be98559c3ece5404b471c31ec2cf676950eed820ec2c1a1e670fb39501486f21d6d23b155d8e17ee0a2d0ffb51d8e117e0a2d065f56d8e3ffe097f051687efc3b620a89063d829ec3bb617db06538269c3e1a16bf22b1c78d411da164cacb1c7ffc3a9a7a9d2c819ab0c3be20bf1385185b543fca5fa30f7f857fc2e6e160f0b978797c107e1f1f06929a88c2d3a1fff04d882a2414f61e7b0bed828ec12760a270afc9468c181a16bf069a87c44514615751af187f02bf4716533cd1826c415120a7b0b3d85f6c10760cfb04d387d9cbb461f6d0eb685f4c2ce64222aed1c30041a52171d0ae085734159a164d21115e68e2ca65ddd3bbe85f4c3eda7efca8d1c7ffc13620a89063d829ec3cf61ddb0bed828ec2a8e0cfb04d382e5c140e0a272a51825bc2d2a16b32651834b4111a5f22a651c206ccdea0c1aaa51c594c192a17d30fff9228cbe461fbea451d340cb70570a3866391774107609b10b3d82a22be4716530fff87f94d446094104d882a2418f60a7b0eed85f6c2a8e0ca70ed387e5c19f6170d2c91825bc192a17d30b5f82bb43e220d28ac91c5a742ca617b9161c85a542d6616730ab987734136a09dd0aee9cda4cd865ab9045182b8c13256a238b29977749bfa17d330819ddf28447230b0b069770c2ca60d430be99ddf43eda09b10544831ec14f6167b0f3d8776c2fb6083b051d87a1c19f61de7050b82e5c3ece0a270f02834a42e3a171116b682734efba15830ab182acabb8716530fa983254bbba09b10544831ec2cf61e7b0eed820ec14761dfb06538769c86f20a071c4e826d43f6a0b5904ec59b0e14a6175313b48f19ab58724390fd75ab0e2ca60c89063d829ec2cf61e7b0eed85f6c10760a3b045d8781c190e1e870aa38329c3b4e1e670f0b833ec134e0b97066387d9c140e0a270b6a87f94bf0676952e219f50c2fa6777d0fb6826c41a520d1132a15f50e2ca61f530ab990de42f9a1d6d0b865950e1802169d0b2985f4ceefa1f6d0ec0826c43ca20d290ae085c4413820bd93e2187f34efba1e750b86827742a9a0a7d0fde8298c19f2160520a65f10e3f6a15d8ae21c30042d3a16530b3985f4c3eda171d0f669a7f413620d290ae0879d4efba2466a021c290cf8aa0a52afc1c7ffc3dfe15ff0b9b8583c2e5e1e5f041f9b60ab7070c010b4e8594c2fa6777d0676834a4dd7a09c11e565b60ece0655832eee9ddf2ab07165304a0826c49306082d0ab982872930708010b4e8294c2ca61fff04da827742bba7f030b59832543e2a157304b787c7c2f9a09f9069285c34111a0d2d040d8286c3be61e0b0af98212c3ab62a3d0aad8560444421753057187a6413260ca3289c5fc0e2ca617d3050e85f342e1a0ced375e59c0e2ca61fff0b3985f4cc20609b13181916d41a51630386008270455a20cd905e28784a9a07169d06769baf42e6a09dd04da953f2b2070a97299c8776c3be25103863d83222c2070c010b4e8350ccffa0c89063d829ec2cf61e7b0eed85f6c10760a3b0aed834ec2a8e0ca70ed38799c134e08a70513879042b6a0a1d05e685c343b620ced375e827741426087d0ebe85a543cea09750ad0831443c6a0d0cb3fec30043be20bf10f208576c17b61ddb0bed87fec3a8e09170b4a918f43c254dfd86008765c172e1ddb0bed8576c14f62040b4fec7db4c9fa7efd0644829ec81524efcbf7ec30043be215cd32d653bf61802169d063d829ec3cf676950eed85f6c1476160d0aed8271c144e1e410ada9df7413ba0cb52a7ec21f43ce964fd8b4e876c415120a7b0f3d85f6c147609a705cb8281cdd7a09dd043e875f413b1777d86008594c3ffe533d0644831ec14f6167b0f3d8776c2fb6083b051d8576c1a7608bb0aa38769c3cce0a97067d82e5c3ece0a070513879042fa61fd3303e9b1f43eda171d0ada87bb4a33a088d0ed8834b41a52081b060d828443be6080b0bb58756ca8f96c7d8fff857fc107e53bcaa3ec294ced2a0c0d241e94ef43aa61eb70f8782fe48b19607d854e8294c3ffe0a030b0187bfced2a0c0d0ada8270ca33a159b04468202c18360d2ca9dec2004153a1fff30de875a416d2176904e785cbc2b6a519d044682fe41a5a5a75040d877cc75fd61bd8fff9daf43cbe7f353b4a5baf677a208630aa65daf63ffe15b528ce820b4111a1db1067687bb41a5a0d29040d8306c3be6080b0ead8566c14a617533d9e87ffc162a70bd04b7827e49e7970bd8b4e9dea4efba090d04ee855443ab215a0a79ec7ffc12de0c430ae182a0cac697b3d8b4a85a74143a77dd231e82772a67b0c010f4485a742ca61df105f887904a67215db05ed85f4c3bb617db063d87fec3b2e1d47054485a541452463d04ee87ff42bb2173d045e82aca8c7b16591a205e8f614a6743d04c98296c3cb61df304058756cd7ba159b0ba9876cc2f85743d85298238cf3721752a21ec2a7414a60c2305118264a907b0801054e8294c2baa1dd50f4f828fc1a7e6b290afa5df762d3a3bd10f3a858f4147a5b28adeec7ff43ce96bdd854e8294c1a361d5b0eae85d4c17065634aeeec5a742ca67d5d0b39827742bba69dca2eec30043e8e244106635a776180216533d6e8322418f6167b0eed820ec2bb61da70663879042daa15733bbc5eb7618021e89054e87ffc3be20bf10f208576ce4721ddb26ae831ec3e8e0b6704e682a242daa15b10514832542e3a096f0f7f857fc2e5e1e5f041f87efc3bde1f1f04fc85c943d460a4305069cda42f8609930f4d82b8c66a17d5d840998574136a4d5d86008594ca33a1ddb063d87d1c191216d50ef8855cca73a1e40b0aec30042ca61db1391c82a243c820c7b0b3d877c4176a1ddb041d8769c198e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165306a1914ac2b5209a90f5498cac9f96171d05b385d9c3bb617db0aed8781c190e17e70b238ce4c17b21f790bf282be412fa1f530f2158cae2d3a165306a185b54bc2a1f470fa98776c3c0e53a8a295c30043d120d430564855ec3af6177b0eed85f6c14761ffb0fa387e9c16ce0cbb0fdd82a1c3a8e09670ff38341c17b2542b0b6a82c54192a080904509fa548c7a1e42aa15c594c2caa713336098b0742e39682b85fc9e2ccbae65c0b0b2a9272c173e08f30f5f9f22a9f974a0b38998ce4c59021fa6a3e5c594c3f6243cb31349e72c10760cb30f2385f9287971e890564855ec3af61ddb0bed8291c16ce096725855e72e3d1215a9240c989a293971e890b7287794b89617b1346595b2c15926269041d9a652ad970c010b4e855ec16f6177b0eed820ec14761fc70f538305c3fb60aa70b73879043e1a1ea13369879d4149a163d04b15a32e18021e890b2987874189a454b0564855ec3af60b7b0fbd8776c2fb6083b0f1d87f1c3fce0917042b87f6c5b0215970f2085f4c3d42724b0f3a875cc48a20912a2a5c30042d3a1ef10b78989a43c82083b0aed82f6c102e0c5719cf8776c2fb61fc7048b9c92c3ae609130abe891443ce9724b8b4e8350c128624510f3e879d2b8970c010f4485a741a86638b389987e9c10ce0c6705338776c2fb6083b051d855ec3c0e1dc7041382eec3e76088705f382b242fb216712a3485bc43b820bc1234558e2e18021e890b4e8350c951615a90b789a6542e3a083b05b385d9c3fb617c706138776c2fb61e410f0385c1c3bce1ec10ee082f042fb2468b8edc8260c16ba0a3d3e1952a2e3d120ac90abd8776c2b767994be45c7a242ca67d0b0564855ec3af60b7b0eed85f6c10760a470fd382d9c12ce4b0b045f91d8ce266171d0b0e85acc3ea617e5104097accc7d225e33ab452c2e2ca61fb10bf287d4c2ada3a9cbe85c7a242b5216f13485989a43f62083b0f2387d9c462617e4b485d382c672609e50aed87f6c3bb6083b0fd39b82ee2666994a705c30049416171d05b387d9c3bb6083b0aed9402a9417165306599c4cc2fca16670f1d8251ab8170c010f449802c2daa1f4706638776c107615db0abd82b242de2500ba77c87902c0171e890ff2826a41592157b0ebd82dec3bb617db041d856ec3f4e0b670ea38259ccbe6171d22f987ec411e675f305b285bbaebe750330b9285bbacbe748790b29517ce2ca616ed0fa985a5441027994b8f9c7a2418f60a7b0b3d879ec3bb617db041d828ec2bb608bb0abd85bec3c0e0c870f4387e1c3b8e0ca70ed38339c2fce1e17054b87e5c1276173b0b8382e1c2c8e09a704338279c142e0cc70fb38281c144e0ac905949d5cc3e1a15f935b985b54112a7d72b5b9c595486e671330b8e9e5a4fae54373bd999f5ce9ae65d7384e7823cc98254d73841b936caeae70c010b4e8594c13e2081d0b8e96ecca966156d124985f4c8c7274731871879042f621735393982774f1d226d10548989cc2c7a15d8b939c9144136a1e74b139c5a7413ba78e9048c87ae43ffa0abcba39c30042d3a17d904a8876049ef215b504488204c18260bcd04ee878143f1a084d0bc6879d4127a0a3d0422876e42fc95bb38b2985c34bdca71330b7682f342daa1f5304da85c543c254db38f86857e4b96649b3044a9e5a42daa69b3b89985c72936778b3375985b542e2a1ebf219997ace1a4a091eb759c2a7414a61655389985c74d32a1eed060e827942c0a2f632cc990ccc2e4a0d250fb7572cef66678b32a5982e7c896554b3af0a855b4da2944b38b2a962caf16708f32d61562ce3d7e4333062a8594cffa668330be9934cc183a08210b7885ea418de169105218eb8af6671653044a9e5a461c616d50b8e832cc9a654333a569875942caa0b9f3299534ce18021e410bd8998caca6708f328999c4ccd32a1fd304f293d4ae26753b90b29544ce180216533fe99a0cc2fa60c1d2e198c38c3c8266338b9a82534a46609630b728761415221fc0a919c5a7416ba163d3e19c5ed43ce95c33a819831bcdba60a430bc887bc475c617a9041082542d06716530f99832cc3c99503386378290c6e5217c2bfe9c30042ca61fb10bd8858143c8216f122e985f943ea61fd306598bd8c2e3a1eed3cb49b74ceba60cbeb6e9c247c102a0c6ebae9c247c18de16e320215174e18020d430ef28ce7c4ff66995060e8594415420ca10626879d42f8a2451048992212cda7169d0b9a831d4166a6ad3b4968277295a71e890b29978542daa6d150fe987f942e2a0ba9124985ccc3c0a0b9f3da991d8c3f0a08f30b44986547b1e7e55062496f542eca2866a7a9d1d8cc32a3a693f2a82a0c4b317b538b4e91d8c11e661950aee827744c823440a1a9c7a24149216c904799d54a9aa71de90ac05d54e3d1216532c09875942caa0c29049487b9417ca16292eca82a2418f60a7b0b3d879ec12f61ddb0bed820ec14761e3b0aed822ec190e1e2706538769c19ce0a97049d85c9c134e0a1704dd8229c3ece0a27064b85f4c2bf20a0d27c999e4c3ffe1e5f3f9a932529f271fff0aff982d499296793854e8294c2ca64693264a8b9ac2e3a160d048687c343dda0a730f399b04ca0f25ac332899304ce326599385018780c4982156eb8c9d1d8ced261ff70b3b825dce6d232dd0b92986a2ed2716ef0b929cda4b7a946938fff87bfc2e6e160f0b97820fc3bde0c010b4e8594c3ffe0b7539b49044c2e4a5bd52c89825bcba261d4d2189834b4111a1ea30b868264c16c616bf31899b04c2c861e7304ee87734126a15b50b7a879042e7a1fc0b189c78342ba14313840d98da418355d138fff87c3412fe0a2d0fdf9944e2c9a1e4d059a8258ab22716891ab08290c189217c30b0a8dca282270c010b4e8350ca0f209e304ee8b98417fa0c530f9e822f42dea1fc10f3a855d43c820d0d055087b42b8270c8b14ce5b04e82d20c00a609c2004153a15690eb482da4115e3832ac09db5b4a4ba59632db19778c3d127be3051482a2418f6167b0eed820ec152e0cc73ef15ef8ed7c6) (ReplayFast.packedGroup 6 0x1dcb0fac82364153220dcba83c2a0c13d22690b283c7f0c2f860a831b505641ee80e0ac8b483d441c18a54907a7038314ae20f1db13a5d5441e2d3a16530af182f8cb7b55e078fed8e9ecf3994e078b4e8594c3f460ba304ee8278c2fa55a078bb89d96ad40f1e9b15305281e2bca16d4b903de96c13b15207865885a12c40f0a590b2c9c96af80f1d8d06848a01c2dd54c078ab882422e80f35bb0b295501e1a0a0c04b203c58ec4eda09dcbc03d53ec112a339eb403c56a42c3948078b108b0e2e00f091106685401e2af60b7b0eed820ecfdf55ffb840085a24153a15d50eea82bdc108617c30f4d877cc1096176b062482fb42be943fba77d82a22fbf72c01054b87a5c2b2e59030eed820ec3c760c7b0fed87dec15124efb3b7d824c499d541fb84cc85602fdf71ffb058b85b9ca3e94efba21287a22edf71e893134876c4159146fb8ef6876442d515afb840082a743ad20b69187354bee10021689048a8e70418915cfb858a85f12d9f71ea304c9533ee2cf60c27225d553ee3d12165305bd87d9c3d2e0ac91d3685c72e1f71e8919d68c844103a1f6d056457dee2bf2169d293d82edc8576697b066a8b00488720a970f4b8265c2bba08a50eed820ec14761ffb0b738277455a216e922e8825dc3bfa525ab4bdd9eec153a44392b3d875741a361df30f4d87f0c2ff225e10b3b559ee114a17f90b3b87e0c2f862dd12d24529ee13ba727b849a855d2a4f70c090bac911ec16e62c010f4b9640c10761ff7306c9e16a88f767bb0479910e42ff21677196e8da842f86159b05cd8202c3c160d0b064587984684167bb8aee828348b324bbaadddc290c2f221d78a5ddd7aecc776083b26dd58eee16f61f670f4b8c844c576089ca6ddc30042d3a1fdb06038309c2dce09dd1451877f412ea1db505be879042f821ed8af5dc30042dc20ce105b082edc3c821fdb041d922ec11e608a51d349b8ec17ed62bbbe5d857da85770c55349d5f2ee3d125c3b0b295b2ee3b6217b13a5dc2b242de21e40b25dc76d43c8144bba89d82a2419121db1308d522ee3d12165305bd87d9c3d2e3211044e855b43ada4c3abb9dd44ecae771e8910e18b50cec760a890644820ec16f61f6719088227414525d3b8ad482b22da770a530f2985a0c4bc615c2b29dc26d42b6a09dd0f9a87902d277261d0ead892a4a551513bbf1d83002c277089d0bb68ccb2fc771d61047087902dc770aa33a1d85e4aec7716e70f8b9e0eacc771e890b298339c2dce1ddb041d82d9c16f61e97190882274b877176d05b6930ee54220ac8ba1dc99445559543b8b41832e2c87709610bb087902f077169d3fed96ce418a609750aba855f43e7a09dcbfedcaf742d395fdb854e82e4c2f260ce3133655f6e2d3a16530bf18778cb7b709dd0ed185f4a97b70801054e823cc11fa0afd35b499d6cc3b615d505ea87e3c13be1ddf05778587c3d461f710b71969ac2b2561db840082a74f1b662db296d85da42d1e1e2f066785b3c3d461f710b718564c54a25c18a96dd236c153962db8aa782fbc2afe089f0f51832c43ee216e30ac98b2b42c1178db854e828bc10fe48db8eae8346c1636089b0ef985fcc3c16158b052d856ac2c164b5ab3add6d6c149e1e2d05df56d6e145a092d0b2752d6e1002168926ad9656c2fa21fd10ebb9c06419894d5b851b878dc19ae0ad722adc7a8cf2b716e30ac95656ec2b60a4f068f82efc3ee2465ab0adc2004acb633d1232d83424587a765b845885602acb73e512c548563a8cb733d104845e96e1802169d04ac87964e4b757f904ee5496e2d3a0a190b0c9ab4af8b71e0b2e2dc582c67a16c5b91608300298b765f30b6a5d16e113e38630abf5916e3ec63368a22dc2ca41591785ba5ac94362b0b708010b449f66c2d021e810fc48243c3e1e08f329cd82834e7360bf939b496e6c8b32549aadcdc7fdcaec64b5905c95ce6e8b32559aa9cdd8364107645991e485f66efa3608f305069c66cc16a559b9e48820ec3fb6167b061382a24c2360c88b8cdd866c17f2629ab0cdc7a242e4a0d250ff782a7c4102083b05bd8331c18ce3c910564858342e2a16d504f29b82ac537443d0f2d8202c2b3617c305219fc6c16dd549b86008f244dbc2083b043d859ec2f8e0c27054483224f0366398bf8dc56fc2c1a3c91138b820ec3fb60bbb043d859ec2f8e0c271f2382a241912781b0ac2859c2fa376feb1e48820ec3fb60bbb043d859ec2b8e17c7061382a241912611b2d0d5446e145a27e2b08dc30043d1217b131348790415921ea10abd859d43bb60c4d37945686e18021e89260d9e06c3c8216710b7882b2440a215851f235306ef036741b860085a743c821ea133715e06e18021d8105e08a28c2cea17b504f882fc488f24b9114915bfae18021e89060685834121a71f3054483224ebd609f10ef882b2416f6083b0fed977ae8ff21e40b6f5c5d4c11c60992baf5da0acfd56626b3875961a4f9d6306738f5527ae87ca1e88b8f5c30043d12165326b5826a42de25e15368a85b5411661f4704638776c2fb615db0b9d876ec3c8254690ee082ee2f9d71e890f7882c5466514ceb840082a7413aa0bd50eef8277c15de1ea305169c352e1d716550b72830043d12436b26b5856a42de2616b0eed8576c2af61e410ee08f91c10760cc7063387d9cdf71436b8f4487bc418b222270564535ae18021e890564855ec3af61ddb0bed856ec3f7616710ec082022c2d71fa705b39a6cafcd70801054e8575417aa1ddf0b0f828b42dc638632d35cbcb419996a6b862f87e7c11e60a2d2d2a589ae180217b127d585bc4f3961e4106268576c17b6163b0eed85f6c3c761ffb0fe382f1c3dce406b8b4e918f413ba17b52dee53eae18021e890564855ec3af60b7b0bbd87dec3bb617db041d828ec3c761ffb0fa382d9c3f760a8704b387f6c5b020d070acb87904d7ca08a120d58a7442da941abae558594afd571e890b29932ac8f9654b30564855ec3af61f7b0eed85f6c3c761f4705b38259c2b2e16d52e55c3254cbe63312a655c7a242d3a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2d25ebd2d6417260a5b0ef990f5e1a361d5b200b5775e18021df1223c879042af60d350f609b21af3af1e8905bd85a1c88f20af91e99823e43d520c5924bc57b5e3d125ad7041d82dec3ece0c9d044e85db4ba755ad7843d85f1c184e44bb063f83004f03608430bc187904c7d21df10516875fac9af60d7055f9e35e18de15a50bfc9235ec8ce5e86b86bc346c3ab64668b06bc7a242ca615a535cb85eb43f5a1e6f058e85fe4c2ad47578f519ad5cb6af562730535ad5e14a617c30fe185a0c15067a3d3a1e82ecc75126cfaa6abc7c94c3cd7557841d9395aaaaf160d20ab5955e2d120ad1101082644189248e71fe093aa458716157bce387d9a82af78a7272b820ecdcaf0c272df35395e3d2e4796bb2bc30042d3a1fc705138589c3bb60a3b0f1d8576c19ce1e7b0b0387904191216a12cca82762e8af64070f205515e8b4e78a7160082a5c3d2e1ddb041d87f1c2dce6426b02bdd45c3b425f1725cb57e5e2cea1fc706138776c10760a9723cbcb004a78d7b978abd9a19c16f56b97bc5390c5a972f08f32ecb5ce5e161646a7106858e5e149671171ab05f65e134209d8aecbdda5c3dfa4ea9068d82c6c2e361df30bf98202c16161f6b0eb5875d4c32f0801396385e443c425216b74bc7a24d52e1652bb4bccb74594220d1328387a6c3be67896b54bc5eb43f5a0b2f067f85bfc157e171d0b069b25e16ce1f670eed820ec2bb60ce7268b5e25e1002156b0bb5875d4fe2e1e110ac087884e58d7f178bc883342be2f0c03055b82c3c155e0b5f0f1f823fc17fe154f0f5f859a42c1a78a70ad290c5ec8ce53c7331d820ec9a2f0c2736135d45ea22e08f31fae9145e3d360b9b0ef98782c19166d66b88bc90c49d51511798218a5749d5220d0bf0bd005c3f855e178b448d58465ba0cd10488831242c2a5bbb0b15878ac3be617f335035485e902e1e1106685085e18021e410aed82f6c3fb61ddb0bed820ec3f8e0bc7283385ed412e948178400856044f7a1e60b00bc79ecec4d401785299a79c54915fe7852982c2c83d2279cbbf3c5e4457d20ad10eba9931c16155be78b739b09ad7cf0c010f448310414820c31051882d242e1e0a8f0efb85edc2c1a0ba510e187c22f3cf0803053a5679e2c720bc2b4f3c2a742f861fc305c18d772c3cf4ae7374385b4415a256e712ee9d41ce90d56e78b8d8226c10161e0b05258582c89cd4ae7930e8756c2eb608db0ef98202c3c160b0b0ff98592ca9cf16d105689139e10021689048887844518548e7840085a242e36089b04058782c1496160b06248ff042b01576785298346c2e3642a70f8d56d9e1a36171b044d877cc10161e0b0ac58292c2c167746b6b3c5b4415a209110f088b30acacf44a722d35159e3ffe766704b48573c2e5e0caf04d7820bc2d1e160d0ed685b842b4a5c66bb33db19c9d5266678fff87f3c2b3e083f0b1f82cfc2dbe1f8f0ad2858342dc25c67b2339169ad8cf1fff2754820fca8cf1dad0fc75919e19aa2c01054b87a5cd0cf1ddb041d87f1c838d50678f4482dec3ece613b064e57e9e8b4e16deb7d3c309cec754fa784b6878d4193a157511f687d9af74f0801052985d4c3ab61df3058596a9c2da20ad10ac0834e43c721e9112895569e3fda081d2c835169e2c1a663b29e39e29c10760c2732135469e2bb61fdb0b1d9a9e43bb6083b0f1d82c5c3d2e1ee7348351a9e3be60d1b275456a9e16163020b553c25b43c6a0a4cb953c594c2de60cf30be950a9e3be6080b050582aac10d60a4b0bad832ac9e5144a7a0139e29e3fb62b99041d82dec3d2e7cbb19085829e14a61e9b0acd877cc10161d5b0f2d9b7aaae4f168905299db1cf24e5ffb042185f0c3d361d9b05cd877cc14161e0b0bb5859ac191615f50b6885ecc7af979278b448294c2ea61d5b046d877cc3c160b0b0b25880f42da16e278f1a8b28cc631762784d290feaac4f1e9b04cd8566c3b361df30bf98202c1416084b0b558796c2cd6413904c95b09e2d3a40272cca9909aa84f7ec70b6d5909e1802169d0aba825d4126a0d353813d92ec13b9502784ef87dc4fcd54027b76383002ff8f084b1ec7877cc7fed4fc7a89d858343fb6083b29e351f1e2dbe0c010b0694f1c10761fdb376354f1e16f61f670f4b9721c64215dc7b96385e446b8e176abae3c594c3ece1e9719895171e5f0279c7841d9671e184e41c6b4e3d90ec180149c793f187f0ae38f0a53052a882947aa141c7adc38f91afd8f080b0f7557b1e10160beab763c2d8419c21e40bb63c2e4415a2369d242351b1ee80e3c90bd63c776c1076157b0b3d9031ae58f1791052182fd2c58f0801054e855a482415cc784849706464a2158aba63cc1243d3554c79d8e8b002c98f1df30ab55131e180262070b4e5631e10fa1fc4b463c29643c8148c786a187de415f216590f215031e2d5a4186bfa3c7a242ca616650f3285b52ee8f090939a383422ce8f0c010f448322415126fb9388352d1e18b25cfab9a3c20042d120b310f988ce22fa8f5e0727569401ce48d4d478f4482dec120e168706638319c2ace1f67040b9391cfc8e0ac9044a9e5a2fc8f1e8905248579498b54e478b299e01c2e3a1f53064a9281c2dd95a47840085a242ee22f08b923d5b3410760c670fb3830043d123a7b342390d4c19126fb93a5d5111e3b420ad0bc23da63419067de8b423c2eb4ebe94847852985dac3ab6175305f68210c2fe95f87840085a2419020a8104f085784109215f92ac356e1e2d3a4dbb0ffe832f42ae95387a3ea94fa2c70f0b0b0645877cc3c160d1b0ead82e6cccd15587866882c2c19161df30f058346c3ab60b9b130e999a2c30f5e870f2b5061eedf60a88bf43c2e94ae755e87a1a99616add0f0b0b0f858322c3be6080b0f058346c3b960b9b1fa152a1e18021e973e54820ec2ec2096119545721ef976089cb643c776c164e0cf4ba43c2a743aba6b070fe185f0c2d061689054e8294c3aba0b8304de87d642b961dcb0ef98202c3ab60a6b0ba987e9410ca0a54b583c20043d36159b0ef98202c2be6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164d15548c842f83f0a9d0bc982a8c11461d5d2594899a2c83f38ad068d5107e119e781f847988cb2b03f0801065c833043e71701f840085a242b861e9b0acd877cc101615f3042582e2c1a120909045896fbe2e623388b5f7d691c12114bef85299bbbcb6ce179330708328c2ea666290bad8236c3be6080b0f058562c3fe6164b3ba3527be153a1e5d04ae87adc3e1e443d05a79bbbe14b6155b0ef98782c2be61f8b34545ebbea80e16c4ad77c585450cd6aef8b448294c16ca2867060a828541892175305368d07299df09a52f438b004152e15970eed878ec18f61f7b3b135c3be14a61d5b1ea8958d281df0bb10ad8927ac3bb61ec70fe39d06aaedf1fff2fc392dbce55e0a2d2df1825fa96df1fff31b796bdc12fd636fb6b79cabc2dc25b5aaeb7c5b8412ad6d6faab7995bcb5ee080eaab7d6bdc126d656fb4b78d18ce69e5b9b302b5a5bee2de5af705ef5c5bec2de5af70497585bed4de6e6f051685fe42cdd6e6fbf278296c3cb61df304058346c3ab6159b3f0b5a9becf5e0ad50baa859a4ceb67e4f3fe38556c3c161f8b29549debc90de083b37d785dfcc49e174ea437c7a242ca60b7b0fb3890842f5a1fad068e5bebe9c9e1d4f2ce35debe14be624f0bc759ebef75e5af7052f5eebed75e5af70bbf5aebebd5e5daf0607879fc145a7fc731279403abb5f49af2cc7857dc8b5e092d20c796d6a8b5f7fc7065f9893ce31e0c4ea4d7c343c3afe0a2d3fe39893cd7ee1d4eaf57ddabcad5e5af70ebf5dabee9ee1e7eab57cbe0410760c2729578b004e65e5af7065f5cabee6d27e4ea957d2a1ce9ee166ea157d640cc15e1df104f88790446160ac90abd875ec3bb617db063d87eec178e781b0544582be2ca60c8919d6831ec2cf61fed0eed820ec2fa6157b387d5ecbe1802169d0aba994ec12e9732fb19787ddccc5d632fb897974bc2f4a662eae97d34bcda5f60573e87534becc5e08050f448594c2cca1e650bc785694562241c6b897dba5ccc5e17a52f179853c10bd5e2f84b68327416ce1ddb06739b89acc5f15f92a178235419aa0b550bfc9ba5cd72e1d6f065b8343c195e1d5f0b1f85ffca39d542f8b4e8594cd71e0b030f81832dc1a1e0caf0eaf858fc2ffe5dcf0b1295f3c2cd208a50ea755f3e114a172506928753c2fde0c9f1040820ec2d0e60570eb79f73e162a3f62aee7d7b3c11aa0cd505aa85fe4dd2e6b970eb7832dc1a1e0caf0b1f9473e66c220d118219fb3e67a26056af67c5a742ca66b8f06018340c160617030f818774c196e0d0f0657858fcf19e166912108753c2af61ddb05939fca418fe08f330a75e33e11e6474f0ea782d44c0ae1d6f39479fa3a819f0c010fed8301c184e09d904ba855d4134273d4a3a7d4d3cf69f336110688d58467a26556b9a7c24b4fc9d534fa6a7875bac69f089d064e85db415920895391b5353e16a2614f063f878d412da1f750b9385f6c2ece704f04aa83272c29f092d27279f93e2f2608a30551986529c9f0a5b0f2d9e13c3be6080b045885cc42be61f0b16618cf4415a1624fa5ac82e4c14b6155b3c27877cc3c1615f30fc59691c8cb5784f852d8f5a4d09f1df30af98cf42e09f1e890f1a825b43eea0b270b938776c2fb608bb064385d9c15f20b1d0ed49b04ad71f1e890b299963c2f5a1fad26c79ba5c163a1f5530ab5363e15aa175530ab83472cb1f598f0baa9ee5c4841598fabfb85a72d31f16690ad283222e31f0abf0edf826fcf1ad418f8ad29235afd1f169d0b299835c2ff215a5068182c0c2e061f030ee983224790266b6b947c5a742ca660d70bfc8569416061f030ee99023c2bb60bdb0eed85f6c16ce0cbb054391edc12aa6eb6b047c75bcc1ad408f8b4e8594cc1ae0d03058185c0c3e0666b6b387c2f3c165e16af0ed7830bc3d1e08cf272b856942ff26da8be87c5a74a01e175f056f85e7c2f1e17af0ad285fe4c81e0c8905449183c2bb6163b0eed878ec3ff61fc70f73918f413ba1ffd393d5183ea41e0a5f3a7b8217c2f6276572d0c5483e18026c5b05f8877c410be0a1f0f2082ec48eae0ceeb207c31ec3cf61ddb051d8576c19ce0a2736135403effee16ff35db8793affef169d35fb8753c2e9e0c4f2bfbd395ca8ae083b0efe87ff449596bf7860085a742ca66bb70f118248c1a460b230f69876fc2ede15a5373b9abdc19120c7b053d8776c2fb61da704d39aa9c2cfe5af70bbf87f342f9a15b5040e879041a6a5d76ad7bc28b4f0b56af7bfbb85dfcb9ee0a7b0bed8269cd54e4cf6ae7bc2a24a1ee4cf78b3f9d3dea2360a2d25eb87f0a89ef1e890ebd85c9c1592176d041482bd2a1ef5a193553903de61c20826bfbbc300417e21df104f885a7c3c820d352ebb82a24d8b6717705d8859fc1106081f0fe187a8cb6ad5d778f44831ec14f61ddb0bed855ec3c4e1727056485db43e223150b8bbc2a24ae6e44790bbd828ec1a4e0b74b73bc7a242bb60bdb0fed8776c2fb6083b063d82c9c3d4e0b67042382dec124e0c89054491edc12aa6aa70b3f8885c2d3e77b704f882b2416ea176d0ad8820a4103e0af50f518220cb6ae1fc2bbdbc5dfc145a67b7b9b48e18a8f6f1e89044e856a45e456bb78b4e8594cc9ae0d03058185c0c3e061dd304df875bc2b4a17f9335b8576c17b61ddb0bed831ec19760a8706449badc12aa089517915bade3d120af91e9987aa43ca166b7a29b82e6c3c160c8b239b82554c96e0c89054495cdcf3ae1d7f041d9446c184e5a19063f592de18020c7b053d8776c2fb60c870b9382be411f216910650833443c820a11069a833d2ae6f0c892eeb82a228e6f5d37041d859ec184e44bb064482a2418fe5dd7288d875faba6f1f672833832743afe096d288d831fa8a6f1e890be187f0c806e0c7b053d859ec3bb617db041d855ec190e1e870b9387d9ca46e0c9d044e85db415920ba9391bc76a415f152378600825543aaa0af9047c8328418b21e410f028327c1a6a1f75067a825b45ada0c7f0bf787a8cd6ad4037864482a24bdae09553ceb820ec184e5a19063f9775c3afe) (ReplayFast.packedGroup 6 0xb6eedc0e2e043b26eb81852d8796c3be658bec5c0c30348dfe15bed9c0c2a7414a6d6810b12bd60418461d530f8782d3c3d4a1fef047985e4c93de684f052d7d60617f20a0d72c0756063b9e6c2705cf79606153a0a5344c08280c2c06090f0aa78770d79021e9b1824bb4031303a1810bbb82e3da303f60104359a13d4201a181f740b7a0411e61ea529c38563bbd0394816a8067a062c1a598ef740c20042d120bd10be882edc85769800eb40c20042d12e6010606b92043b42928105e887f4410621f89043b85bdc121e1f0f5940c580416025f7ac940ef204fe6afc80d140c2ebc6f3a17910abc7f206c16af480de40c2a7414a60a030b018553c17f2499f19e87d20617f294814580752062e821738ca40fcc0467a1e4818afcb7c03490308010b44a82041a12090905b8855c42b020d3106248212c3be60a5b05c985e4c15c64870d040c7e2c3c16155b05c997dfc2f25df01a2ccabc04c16a9700d780c2a7414a60a030b0182d4c8a2e1dc2cb80f2c0418aa7f353bcfbec030e03160d06177ec068a2e17c30fe18210c2d067ba6d580d537cbd71cb01ee80a2c062c1a0c4ef980c57cc3fe6160b32f4877cc10161e0b0f4d85d6c11364668ee80c5834173ed500f680c566c1736080b0f0582e2c1916ce00ea80c5a24917e1df304258756c4c3ae90105cd8a4e43c165c12f480dc35c2f85a9018b448566c5272080b062482e2c980d910186738281c82bda1018435829ac2cd61df304058282c2be60b8b0445b38061212ac0106847d8062d120a5304328cf0b2c031ddb0f5379806fa7eb4010b448294c3f4a08650bbb82e3c17f208f304528295410d60a6b0b35877cc10160a0b0af982e2c111633d1232d83424141aac01840085b4415a208c113ba6d00610021689540082f442fa2090f0f8782edc85760bf94c00c2294f37e1608d400d3ffc114a56fec400f4005e003083b0fed97bfba0030cc70fb38c844113ac0018f448594c8d8e3c910ab98f36a9fff0a9d05299d7fc18460a2305a782fe487fe33d10af9877cc14b61d92a1ffc2834917e1df30ec9962fc3cb575ffbb7f878fc2a9e0bf9377f9237c11e6232d245d855bc107617f9326f97bfe804e59c6b77fc7684b31e1ebebb7fd6bfcadff084f337fc313c8dff663b366f9959ab5ff7f7f05fc8cf442be61ff30b05877cc10161e0b0f4d85d6c1136261d05069f85a89ff0c010fed8301c184e16e72dc387904d9be649f0f6c5fdfe2bf26f7eafbfc2b8cfe116f7fb3bf919fa9eff16890624828347f81677f840085a2411e6232d3cdf8342412120ac10460834c48b7e1df3042585f2c1a360c490eec85ca43ea2170b0f858322c2fe6080b0f05830ac3f361e5b05cd85e4c17267d9139448e2a28cff6a7f047991cfcf0fd6a7f84008346c2e36089b320f877cc10161e0b05858562c1496160b04849c1fc2b01787f840092e7c2b0279bf203f5c1fe2d1209713a5f8312280ff0d090484825c416e24bef3f5f9aefc3be60b0b05459d2fc3d616bbf8b448294c109617ab062482724e97e1f0b04458202c14161e5b0b358ea1a8b7f0a0d245f5e6fe2b161f8b2a14877cc3c16155b0bc9920a4cce17ebf854e95afc3f1654290f059da7aad7f1689054e834241212173104b88312410961df3052d8e3a417261d5d0f5e8d1c2997f1de90f425d2fe100216890f64834c44eea1f50ac5fc202c3e166d66a45fc20042d120b0b0ac585b4415a20d09048487b24118209210b94891828e7f0a0d0bc88834415a16b3f860085a742faa1fd50b3a58cfe2ff2086ea19fc5fe418dd7d3f860085a743ed208e9067482ba410ee1dcf0557856bc2f021f5d0f4782fe498be7a3f2b1f938fc2ff2441ea71fc23ccec7f4b9f19e8558fe5b3a0c073aab830baf47f1da12cef9107c11e64bef0bfc82b3ca7be165504f287b947922083b06038311c2f4e0d17056c821d4807e092f1ae1955a43d9d403f8f448594c73da0ac9040e8227416ce1ddb064382a5c3ef217d30f549d6a4105953dfbaef8761c6fca1ddb044a82c54192a6494baefc5e14423a172304989e13c2f2559df84019c77c75060ad8b8efc5fe4119e61df85068834460857edf85069cda2bdbf0aa50ec75bb7e2aea0975236f85f04197a7026a36fc300495be16d904d08790295bf169d366f855d412ea16d90f9a9737e16fa09dcb66fd66542d394cdf8ff988b84dcbd54df85f19469ac9bf1fdb041d91b1c79220c9515ed5237e153a0a5305018580c16a6087f0aa7823cce03d4f5fa45d820ec3fb64cfab3afc2434100a0ae122e356d7e2bb61fdb0b1d8776c10761e3b058b87a5c3dce2dc1062995f6c10a5555f8f9c9607c3fd1455fa5948d1c2f2bf0c010b4e8586414327456b8afc7f6ca2bf0c070b739057e13b244c70aec5797e162a3c1cb72fd917c14a54e5f8b4e8576c17b6163b0eed85f6c3c761ffb0ec38211c3dce6c5f04ee82564b18e09d8b62fd817c2d394c5f845287a3ae8bf0c0104508c142c8bf15f30b05877cc3c160a5b044d85e4cb5522d28b02fc58647a4e15d8bfcfc300419126b2527cfc5a8416b1779fb4c685a0cfbd1679f852985e4c17265fdb04519916a973f439f054e8582c64923adca1cfc2a742be6160b0ef98782c3d360a5b044d82e4c2f267d910eee8ec22933f74c70ee15c67e16ce21a90bb35867e2f7e0b2d0f3f5fa7e3be617f30ae585b2cad3d769f8aad8d742ad3f08590fac59a7e18b26c9ea34fc5a243d1216550b8a82b242d92176d0624834a43ae209310b045b27e162a1fc4a64fc9a7416f5749f84018769410a5649f84d0825d2893f232d0f3b5e27effb66426ac4fd987cfe51689f8ed29db32913f096d064e82d9c3ece1ddb041d8576c19ce0c2734e39b89aae3f6d1f0aed87f6c2c761ddb041d878ec3f8e0b27049387b9c59460b753f945b47e18020d430f208f45c18a216bb04dd8776c10760c870bf38309c15f228a30f215f87e18021e890618878c4151e4a1f0bfb5987e2e4e461f9bd083272f43f08b11eb49907cf83d4a1f84b682ab43c6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0589823cc9d520afd068d85c6c3be6080b0585820ac10d61e9b052585d6dbdc2096f7ef0ed784444216150ec88295419a20ce5059c89da41785b5e185298244411ca0cd1052a87ee43c2a543b0ba96e78614a60b65052a87854102a17532e1485a0c194632c90542647863ffe15d95e909496c3e3e1def040a9ed83bdc317b90bfca5b8415120c7b0f3d8776c147615db488065b8612628ae0f370dea75d5c21ffb05038776c147615db0f3d9e5e3d5c3169d231e958a42bb18ae18fecab18414a61fff71b087df49d520afd068d85c6c3e36089b0ef98202c14161e0b05858232c10560aab043587f2c2eb60cab0b0587764e2be083b05bd8241c2d0e0bd955b0829555ec21def7fb082444444252fb060a88f23fec30801066885b442e720c2126a96bd863d120a530fff824142b62555f056485a0c165217531110bed86142a09110f8f833442d225e5ed5b0c7a243ffe0b650472877bc444215b1222d78d8618021e890fffb098532c20a5505b2823943bde22210fd8856c417620b290fdf82b256542157b05bd8776c10760c7b0fed8810332c30c010f4485a743ffebea10eed831ec3ff61fc70644918f534c26cdf04ee8576413b2415f065e831642d420bdb0fed87c7c2fb6083b060a82f1c16f622210b6482b2413e2406acd30c30043ffe1ee73d4e878ed6542163b0fdf85ec43b6291a10f207098610d6166b0ef98282c1a361d5b0ecd9f85b58c3084b05258592c3be6080b0f0587a6c2e3608db27549f85b08c316b1265f7e1861802169d0ec0877043db21d7d05ac721861802157504ba82f04a431d06186008589cecae1e3b0ee08581c2bb1ffa185c8aae837f43264127cf77e863ffe15ff19b0825bb5f430a9d05298780c3ae9f7a18b4e8594c1a06170305e99fca4164e7ac70f937ee86d00e0c88ddd0c5834413a0a74cdd0c2b44adce16d0d5d0c564491cdcba18b4e8594c3c460d23355385835db41e3a18b4e8594c1a0617030b069627b7b4308b70f5b97e1b3b43ada106007b6868c3e09a6d6d0c55d42f8215d8c6d0c56d42c39f5a18b4e8576c2c765eb90eed878ec3f8e1ee73fed855d412ea09350abe8277353430c7b0f3da26863bb60a3b06738289cf13d91a18f44829642de209d905649327cd9bdbea1860087a243ffe15db0abd8339cd9be415f0503828ec3cf60c890544911e56542faa1b65d87efb754315a504a776a862ff21e6ecd50c7ffc2ff2096ed550c76b4e351caa18fff87efc2e5a097ed950c2234aeddd2a1854e8294c15961d5b0f6d908a42ea61f990ede92db3394332dd32837b286113a0b6d117673286162615f9759082835fe41d4a18f44ba28410760b7b0fb387a5c580248bb044e9569cceb5e8a1860085a743fb60c270b739b37cf65e09750aba99d6c166a173538137fc873e42ef213317856fb3e43662f05cf7bc86cc5e1ebf0afbb1c852e425ecf20c78313b2e43638779808cf45ee81c72185aa9ae5c2ff20c6f7d209fb3ca22deb218606858352242832105cf87afc2bee15bf0bfcb3d052902c620c190c56fdfa431ebf74906f486e40e15d8ee90c301c2dce3e47366f9c81b9a431e8905bd8331c3ece1e970b6a8b9ac3aca0ac9052a82ca4103a0d150b599d71bd24315f705cfb3d05e60233d1062785695328191218faa8335458020a970f4b8776c10761ffb0fed85b9d54420b9f4310857dd9e82f301366f8cf4482bec621b02b831bb0c43443d0f2d9b37c1016415f6fc07a887c7820a88d510c2a7414a609031f5687a6cd9be1df320af827642c56156f0b8c85e455281dc21860090abc3d11ec218506bae0358430a0d79808e70c9aadf4218fed9531d0481d421ca6082dcc3eaa0cd51600827cc152e16970f4b8565c3bb617db041d878ec18f61ffb0fe382fec3fb616e70fbd828359f81ffc18b709317b7f83980105db77f0610027a1f0ac09a9fcfd7dcfc1854e8294d47820c2305118754c3e1e15af0b9f87a4c14b61df30af982fe5d7021da119e882d3cd9be0a8920af82765c78326413fcf68f061002168962e082f442fa21fd1041887e2410ee16f704878580416025f7b05fca600474f60bb6e2e0c2a7414a6eec105018580c155e1e3f04e187a6c2b361df30405857cc3cb60bf96f608553ca276590335929d16bbd8308a519e8bb403dd8315f96d608773c133e96c105c782295a30196c19d3d82a24b20676272063bd90412626a6aed60ecb059e819ac1845292e7c917eed010ef990f5c3f85b2c18ed0b330529022d9d7e608313d0583160d36137f306b2066b2520c785834123e67b7065f733061802169d0bea87f55a98380c10f6f6530616a2b3810604a1104141ab0c17fa0821dc3b9e0bf964606a306db52d000e460e1c04c0aef0c18b7099c3b61830c010b4e85f543faaa0c18f6f85b850183160d2fcb7fd07a2826f350afcb2505aa827f3567a0f8d051e8363877ba0c2004153a0ad10ac882e4491ceb3410ef987a6c2f8646690bc18236c3aba1e0b3c238592d6a81b3418400857cc1096b540f1a0c20043ee6261d34c68756c11b61df30f0582c2c2c960ad10ac882e456a834f7f0ac0755063b427f350ad2b65042c1a8541b02b90cfbf283162174a083343b2830b132f4366506fa8e5e86f4a0c3504902da9418521825e3928316e10b4487e242b4aa240e8a0c2fe42dc215a54120b99042eee155f05cf9395c10760c277b20823ccfd0e632efb20c34942e4a0c1f1040823bbcc83c641331787afb8c83a24169206190611ca3f22fd20c57cc3fe6160b3ef4877cc10161e0b0f4d85d6c11364016e920ddced24836b97302b9c63b44830801562085a2304831e890aed8bc8c57321ddb0ad49440b58830bd10fe8820c56501f44184d293d7c151240ef06447910615ca38d0d220c24543bda16a8c220c2a7414a60c2305118754c3e1e15af0b9f82fe5df021625062a828358082eb810f49701063b420b132f43b9e043d25df818acd8bf0416ddef81edc0876842b4a8b81058997a1c11e61d9373c0c796c1016159b0be185fe41486) (ReplayFast.packedGroup 6 0x2c0165d882415f0e2afb163d887fa411962d0706657e1c62ca616b30fb185f4c172609e5052d8796c2daa1df3040587f94162a162b0ead87c2c50ce1faf12caa82442ea23e00d7d8c2834bfce17c30fe1878e419a21691063ca9f443f5dc7b1d9d8828342f861fc30ec18944c67767dcf0fd772ec615de0cb126757cec6a04e161ed9d8c294c3ca61f6305c98296c3be615eb187385d343bda2446ced8c2005a84279bf25cfa36c68cb60aad0f968cf45bf820bbf52d8c5dc4cefe1580c2d8c2004153a1fff04c0825a42ad21d6905b485da42aae1fb70be7834bc2e5e0caf05ce821755562168f0452904843eaa2c010f4b8265c10760a3b0fed85b9c4ecea6b1a013b1645ba423e47366f82ab43e5a525b30ed6aac618121dad7e58858942e4a0ccf0b70ad2c499de09550579af2c3f96315a518036f2c62ca615db0fed8776c10761f470f4b8b0046ee5b4b18b70ba2c3a9630a0d288b652c6cf3e0a5b0ef98756c3db6b8b0fc58c239450cdb8b185298290cda7690b0f458c76b4bd0da8b18fbe876b52e6188b185298290c178616834858c5d4c3ec61e157a08702c63bb208016528b7644172a17250f0895b9caabe1581056882d0c3c426a38cb98c5b8576620c0d7d98a1cc68b4e15befd98d7e9d8661bb318600b4005e842083b0b3d85fec180e16e738af9a63c151209d95e90afe838663b93105fcb94c49d520d1b0ef98242c1616b5316a989169c173db531db1882003aa6345a70afbb1883ca630a5305a9822dc121e60570ab76e4c62f72c9d122d387afc10024ea9068d82c6c2e36089b0ef985fcc10161e0b048582c2c10561f6b052587f2c3ad6160b05fcb98c56c630a0106808798477c1e63185fc82e7c3bb215f70ebaab14374630c010f4482ec42b6235c8d518c8d441615ca31ffd082b431463b2317918c28357b41b231fe1885f5c3dee1f8f0b3485b84d72e16defe18f60c43b1e09570bdbb10c410761fdb060385b9c804e6cdf3233af48411aa66fee218c2dec3d2e2421160099bfbb06316690b70bbf442b6e0c8f0ff7b5085e8426b97323393d7de8820a7f0f3d828b414760b7f0513b7083dfa30c010f44bcf443fc208110aeb85b5d4fa2e7d1e6e88235b4fa317f9062c9797c190e0a870eed85f6c3ff60ae7366f8276317a3526904ec7cf4618021e8946e8830c414621631047b82ddc15120c7b0eed87e1c968e1e7766e8c2834c0ad8dd1dae89ae5c173db5d18506a4903aba315f31b1382fcbcba323ed5b68697461002465b2d0383423f3a3e9d1054499d1dcdc24d46f4e8c31edd2a21e7ae4e8c79a4cebd89d18fb88f28be3a3080355809009ba3a31fdb6e90647461a363627058d687462be6160b0ef98782c14b6089b2fed67b463d1216532437b5b45a0018ed18bd7879bd6da3486f272b75b462f5a0c9ccb68c5834137de6d18b2987b4c13a6f7514968a2b4467a2160b7d208782c11364ea8c568d445c2ede17f94668876fb25a31d950fca831544c3a38030bad8236c10161e0b0ff98592c67a254e6c668e6344185a08a55c6893aa41a36089b0ef98782cb8b648bedc68d2e7c67a29ac0cc68e5c843efa08a527548346c113640cf0ef98782c10760b0b0b058249c3e4e33d10b68922fc1422092d0b3f878d452a1f7518b06876fb6ea30c090afc82c4c11e60b510506876fc2c1a60570bb785d653aa20d250b9285a7c103e669f104087e1c108e083b0eed85f6c16f60c7b05ed9d89b3aa3c15128077b54618020c7b0f3d8776c147615db05038289c13b29da13463715461802169d0bea87f543fbe093f6a607a5463bb60a3b06738281dd5c1f1518aed858ec3bb61e3b0ffd87b9dd5c1c151a754ab1841a360b1b0b8d8226c3be617f304058782c1616082b043587dac3f961d6b0bad8582c3bb2afa165287694611ae176f3047831bb54a3463d253d72946100216890529b7644adce09110f0882b44189215810f1082fd43bea084305548bef358a31e890b4e8594db0a20b030f81826fc2c1a40cf041d82dec2d0e1f6731a7761463d12165367c88334c3b7e160d2067820ec16f609070b4387d9c102e0bd9064e822742eda0ac9044a876a4918dcf91840085a243d12715f041d82aec16f609070b4387d9c3d2e0bd96ec895b9c12221e110568831242b020b290f1082b2417ea1df50ec187bb4d8264a350b8e776461002458d066885b4411ca0c216a409205b6b234ea9068d85c6cc72e739748c871646c8ce8800c2c8c33542ff29991388b8292b3323be910eb798cfc11ae1e6f0bb7876b48b4e0c6ec8c8c77cc1016086b0bada9a4541220a54df48f9a443ab60b5b0fad877cc2fe60a0b058587dac16d6e091182179a47d922a6918b448294c3d2a16150f0a831242ea609110b41b8a4419a21fb9053c832e4791a0bc2f148c5c2c191617f30f05830ac1736543b043c82f0bd92316890529aa24416160c8b1c01877cc3c160ce50472858ac1736175306248310c3b2259e70abc6a2466086a091052a821ac3be6156b0bb5b82475f426196d048c5a2414a60ce5047285d4c18920c430ec88334414720b39389488da41785d7118fff827fc3bfe1f37061f87dfde0220c2d275485c6c1016175b130ea2c463ffe93110bfcad04412dd93118fffad04412de715f041d82dec120e1687540887ffc9d520d1b058d85c6c135a0cad0ef985fcc10161fbf04bf82c2c10d61e9b052d82d2c3f5609db052585d6dbc2209d90aec918f418b20a593caf87c7c8ab61deeef08c294c140e0a3b0f3d87f6417b2ba11052ab704556c20ce50b8485d4c3ce20b9152206e84614a61fff0ff2b88442ea6c2110b418305417861f1f0ec18fd8bc4231fff7db094beb84230a530f298228cf2b60d14ee08c294c44420ae50ba987d8c1086f41184f687ecb68236c67057e98e5ce72e0d1b0b8d877cc1016082b043587a6c2eb6fde0d408c7a243f520c6905647c0463d121fff43f0823543f520c690564855ec16f6177b0eed820ec14761ffb0fed85b9ce2be08f32754825bc1a361df30435a47830fc3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d3cdf92e7d7f92e0295614833bcd8bee628ef14c30042bb60ce75d1487904d9be16270650878ec2c0e09d8f314c56ec3b0e0c1705388798c3f09ba298aed8339cd84d9a29a44f8217d385215a5055287a942f1e0a1f0677824b541021ea306589337c2f26ac291eb4670a6fe8e26112ce36b0a610021ea3065885e4c2c120b650b2d828842fe615810b55a1183f05315f978148755c10ee0a770557a6d254b918829e6e899c3be053fbc963e487744161edf48f014c20042d127a1f068496fbc1211bfc9854e8212c14961df3040587a6c14b6171b05c985e4c15467d9122af875738f93f23146e461f272f12c708fde4c768537920b0f6ee466f26100216895ee48774417a217d10506a0f2414120bb751e4c59a4f14e513ac1e4c562cc6d20b8adee4f7d25bb9344a7056abb72690deadc9841db37263fb64026c6e4f3285eb9308d532c76d726125a763f049692e7dbf81a5c9860087a25f9921f81042087f8410220b810b248255c2cd216e148e46c72612da1e35047a64726186e160d0ad282834c0ae08d70bfcb5b2412aa0af3160085a5c2fb60a870ff39231bad9386c904b693e9c6422269d366f61b262d3a16375950b8b2410760bbb0b3d8301c2dce3e470544918f46eda1670f164c594c3ece1e9776508c843f9930c010b4e82835e99217d50fea8213d1993166950607d3278992cf410b0687684189e16695464713279192166974649e29cc0aef0c168647a3262dc2a8c98617b328391931e8f0627a3d043b42662ee864d44ed994190c98616876b4f37e4b9f73c485d3c12ae9148efa4c30043d120c410520830c4146216310f188752416920a57063b82a3d769291497aa46ed26185aeb494da4c28352e41eb498bdb859a42b4acf090f84831ec3cf61ddb051d8339c140e0a270b709b37c141a169d0efb9815c2c1aaa510f3b7d526973ea5490bdb859a5011288f0d2a4edc2467a2dfc1524085d54893e17f705bb877dc968e1e3504b687e1d2c02164cc8a4c30b4155a1f2d0ed69e6fc973eee49052bb9e242f6dee49840085a25c89209e10af0877843aae09d705eb8795c146e1e374bc499e7d15e20a5b0f2d85d5448421df30405855ec16f6162b0f858776c10761f510ffd87f6c2dce1da15d389b37c82be0ad704ec87d5c2e320815108079127cf12178f042787a3ce352dd71142399e7c14b61df30eada5e25cee217551210855ec16f6177b0eed820ec14761ffb0fed85b9d74e24027366f8763c2bb2525b35778563b2f1308d56c4479e271b620800d3c4c2004153a1fff0f6a8775c2fae0af70f7b87f3c2b3e17df041f858fc167e09010f80876743f3ab9890baa823542cd224210fc7855ec16f61ddb041d87f1c3fb616e75ef882ab43e5a1ddf5d38bcec37313c1890616a26243f1ea4890faaabdc313130c090f168777cec6a6de12013b528343130a0d2ee37062614a6c709066aa12243f1ea48928d482ab43e5a1ddf65d89446de76209050522b72242ff21faf05069271c2f8626c10b4197f9c2ea61d5b0ef98232c10d61fe97e44833441672091138e37f2263b220c7912897722614a616611196aebc4172617930fb18228c2ea61d5b3f4f82d6b491316df23e3a7a0309131dad737893f1c2dbdd889f91882004153ad0894ed8855a43ad20b691143742272ce20801054e825a5dce1c089bf6f99e7b01130a57063b87bdc973eb7090bdb876b59e130a0d0bfc9815c3cedb709dc688cf45bf820c0d3f0f877db8e130c010f44a23c4181283090618878c414ae0c770f7bae344973e33d16fe0830342fee4a1f0efb60c2610020a9d457887b5413aa15d50eea82f542aba1dd70fe7824043e021d9d0fcea67c5a412161f788482a9574e2083b0f4b8b0051213763544007c42614a60aad28d487cb43bbecbb1142383295e41217530ead82d6c2eb61df30bf98202c2b160a5b0b65856ac11560b930bc9970a53412232d042c8f6db34131da10b3087e64ec6a1fd965387c82611460a0d1f9974826148addf14e04876842dbe9e81055687cb5e7621ddece04c5a246b861ddf0f96a00248f92b0090b2d8256c2ab63d690bf98282c3c162a2905e587e2c50ce09090f9482d143eb231c8d804c294c2f26083305069ff1d52021fc2c004ecfc55fe217930b919d8d4141a20b8d7f8c5a2414b61e5b0aad8f5a43be6080b0f058212c3e160a6b0fc5b27c414aa09090f94831243d9216d179f8c30351001b3f1960082a5c3d2e1ddb041d87f1c3fb616e75ef8e0b042dbdddf18b448294c2ea61d5b046d877cc3c16158b052d8592c2f2638630eef87cb52de209091a5c8cf2333e30a530f29b47c5ade1c9f18b448f5a4121209c919e4747c62d120a5328d487cb43bbe1f63142382e4c14b61df30af5833342e9a1d710bd9be2c41891d6f1fd78a5bc63b42e6f1cf4085b7b4de32c010f4b820ed74e1faf1850695c9b75e30a5b04ad877cc14160acb05e595a7b15e3d2f17918a16c5a841d2f18556bc8c585e1e2f18b299b01574e1c2f1840082a753b6209690ab4875a42ed217cf05ce8217482420a2f1623825543eaa0af3160082474199e1e9704cbaf2c410760a3b0b73a9ac311e3c0f104b48755c14ee1fcf0f47876b5a841c0f1f918a9dc5cee21ed50f7b87e3c3b5ab770d7b8df7ec58021e9714e4944eb6ee315a50b709f7ed6961e771f5b8bb5c34ee30801054e855a43ad20b690bb4831ddece1eb71ceb8b50855542bd7133cf8a11c14b61df30ead85695fae21ea50ac77f5c6d5de5ededeb8c76b5bae31f2d0b27675c62b4a17b6f6b8c30043d12169d6b388290418620a310f18831dc2f6e1dad0f84831ec14f61ddb0bed8769c19ce09a705069fb7cfc9e0b930bc985fdc16c64b590b9182534166a080f3d3a82773dce315690eb482da42ed2f6718be7bf2c42d1dd671c2d8a59c7a8421dad0f969c6a42c9e0a0d3a7b6e9c63fb6aa70ed38c295534e316c504728cef354e340276e90729c614a6175962c882ab43e5a51a90eef9446c508ef3b168e8820ec120e1687066387a5c17b2) (ReplayFast.packedGroup 6 0x40cf041d82dec3ffee4d95408b1363c9b31fff426cb136741b2094ec26cc3224151215b15f8c763663ffe08d50bfc825bdbeb21f1f506c8253c19120a89706cc57c56cd1a0d98f168cf448cb6641f3a5f8a773beb316890b7182055b4e1af598fffbdd642ff2c358fbacc7ffc819e083b05bdaed655022094f0f168cf44ee8dbb598fffa0d643f7e1e350aba87f1c2c4e1ddb0f1d8576c19ce160720afb0d6773c2096ec1acc7ffc3d460a2d0ac982d942dc65c290542824c419620a8904a7755662bf21fff5d5087ffc154a1ea50f8f877bd36924ea9068d85c6c11361df304058782c2b160aab04358292c2c1633d12db38324caece28810fb28305444420b310504879141509d659c0cc9ca9ddb321da5060085a743ffef5a137d3aa6851d32083b05bd8200d4032749f0ffca616418a608d50bfc8253d4f327627064482a2590c21fc704138589c3bb617db0f1d877ec2bf616077c30879042d421ed9045e82c6330b31fff0401a8064e93e1ff9062987be42ff2096f53cc87c7c102a9f991f418cf44141a3f82cfccc2d947006f799052aa3e66141a92d0fbccc21ac3be615f319e8828346185a79986008594c3fc61de30bf195f6c2fa60ce7057385e8c9dea1ddb0bed827ec3ff61fc705e3825d42aea0d350bda82c6413421ed8f6ccc594c3ffe16257ad09be9d53428e99041d82ded9332094f049282c943e3e1def04019d27c47ba0c52e4ccc30043d121fff54089d89c19120a890ef7878959d318199854b87a5c3bb6083b0fe387f6c2dce789ee74cd10143e3d8e99858ba2684112db699c34cbdfa413ae1f770acf857e5f53186998ae7bdfa3f53387197bf487a24199217a505af8337c3c92178f0b3482c4c11e6b7a9275487df41a360b1b0b8d87c6c2b4a640f0ef985fcc10160a0b0544832241556086b066d856ac1496175b0655879c57e3217f90bd7ac2641a4a172557546c26614a6b9e10602abaa4102a0a550b62833947cd5bf19860085a75a0c2ba290aba825d43bb61e350f5087fecdcd209d90aec82df4f2bd87198b4487a24114af7e9066485e9416be0cdf4f0c82dcc3eaa0cd504f9adea49d521f7d068d82c6c2e36089b0ef985fcc10161e0b0585821ac3c560a4b0b058cf452dd2085f0f1a855d43f8e16270eed878ec2bb60ce70b039057d7a4209d90bd78287c2e326557040a8230c14aa8641399c67867583208f35bd493aa43efa171b044d8202c3c161d6b0b05875d467a296e9042f825b43c6a4fa70aba85d5411aa1fc706138589c9b1e1ddb041d878ec3dda15db06738581c82be2be947686b06610061da57ad09be9c10761f67500c823542ff2089d476887bb5203233d105f987fcc2fe6080b0fb5875ac3aea0a0d156064066141a77e6f00cc7b0d25a1a019d3f487f1c144e16270eed828ec3c760ce7044b8581ca3e98fe98479a71a3efd3d7e9046a9ae3bafd3e7e9374b9663bcfd30cd535c769fa61802ba290aba825d43bb60d350ffd9f65c3c81abe98b4e8594c3ffe0c03068182c0c2e061f030ee982f4c196e0d0f06578757c2c7e17ff0bae82b4c13fe15f968f482b542eaa08d50b348908490de1d4f0abd820ec3bb60b273f94831fc114a8ae90fbe9033ba3d3b2e90ea7b7ba57dd2f2e9063f8229515d1bee985b9a6d23bdd31f7d6774bbba618feaee98452a5ba39dd31e353f94855d42e4e17db041365ba6125a4ea9068d8226c3be61e0b0ac58582c67a20d0904589a9fb95d37c5b044d62ba611e6b5c8f974c25b5c741b2e9860482d4545d20a0d331768ba618021f7d22b3823cc3dfa0d1b0f8d8226c3be60a0b0f058569416160aab0575832ac2c16f7a1063fb65a566d2157504ba834d576d215db05ed8776c2fb60c7b0ffd82d9c19760bfb054383224151247b70f50824c412aa0cd5375b827642bb20b590b74829143de25c295d1889f4c2fddbb698600879043d420a0d06449815d0b22ed516d286cda618021fc704138309c144e162745348776c2fb6083b051d878ec12aa0cd50aed877ec3cf61607064482a2413b244f73ceb85a843de20b58ecb4c34942e4a0a930b498327c2fde2081041d82dec2ace1f674f3487f1c144e1ddb051d8576cc02d9e698aba820d41a6ad669066a82834af9db6698f78ae8c3acd30801283383274113a421706368587410420a0d05c682ca42b020b412473629a63d121fc706138289c3bb6083b051d8799c3ece50670f3dbee8411399c698f448594d70d217ad0fd68283c165e1fdf364bb91a6163a0ad5068e711a616ce1ddb0aed9009b70d30a9d7fd487b542aba1ef70fe787a7c2b3e0a3f069fb3ea547921f8f05fca01a6114aa788ffd4edea412d20c770ae785f3d5f53ddc967d4fd724b31d8fa98508828342da1b7a9c9d485e943dae08f70ee78267d175244a7056a921bc10761fdb061385b9dab018ba9e9d482e3c2cd2598ee9d4c22951b9193a9860085a75eb5217d50fea82f5c2dee09f70ecf878fc2e7e8cc970548213beb5382a90b1282154114a0d250b92aa6a52352e9a94cd4bff05146199a98b7082edbd35316e10bc76a6a618021e8906208774416920a577e18646a77d521d57043b856bc98be166944146faa75d528a3105db859a4d72daea9860087a242ca616650f32825942a9216d30bc78287c19de640f0b349a63c151220810af882fc41762083b0f208559c3ece4e5f066a85874113982a9da5487adc3e1e0c8f0ad78337c887a8dc90ed082fe5d841b4a98f448594df05216650f32825942aca09d70fbb833dc179e0b5f0f248552411a616d36054859a42f1ee0a985fca6d234153df290400702a62bf297295b94a3ca5ae51df298f169e6fc973e465b19e8a96c31e530c0905069b4bb6e5316e16b94e6d242f1d9729857082014c81e9a290faa9671c10760abb04dd8559c3ece631304e882c45bc521ddb0add87fec3b0e1fc7060ba34a412da1e35058e859d4ae3e8da10ea8634a610beb1290bc782a241912167118199d17cd8be163b272f8798c3c7670ad0bc287b9cf2be6cdf169e6c4a61812)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0d72c285b7cec6ab698f2c2e7a05fa424ea9068d8226c3be61e0b05858582c67a29ba0e4c2c2a743cba1eb705a7823cc114acca10fbea1cc3830b0c09674260616153ae6850b2e82abc3c7e0bff0589b3a16bd0e1f7d0f7ea3ee48b4ec28538af79a162d3a1653654285b743dba09230591826dc111e09af664272a17e50a8a85c380aa303e50bc551058997a1c3efaec8522d3820bb850b083b05bd8331c18ce1f6778a8be743d90b17595642c7f655161cc85859fadd43190b0925059287dbb690b0b253ba375217ce0aef051873877cc105617390f9c82444198622a4cc42c5a25c10a31e506728c39c7ba61df3062482c2c4041e0858b44b9c15de0a30e70ef982c2c2da22021101e7bc163ee628430415830ac3be617f30ead831ad6971e70584258fe7c7ba5c705869285c94d6d2e3050ac776c1614a60b1b0b8d85fcc101609db0bad8b3c42ea5d3059ee983123260b1f555ba878c163d121653688285eb43f5a0d370607834bc2fbe08ff057f823cd74e2083b0fb3b64143c9e08a57482ae345620a0c2d7234764162cd21dad0b8e7a416114ab105723482ab52dd217bed882c5834157dd105dd38820ec16f60afb048387c1c2d0e0cc70fb387a5c2f2e24216b02822bc3d5e08f3580275816153a0a530479b8815600a1e5d06118288c3d6e1f0f490282295e40a60b54f687c816185a49a927278564b240bcc0505a778816153a0a5d045b8243c7eba1e9b0ef9857cd300a154f6602c76b5696216e147dc87df42dca08190b6ab8bc42bb20b15198085f65b371980584528cf45da020c2d0f5f858353da1b0058f448594ddef21d650b2a85b943dca09e505ec82b242fa60b29060e85acdc3f299f9040085a258ff2f3f90540a16e38ff308010b4487a0417a217d173dc82295f5720c2d22cca7b43e7f316897efca3ee43f1e639739cb8312412227f16fefcc2004153a0a530452b7ae413aa0bd53b1aa7b443e3a0c2d28d4831b5d57217530b418228c1a6654270f46667e610020a9d0ab482da42aae1fb712898964c5c0591f98556828bbc3f30801054eadbe42ad20b690aab87edc3e9e0c59047c8760c4a26259305e16dbe7b9f28fb905db87e3c3cae1689457cad2c4131e5e5f563097f9c2d227007062462be62d12a8b127548263c1a365e5f5630877cc2d220c4905859c01bb9f308010b4482294624ed5d148e8aa3e49d52bda16fbc82f442fa216774c009797cbfce0c2d665085a44888da8f9840082a742baa1dd50fd785a0cbcbe0c59047c85a443b060bf5106082f0bbef34ea919e8b3d03def31e890b6ab8bc43fca0b150b8a87f4c2fb20ac90b6487db5faf21f570b3b87d3c3f5ee3790452831bc2c1a8ed10556a45252dd20a6ef1bcc263d69621f7d6cdcaa2c3faf30801054eb79e43efa6cdf5ed087b9c3c76163b52bc875a416d21fb71cdd695e772f208a553c4a7ae57d71b9798400830042d12b4b105db87e3cc72e73970624880843b220cd10508835041a52481704388a38bbcf30801054eb66e588f2cfb90aea82f543bae0af70f80b19e51f721f8ee33cc5a24114a76350b6fa7b443e3a0c2d0f9687bb43bbec2790624b31e43b220b0b0ef9b4a8384f30a5306258592c2fe61e0b0ef58236c440e174ce63cc5a2418921d916950833443be60a110ac591a7b88f308010b4482a743ad20b690aab87edc3c0217012d7d8f74c3be60c49048582c2c3b2220211550879843c5608a5115285fcc16b6a090e7dce56e5ef718fb9d458ad2c3ef73b5b931cb9ce5df772e7b985dba66a43b5aa8b12f437eee610020c010b4485a74189265570ec88768419a20a1106a0834a4902e15b10438820843c8215db0b1d8313c3bb61e3b10b687fec3dce8bd0dadcc20050b721688cadcc20042d129eb95f5ca16e613c215e139cb83343b3731e890b2982064137215b9041482ccc188a1d8705c38776c2fb615db04039009c9451beb98452b7ae76b227b4ecf5cc20042d120bd10be882294e72efab9049682fdc18e20d290bc88284419a1fab9cc0093aa469521608cd5ce5ba515d1eab98b448236c503a1e0b04888825b6573abe904df74ae62c1afa98c95cc7a254fa20c590f5482764144a286d0ffd772e610d60a6b0ef98202c2be60b8b7a5cccf454ba1b4b9d34882953a9730a15060a85d4c189209112a1d612e63ee208151c1885823b173948167a0662e63ffe16bf6b2cb22e7aab2d8396a9c82355fe721fff2ce3820ec16f6a8115c1c7fce63ffe1f7d27548346c1636171b0f8d9671c3be617f304058282c10760aab04358336c169615ab052585d6c19560b7b54088253d2dd21fbf0f1a855d43f8e16270eed878ec2bb60ce70b03af485a4721f1f04b78205414aab9e11481754e62d121fff491c87df43dfa4ea9068d85c6c1136640f0ef98202c3c160b0b0ac58292c2c16f6390f38828356b22096f6f708253c67a20a090b6882b443d920b9111107d8e63ffe0c8904a78cf452dd21fbf0f1a855d43f8e16270eed878ec2bb60ce70b03b48e412de0a0d32ab748e62ff2415ec91ce30e5354217b95610a08e610020a0d0bc8b3d05bf4220d12f0b8cf45f2818c39fc1c9ea74c81e0a89676c9b37c3bb6d0610ffdb6763f0731fff5c1ce6d24129dd8398fff825fd6db2f3d9046a87ffcc81e17f904b7a2f6419120a896bec8576c2c761ddb0f1d87f1c3dce6cdf0aba878d43f7e0a0d2bb775f6618021e890fff9b95c10760b7b3b13877bc16cafaa1051699e7cb5de23a2c5ecc7ffdfbb1f3d98fffb0f64b38e083b05bdaa045fbb1c3d98fffaf765fbb3a0a904a76f7663ffe640f064482a24b38e083b05bdb3b643bb61ffb0fe3b67643dce1e3b0b1d9d89de3b21deeececc5a74d9be157504ba82764126a5cdef8ecc30043ffe5a190fdf828b4508e679f052d877cc3ab66aef0f8f857c43de25deae76cc339d74526cdf68306db663ffe1f7d27548346c1636171b0f8d8226cc81e1df30bf98202c14161e0b05858562c1556086b052d8336c2b560a4b0bad832ac2c16af590ef783015b1b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7e5860085a7543ca17d50fea8767c3fbe1e3f0b9f98cfd33ca1da105fc823cdebcac3e50ed282a943c3e91650f6f858356f51c3e58589a4f1458021edf054b8583570d21ddb0fbe87f1c14e9f5e59210855ec3bb61fc75cf287b7c2c1ab8690fbe829d373cb79e70b0687b7b33cbc5511210855ec17f21ddb0fe39acfc3cea0c0d0fbeb62e343cb96e5066f82bfc16de17f95b729009c3fb6083b05bda3b964842f6e5aaab856fb6dcbdae54f40856fb2dcba5656472acb9411fe156f0bfcbdd15b5cb1755121082dec1076cae58fed85b9cd9be515ed972e8b9417f20abf0b06a1c6345cb15f90479b53942eaa08d5121082dec107616e72ce39b37c2c1a715f0637753973d02cca14272831bc2ff28d84c272c7d5419aa2c0148b287a5c1076d1d1048f723963b4290e5046ab6a84aaae433ec872d009c2bb61fdb0eed820ec3e8e0b6705bd87a5db6ca0c0d0b06857e43d7e9765055f890832ecb0abf1600bbf14154a08f3048fa45959e81db65f2b2bd59457326de119089e29c58020a0d6000a7f143d4a0aa505fc87afc11e6675b44c093aa522ca641f068f832c43eddf5658f448594c2f5a1fad72347959615aa486ed2b2c7a242ca61e650ab2855242da617af0bfca259415c29c24c4b2c2fe42f3e160d438c85e7b22cbc06527548224c1a360b1b0b8d87c6c11361df30bf98202c14161e0b05858562c1056086b0ad58292c3f96175b06558582dc4ca1dd97532ccf45e4cacdc50f4aa4993e4cb080105b8855c56a819265bd7782823c4cb08150b4493aa411260d1b058d85c6c3e361df30bf98202c1416086b0ad58292c19560a5505b283014b09237e0fc32c346c2e36089b0ef98202c3c160b0b0ac58292c2c16465b19e8855c49efe6a7ee032c20042d124ea9057e8346c1636171b0f8d8226c3be617f304058282c3c16158b0f25821ac15d6179b052d8336c2b561f6b048d8292c3ad6175b0655833ac2c1699a505b887dc42ae215810586831241a62641f0fa0b969414aa9aa5057285f24131ab4a4f2d2c294c3d2a0a150fa29ce442ea60c330ac96669610021689052987ffc1212160905a0856042c420c217d5287a54142a0c150ba983124166215c90602970642dc617130bf6834cc15860b4357d085fd38d4b62a92aab832fbf54b9aa5129e6ea9619620b65425c66a962d120a5327548346c1636171b0ef985fcc1016158b04358296c2b560a4b0bad82954510217650ba99daa418918ca58602a9293e94b71170bad6d29614a617530ad18238c2b25a4a58fb885b8c6fc184a5860085a74180e0c270b739bb7bd14b16e162a86a2961802169d0fff859043ed208e90bab829dc179e0b2f0f9785abc3b5ef5250fbea0c949d520d1b044d877cc3c160b0b0b05aec943b5a0aad0f47a5ba42c5dbb25c380b24942eaa1f550ad287a3d2dd233d10617858bc3c6a096d064ea3ea4e33d83258b129317c114a17250692859a4159e1ecf0ed6b1893ea4b85257292823cd0e02fa24f292c27cc3b4a8701609261497524a08f30ed682ab43d1eb5c90b176a4963b5a4c5ee492f049416e60cd504f98b004152e1ddb0ffdb2893824b0b13047982fe5b44aabc50bfc8233df44a1f7d5d12822942e4a0d25262f82b3c3d9ec6258b70936143db1fa25c9d4830bb744b0a0d5ac87689611aa486f041d8301d944b0c2f43e2a4ea3e44b1ddb051d8339c140e0a276cec6889618021e890618828c4111217b6ee12c5834186d9c25a01382d8417b617db065d82a1c3fce1e51246365096b85237e2f212fb7250849a4259210ab72416f58425963e9009bf04b16e104a76e09618f61e7b0eed828ec2bb60ce705039b37d7a41b025841d87a5ce54d9025a0138576c2c761ddb0f1d87f1c3dce6cdf053a67f1690de48baf7e2c2c4d5789afc58aed87f6c2c765eb90eed820ec3c760b170f4b87b9c920d87c58fbe82b63f78b08010b4482f442fa20a08f5e2c85441211abc5f16287685ad8a93c504cf9fcd5100193c58479bf7142f9e2767440060f162dc2168efee2e77142e7e60b54400677176b8a1e3f379aa20039b8b16890529b52e414a9b5c58afc830042d3ac9c50bea87f543dbe160d5c34b40043efa083b0613829d3938b08010b44a8714150209e10af0bcfc5fb09a1c5c0e2a3b142bed81c5c400830348f8ecf4127548346c3be60b0b651863b162c1a8800fb62c78b4d7de0d08eb62c30042d3a164104b487da411d21dcf0fe7823cc2dc24c5f0617a1c050552d0010fbe820ec180e0ad8f162e2a15918a17cf4162e7a04105dfcc58506af317b1724ea9068d8226c3be61e0b05858582c67a2ca30ea62c2835718994c58555821ac19b60a4b0bad832ad73c1b8c5bda79ce5cc72e6557657493aa3918bbe4569a2b15442d120a5305fcadd1410ca0a650f4f8557c3ebe0b8f2f4393aa4163617f30f15a8a03ee8b9e810f5f6dd174e8a61870fbe9169c106da745dda287e3cbd0e1f7d33336ed178a8a175962c883035168a1fd973dc62d16c0ae098f564297a1ba68b08010b44823cc114aad450540827842bc20bd7045b87addc709ad4585fcb1545828a8909665087df48b4e1ebf42a2b1516c16ac590c2a2d3aa41a36171b044d877cc10161e0b05858292c2c1615f719e8831bd8b220c0d32ab705163d3e155f0fafb99137c8b17b95d2287b5c3d3e099f0aaf87d7c11e6964505fcb99132c8bce8505c779916114acca17b0093aa446a2086add22c20042d1290450f4082f442fa21fd10bc485bdc121e1f0f0580b061411e60bb756c28229599421f7d047e93aa4e2be0d1b058d82fe410761df30bf9beae410d616cb0ad587eac125a1e2d044985e6417ee1ff72e0c875dc162acd20c822f1544153a0a5375c28317414ba0a030b01822dc11e60bf97bc2a06142a9df7858452b32843efac59138af8303410760bc30fb387a6c3be615f34c027ae161002168960c2b26153b0a0a8104f085785c70b0bf97ec2830356d320836fec2ef68419a2aa312754676171b0a9e8106276b6163e4a1efd66506361617f2) (ReplayFast.packedGroup 6 0x9ca0e3dac20042be62a3d20fda42d3b76b0cd5479a8b003d76b0c350bf48b1b487d18bb5854e875746d420ce30ae18d5443d25a3b5deda820ec3d2e3bad6b9a6f6d618021fdb1d00aead3db6b1fff0507a14d43efd8db58ed091cfbeb6b1fff7c126d6d63ffe09690be7834bc2e5ec5b58b47a16d63b5a16e1709a6e6d7c56a1da1043082e8410020a9d0fffbead4130209690ab485da416ae0c770ae785f3c1a5e172f0657826bdc26a0aad0616856b4145e08f304528b11d0f920ccf435ac5d551569fab5f45ab2ad3756b169d060385b9cd9beb73504ee72ad6141a2c38c55ac2355a0aa2420d95ac7a24119217d7639a78ad63ffe84b504b482d5c18ee15cf0be7834bc2e5e0caf04d7b12d411e608a51196830b5c26aa4b5eee4820bb896b0c0d112e612d610020a9d30ef857543baaa188f45ac2c4c11e68068e45ac7ab5e86a40270fedac0955f8990b58400857cc41864228e05af7cd58a6980b58b7085edbfe6b17b70b349af9bbe6b15ad6d0a67cd7b42adc94f79ac7a241192cf358b5bb1cd31e6b1e97702a8265b6e6b16190f6c75cd616f61f67121087c734e6b7ec70aa571cd618021fff0fc0821043dc216570aeb87cdc156e15b7469a830b43e5a1dad0556824dc12ae1637047982294cf3ea1d10aad8782d9a6b1f8b7a5c634d62bf20a0d6a9a6d4d611e69b48ea9af84d42dc209570479a5c838a6b15ad6e4a614d63c9e1dad6e4a6e4d63ffe09ff0eff87dfde869a9358fff8257c2ebe0adf71aa6c4d62ff20a0d302b875bbc26b169d0b2987ffde86a0823049182c8c2ba609b70edb8223c151e09af046f82cfc17fe1dff05fc823cdeea2ea350baa859a5986a174ef51ac76fd246a1f55066aa4c142e9e0a0d4c68648d7586a16250552856942d3e174f48b2a2ba42cfe096d65d06b0d7186acc358506b9b43186bb7510ba77d0d63ffef855541a8575c11ee1e5f5b4c82e7b086b0d1b044d877cc3c16158b0b05bd2e3506b1fff681a856dc191e90150aff740d63ffeffd5055b82c3c3dfeb6990f5f7ff5611e6bfd5f6aa857e418021e890fffb67543dc217e10ff08204418221f490b2b82d5c2fae1f3704a4aaf542b4afcc504ab6af572baa09570b34830dc2ca6a8d5041d85a1c2ace1f670f4b8c84458020b6d7164822742fa60a0d302b997cc3ce60af9046b65756114a0c37546a820ec3e4eb1c94d5c858dbb3ab1fff41aaa3b542c1e1e0f0b978257c107eced57e4a87ffd5daac8b9045285c941a4a094f0ef7a2a543e3daed58fff85afb9dab16257a2a63b5618021e89706a8774418621e3105a4831dc3dee1df74a6a858942eaa1f550f2a85554fc3e689f7ad493aa41a361ea50552856943be6157705bb85edc2b160a5b065887a8c125a16090ac987d15354994d5c26aa889418f6f2250f3d61356114a0b1349d487df5e1aa96e90bfb6a356180e0c270b73b6763e1ab096d0f1a8593481ee1574f06ac2004153ab69971aaa205516aa1d6957aa87d558b21af55f7e2858956eaa15a50b476dd5618121ea50552bcd55a942083b316382dec3ece1e971908922ec113ab35525ed62d562dbe9354f9aac7f6dfca9b3558f4498bc42ca593558afbb8453c6ab1f770ae78567db9298355840085a243ffe0c810540b2553daab1ef9046a82d543ffe17f97caab45543ba216570fbb8583d3d0215f6fcaac20042d121fff064082a043dc2c95584f08578414aee3850b9b745563ffede5505ab831dc2b9e82c50b977f956184e16e7524a779563ffef6550beb87bdc2b3ee6f1041f7d9563d121fff752a8752416921e0f0f3b877dcfc3e0b137fd4abba59ba1ea558fffab155e4aae7d10f9b7c9563ffedc957a2a8257c129e16bf320785c941a4a0a890644877bdc1b21f1ed62ac3024141a9454c62ae5ba56b91f4558fffb725412be98b8ca2ac7ffd718a08a5046ba879412ddf8558fff8303550aa1e0f0b06877db50ab0b130afc87ffd7f2a7f350f2f7415616f6177b702ac20ec147616e71f239b37ca4b5bf958fffbbe54c16a15fef7cac7ffd1f2a27670b9763e5610021689614aa1e54150209e10af0822ddfb0987958fffb6e54ec6a083eedcac7ffd572a6f350f7f6ae563ffef39522cc8583be72b1fff6e4a8257c11e6bcc504a785d642b4aa19558ca87ffc129eb9955408855ec16f61ddb041d87fec3fb616e7366f9057dae22823904b76e657452a1fff5630bc65412debea171b098ab3e32b17b9411c6c6563ffe17f904b7ad6450471a195840087ffc2c4a0995045285c941a4a094f0ef787c7d152a17f904b79ce5ca22e0a430bc8a08e419a24ea906a082c6c902e17f30b10878ac3af18a958f44ae9c5704a083b05bdaa04479d9a2958fbea1f83852b1fff6e1287cdbf92b1fff6b2c85afbb92be8954c4aac415eaca0b670fb38776c107615db06738309d492b6cdf4252855d416aa44ff0f9a936eb312bb1056c0a7a257e12ac91574d4b4ae42f3df0958479b8454181a160d658a858943e4a0b13045285c941a4a8541478a8763d4de2c704c78ac59a5578a2c01054b87a5c2b2e1ddb041d878ec18f61fdb0fbd944ecec4e6b250fb772c57662a16696e8a8313b662bed150bacb7454189e15a50b70bbf1599421f7d42c8774561812a4157bf27b4563eaa0cd5160082a5c2d2e1e970acb8776c2fb6083b0f1d831ec3ff60bfb0fed85b9c3ef68915648ac30251c298915b66f9009da47209d975108313bc22bf6154da493aa41a36089b0ef98782c1616160b19e88283537418e15d20aa3f93ec2b8815730a85b84aaae0c4ef30afea64189e15a562c885fe59ba20c6eed0ac30042d3a1fff0bea87f543b3e1fdf061f823cd842a084f0b34ba293842b1edf0b06a505570d208a54b7487df42bbe0a7504b68309d7742083b72b26505613e6e5d13cf369057202a9815055f858350e32d815e234bd593302bd0156a6287afd902b160d57d4620562eaa08d57800b9593a02b0b5f6a626405619be0aff400a82355edc98015c77282dec10761fdb0b739009cd9be60b5425263f96114a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff709a876b4195a17370b078797c12fe08f30fec82f65745a4ea9057e8346c1636171b044d877cc2fe6080b0f0582c2c1196082b043587a6c3ed609db052587f2c3ad6175b0b05abe84141aca0d60586e8b7bd9a0c59058a9797c11f216910ec1820042d120a0d0be1ab185f4827e150f4d8784412221df30ac0831242ed616b50af6916e3e85bc0890fbe93aa415fa0d1b0b8d877cc101608cb0415821ac19b60a4b0fe585d6de31a1dd9458882b0c1186555f0f4aa7a33805b1689052987ffc3bde17250f5182d95a39a096f6572820ec157609070b4382f65db9a679f14238296c2cb61df30bf98a19c2e561d5b0b5587f94d5de1f1f2e1483164150a08f905588760c18926d3b048a85d4bdb9b08010fff87df49d520d1b044d877cc3c160aab052d8582d08c215930ac082d8c2dc608210f8f82c54bcbe92b905a887943a39b94b127548346c2e361f1b0ef98202c141694c4ef66c7ffd7dea096ef766e5b343b5ad6cd74c6b84d42fbe868ceb66c7b55cd1996cd8ba78793c2f1e084f0fc78255c2f6ec0b5709a823cc185aaaa10f96af5c5d69a09050b9287a8c16cad4cd0baa823544842914905bd93aa410760d1b5d38877cc14b6565aea66c20042d120a5343e493aa41a360b1b0b8d87c6c11361df30bf98202c14161e0b0555821ac14b60cdb0fd5877ac1496175b06558582d08c2565b0ac985604148a1f6378c682954b8521753068a82a142d060d330f9482aa4191a7eb8f5a6c563c3d4a8ab56ddab45350f924ea9068d82c6c2e361f1b0ef985fcc10160a0b0415821ac19b615ab052587f2c2eb60cab78c68263c3bb217f96572b41551e6a083b057d8241c3e0e1687066387d9c2f2ef58ce8a6c3495029a098f5f7abd2952c99814d8bfcb2b95a0aa8f35041d82bec120e1f070b438331c3ece179777c665936131ebef527548346c16361df30bf987a6c13b6ca0cf526c7685d3525d6f405aa5a35331ad98d7adab9a35816adc9576da830b43b5a0aad555087cb57ae2a42504799009c2bb60bdb0fed830ec3bb617db041d828ec11f60b070fa382d9c3b2e0a87042382dec120e1e970ac38b0055f1a1625069285c942b1eef8d6a588263bdf1b17f97cc66be3721924ea9068d82c6c2e361f1b044d877cc2fe6080b05058782c2b16082b04358296c19b615ab052587f2c2eb60cab0b05bc634131e1dd90bfcbd634120a1ea32cad858142b260aa505b199a7beb1b168906028563c3d4af98d0b71b37143d2a9a70fcc6c763d731b0a0d5802766362dc21f8eccc6c5b843a9de98d8f448232412ae1dad709a7c6362d120a535ac882b0c11869e8d0f4a878542c2a17531768831233d1b168905298295411ca0ce5062485d4c3bdadb04cb46c5b842e9de68d8feb827dc3e7ec674c346c5bfddb69fa8ded46858fd2dd1da8d840082a743ffe08f30f7e823f415fad4c50f6a827542baa1dd505ea85f5c3dee159f0bef820fc167e09010f80bc834125a8a0d0eefa86254c1aa08cd246c20543ee289d10af5877ac3fd61df30bf98782c2b16086b0f9582eac2c120a552a03a9293411b16897a86831242c2a1d910eb8bb435361a89d10af5877ac3fd61df30bf98782c1556086b066d87cac16b60bab5cf0a3293361b0a53458685d4c19caf90cc586c756c16b620a50ef985fcc161616cb0f1587e642cf21d79051c8230c19a1ed0d8fb1a9104199a5ec70ba57d4362d1209890b988244411ca84b95886b2435f21b0a550435877cc1596162b0fcc96eeb921b0a530f0aa44342ea5b10dba14a9cd5c881910d8ead82d6c3be617f30465820ac15d616cb0fb5876343f321ea30ff4a4034157208790fdc82b0c17e9a60d84258312c2c961df30bf98782c3d3609db046db2836141a88b0c506c7cb56419f20da8d4ac837902a16dee906c2004153a1fff04b4855a43ad20b6905ab831dc2b9e17cf069785cbc195e09af13b3823cd481a08a562da6903747eaa8350616876b4155a1f2d0b47828bc3c5e95f553faaffd43d2a1e154806f52144a2608c30ba887ce464da0978dffac5a259fea1df30435b27d414a9cff58425858acb5f61e7906728230dde09e7f58f519481b4feb0a530b0a876443ae22aa10b15878ac1a561df30bf98282c10d60b5b0fa5829548df62228d1fac76842dc240270b4787f6c10760b7b1210bfbd4185a0aad0f96828bc3c5e95f5cc4282b0c1186e9f50b0a875c43cf209091254858abd3eb168978fab27d611ca0ce569827c7d62d121f397382830ac189217f30b988762c1a11fef5aaab820bb7deb08010fffb75d4132a1d950b0ab0bd41302096905ab831dc2b9e17cf069785cbc195e09af13b3ad6d41626b2f50ed088cb4185aa4b4d97aea0d4185a0aad43e4a1ad466c5c2f5fe7aa0bd61626a788fe7ac5a743ffeef355452be3d411ba0cdd0b87827fd09ea0c2d0ed68c5c4973ee7890ea7613d71b6af174fc7ac7ffd66eaf0f504fb87f7c187eda15605aa4323e1eb1e890fffb03d42e921e0f0589b7d2381eb8db50fff82c4d2eea0c0976dabd0d4185a1dad04d6832b43f7ec08904bf65dd63ffedb750fbf8793db92ab5c950549867bb6eb1fff7a1a830b521924b9f04a78cf44f03db3758b4e8594c3ffe16dd04e9877fd1b6ae1350ad6a4323baeb169d0b2987ffd736aa5750b6e87b743da609d30effa16d42e9da5758b4e87ffd62ea0cdd056e85adc2e1e09ff0ea7876b42dc2f175cb68acae362ebb5b5595aa85d43f9ea8a4d0bac2004153a1fff6b3a87b542baa1dd50bef820fc3f1e1dad709a876854311d6758fffbe9d413ee0c3f633af68543b5a084efd3ae36d5db6af4350616b29d42eb2f194e53ac76b42b5abd71555085e3c2f6e08f3486485894172a172535b48563db76a0c4f0b06ac1d5f0ea84750400828348e7e179131c39201cbc2d84758f08baed3f0eb0a430ae187a6c3be60d1b45da8228daf6a0941403a6c1d62d060a8313b4b5ed4128297b5403ac2a7414a61653068d8756ce1de1d5d0ba987bb42d7a16b351da75ed78f6a97b58ef987a6c141a) (ReplayFast.packedGroup 6 0xfcdd8f7ea967379bbe019474e7737610020a9d04ea82f543e021f9d446e87d5419aa09f3160087a5c3dfa083b52ce87f6c181208a52013bd0d4185aabecc46eec834185a15ad055687cb43b5a51a92a338777c114a08f30f7ea29b42f7217f953aeaafb43b42ee6d0577832c43d467c06d3aec2a943d4a161f25ed82bbc2dc67e312c547ad7611e6f05d702eafe7316bb1e890fffac1752aba1dd10ba48295c18ee1e0f0b8782a3c3bee160d5aaea3fa413e6ff3547cca6d236abb1dad472e85edb2abb1fff68ae87edc2f9e0d2f0b97832bdb2bbc95d0ad6876b510ba168ee4aef84d4162608f3474ea0f13a2bb169d0fffb197411ba0cdd065b8343c13fe96d104dfbd9743b5a1d4f472ec23cdc0b9f65dd5f4823cc16269f9d702e87c95d499c65d8fffa09743bfe17370b07830fdbd9a0b130fff823cd1d3af05d04a7858943e4aea4d0bfcb42b304bbac5d069b8303c3fbe16ff762ec23cd40b9ac5d840085a2530ba0bd10be885bdc111e0b130479ae1748b32f5a90afb6e176185a1dad5fe066177e46208f30589a01753f39885d8479a3a73e0bb08f36fce6c1763d1208c905abb3cd3c0bb08a56fce681779d3ac535474e6017616268e9d5fcec7c954b39df9d8589a7e7705ea169d0b2987ffd5b3a175949ce823741a0617030b87827fdb73aea4d4d968753bb73bf39d20138576d15d21ddb4b68b5673e73b8ae978ba82ab418fd939d8fffbf6743c1e1f7f41cee3a758b39fd9d8f44a76742e92df48cecee3a759d3ac59cd6cec7ffc13ee0c3f049fa3a75ad99d59d84df831fc164e7f28d2cefa935dd99c59d8fff85d65d49ae13577668253c2b4a09ad0656a22b43f7e097f0bfc825bd7dea4ea9068d85c6c3be6080b04358336c1496175b78c673a762dfeb52cc74ec7ffc181208a5594e834dc1a5e1fdf0fbf823fc2dfedc95061687cb4155a1e7f0bdfa2ba5086a4ea8d94ec2a743ffe9c9d0b2e822dc3c7e0bff0f7fb7454185a98acce4ec2004153a1fff440e855a43ad217690aab8573c2f9e172f04d7bbc754e3a0c2d0f9682ab43c5e0a2f16238333c3d4ae09d0ed0a2ad50f91e09d9c33a64742ff216cf5d38820ec16f6242145787bc763dfa891d638ea9c74185a1f2d0556878bd043a0a2ed38ef2054105dc71d866787a95843a17f9518e878bc3e5ae135201387f6c10760b7b0f4b89084580293c4d18ec78b5523a40270aed82f6c3fb61ddb0bed820ec11f60b070fa382d9c3b2e0a8705bd8241c3d2e24211600a6475731a16cecc8ec7dc42dc65cc6d48ef84d5823a91f8c48ec7685c26a0c2d0f9682ab43c5e0a2f608ec5a2414a6821d066787a95b76a921d0fb885b8cb83209ab0ad582eac3be617f30f058562c14b60c4b05ad87fac2c1215930b9882a3411460c490466877b42ea5921d8b67b08742ff2ca6ce10ef48343e9d821d8b448294dcfea0cb10f5182aac2d561eab0ef985fcc3c16084b0ead8762c2cb609eb0b048564c3ae21f6305a6831242ea60a6d0ac6620763ffeaced0eff85cdc12be0c3f5a9a87df49d520d1b058d85c6c3e36089b0ef985fcc10160a0b0f0582c2c2b16082b0435856ac14961fcb0bad832ac2c1633d165f66afb748da9d6ce5f6c7a243ffef6c504bfbfbb4120ab4850616824b41126b9350fdf9009dad5a15db05ed87f6c1876d4c50eed85f6c10760a3b0b5f877643d4e084705bd8561dd4ca16050f8f82a9418b24b47364f879c42fe216cd050482b2412624562ff76c7ffc3bde1ea55b76b53143e3e1dd975328224df0c9b6ed8fffb5ab52dd217f9062c85afc3f7ecaa15d38878d5726a083b05b09009c120e16870aed8776c3ff60ad9040c9e57c17b209b52f2fa40942d220c0d05686b3b62eb208010b44a5db413c215e10ef08275c17ae09b70500bf614106ec815061682ab43e5a9149051b82bf49d520ac3068d87c6c3be60a0b0465820ac15560a5b0655a3db4120a1fe9045c63db619ae4d5b723682914b851976d8b4e8594da6da16dd0f118348d26da1dbf709a9009c2bb61ddb0f539aa9d18aa167ee9b6e7cd526dbb5355636a5ba41a36089b0ef98782d1d5a62a8ceb6c2004153a1fff7936827542baa0bd5041f87c043f3a51a9745a87cb43bbe8a6d0bdcb2b9410761e971600bb9b415de0cb10f518763415d609eb0ef98782c2e5615eb0f55a27452849ee6d8482aa9b598da161f0ef585fac3fd61f710b7185fcc14161e0b0f958272c17560c050bcc9706354db0a456536c2835a2098a6dfd4687ebbe4dbb53556368346c11361df30f0582c2c2b16160b40d687cb52dd2a0d963526b1b69d52b534e636c2004153a15d505ea8777d13a2161ef236c32c45fc5a46d8b2987ffd20da09d304db8223c11be0b3f0eff85d3dc26a0aad0b3fabba56a69906d8fffa5eb41a6e0c0f0b2f85f7c3efe1e4f6e4a82ab43e5a08f3045285efc3cfe96e9505465eb63ffee1350616aceb42f4a09d70fbb8567c12be178f0556822956a6a96e9042f6ceb6100216890fffa36b43d020bd10be887e242c1e42bb05dba2ad412ee0b257d5c636b62d120a530fffac6b43f4a08650f6b87a7c3cbe0b8f455a82ab43e5a08ef0fcf8317c164adcb916e16c6b63ffee6ad0b9b820fc129e08a540d6ed4d52dd24ea965508346c11361df30f05a3ab61616158b0b05a8363ad5b1fff6d46825bbcd5b0801455a89085b5ca0aad0f96855ec16f61ddb041d87fec2dceba71366f827642e32d4ad4642af2b4150208f34a566f2b611e60801054eb62b42baa0bd50fd78777d491a161eea56c795ddd9994adc642b62b4146e1e370fab8335d754a0ad6ec56d2f6d6a6998ad85068fd743d3630496f60622b63ffe972d6d96b42b63ffeb52d709a830b43b5a09ad065685cdc2c1e1e5f04af87efc12fe08f30fecb00b4120aeb2ccb96c594c3ffe1ed304db8223c11beeecd0eff76cb613fe9b2d8ed6bc5d3d65b1fff5a96b84d4185a1dad04d6832b42e6e160f0f2f8257c3f7e097f0479bd0b41a4a1f1f5d38820ec120e168772966d4b61a6e0c0f0b2fbb6d3ca5b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x96905ab831dc139e172f0657826bd3c799a7d8b4487ffd44fa1dd10fc48595c10ee160f06878223d3c79a27d8b448294c3ffe87bd0bd287e9410ca1ed70aeb823dc3b9e1e9f04cf8597c3cbe155f0eaf87d7c11be175942da82e3d10fa08f3603e93aa53f79887d8baa8235448420b7b05fc820ed9b9297ace03ec346c3be6086b045282fe467859fbde7de830b4aaae0b9ee7def50843b5a0aad0f9682e3c3f3e0c5f045282fe5c5b987bdf79e830b5377a1d57499e66ef63d121fff56de87b84119217d70f9b82adc2d6e15b7639a876b4155a1f2d04ab858dc126e08a554de6b6f63ffef1bd052b87bdc3c1e0b0f0647876b4155a1f2d0bdb85fdc101e08a50afca2d75537b4ea9044d9f16c4879f1bde8de833fd4c79d1bd8fffa06f4187e093f0f9fa78f3037b1fff585ebbaf410469e3d0aff7baf63ffe98bd0f7f877fc2e6e083f0fff85d65597ae4bd0f7c85fe516ba096f4e5e8315416264ea9474e8346c1636171b04a7877cc2fe6080b065687a6c13b6175b6506825fb397b0b130479a0e73597b1fff0b12856943b4a094f0479857e56539e4bd8589823cc2bf21fff474e8253deb6ad0accc5ee44f43b5a15f97e1e85d3c2b5a885cd85ec7ffc18060cb70b1f85ffc13fe0bf945ae876b43a9e0aad77747bcf62d3a1fff709ebccf419ba0add060185adc2e1e163f0bff827fdf47a1d4f05fca2d743dfa15a54cc6ac4d51159f33de99e82cbd4c79d33dd19ea4cf63f9e15af431e68cf61802ed3d052087bdc191efa3d405ab84d3da7b1fff4a9e857fc107e0c3f5c9abe8f5eb69953dcc9ea44f42d3a9e3d0b6e8208dc26afa3d4b46664f62fae0ab70adbb1cd5a27a0bf90604bf373a27bee3d04ab644f6167e9e3cf09ec7ffc3dc20a570eab85cdc196e09b74f1ec2fe5f879ee3d8fffbe8f42fae1ef70fe785f7c107e163f059fb18f34c7b0bf9491e718f617f2d9dcc31ec57e51479fa3d8afc87ffd147afcc5060182adc161ef23cc51ec2abd5149f23d8f1f82ffd63ba1efec91ec7ffc166e0a0f0fbf85bfdf87bf43d069b8303c1a5e17df0fef823fc15feec5cfa1ec2005887a09810fdb85f3c3d5ed95ce21ec2a7414a6cfdd0f2e8308c14461eb70f8785cfc11e690150616876b43e5a49a905a782dfc114a1593052d8556c3be61e0b0af9b34d39fbb08016cee82204150209d705eb822dd16ba1f7d46eebb77413e615ad709a876843b4ac8b50b709009de3a20a370f2b96d7c3c6e3be1056b858b43e1609250fb8baf13dbbb08f3474ea16d43cad8ddd860687b0d8bba8e9d0f2b876b42dc2bfd4e2eec27cc2b5abfd50ed2b9093b3bb0a9d70ee82974121e1e3f58eea16d42a9db1dd8604a21742b5a8e14f0eefbb743eee159f0ecfb7b74114ad36cef6ec5e3c3b5aa934f76ec20042d128add0f4082f442fa216f745aebeb74176e1dad4cd4b84d3f5bb08a523538562c2c120c2d709a87685f7898addc96e87b55816a08f356ce64b7745baeb5cf16ef72e414a9a2ddee6eb14d579ba) (ReplayFast.packedGroup 0 0x7ffd34fa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 72, 76, 79, 90, 113, 121, 169, 193, 201, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h72, h76, h79, h90, h113, h121, h169, h193, h201, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b100 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x36f006f41d7a1cbc1f3d079ec3678067a1d3d071e031e87ff707fe03fe86ff417f807fa1dfd837f017f417ba09dc1edde19fc09fd006e81d702d7403fb0f7e04ae8297404b838bb83bf03e74373a039c1d9d06cec13380dfa1e9d034e0d4ef812706bf40c3a1a1c0a1d010ec003815fa02fd01f606f6817b70cf600f683bb435d839fa1b6d839b009b418da0bac0cfde04fc0ead0396874b004b41c5b0416047e803f401983e9b83d301d34169a034c1d4d06a6c12983c9a064d0d260526fc0498389a084d0fbe0dc682e36038c1d8d06c683df01634031b87a303a340d1a1a8c1c8d0046c3e180e1a0b0d01860e86f03be068686df41218021a1e0d838301834101a000c0ff5c37e807ea1df506fa04fa807d60af402f50e7a833d013d7c11e81eea07750dba05ba825d601741e75033a869d009d7043a003a87ed41f68376a03b5876d036d40b6a09b401b5e1eb40eb5035a86ad02df4016b079a059a824d402683c6b838d018d4346a0a3402350e1ac1868086a003507ea0deafe03d41dd506ea81750275403ab0f6a076a81b5435a815aa02d5c39a819aa04d5046a006a83d5607540b5501aa875502557821501e54372a03941d9504cac03283d2a0e950d4a064ae08941b15068a8145004543c2b070a030a828541028002be1fe40be502f28679007943dcb037205728339409c811ca00e5c3ec81eca076505b201b2875960d64096500b287990199786990099418ca086400650fd2c1f48374a03a50ed206d2e09a401a5035286a900a94394b06520252802940e48164bf0e920292824940248104a002581f106f14178a03c41dc506e2e05c419c504e2807107b140d8b00620fa281d141688068bc3a88128a0e4503220522809161c440c4502228211001170fc207c281e143708170a0385876101614130a01841e85f03420d4282a140508390a0c85812101c14360a0b041d05c1a08120a01050202040287fe607f81bf905fc80fe077e7837e00df403f21ef80ef9037cc35f039f204f9007c0fbce1d7c0b7906bc879e019e434f30e3c063c87ee40f701773fc3b70137201b9035c0d5c82ae602b81cb9065c822e002e43e7383ce00ce43a720d380a39011cc1fb00fb21bd905ec01ecf0eec06ec8176433b013b201d987b601b6439b20cd808d9c01b03eb20b5901ac0eac8356605580d7d0f2c839601967c34b014b202590e2c022c801661f980f9906cc806601a64153380a6032640932089800990f8cc1e300e321b19058c0d0cf010c0e0c830640fd037d209e9807a015f412fa02e81ce9c11d001d21f6905b400be825a61e7c0e7d033e805a079a7e1a7c0069053e836a022a41e530d940194834a4025004fa0e29c38f834520a2901140e14820a60fc807c90de482f200f27837201724339209c81ec90764c0590199204c904640064e1f481b4905a48152069241493012404248012417100713e1d88058900c487a203a240d130d44054480a2418f81e1383820182434120208047d043ec00f800121ff10df802f8f0cf800f881bc435e005e21cf1813c023c401e21f700f71c3f7816e203710eb806b8819c604700871003887ec03ec7f03d806d8806c40d6035620ab180ac012c4116200b01f310798e0b3003310e98824c078c438630fe803e886f4407a03ba3c1ba013a201d10e6802688234600d01f5107a881d400d470ea802a8805443ca01ca2065186940094438a204500051f0fc807c881e44372007221d918364006443d220e9006910d48e0a90029101888744034440a23070803088684414200423c382010221fe107f003f086f8603e019e104f0807807b870770037083ef419c009c208e1803807d843ac20d600561f8258005843cc20e6002610e30c18c008c2086100300ed08368704d000d087a841d400d421aa180a8012843e420f200b21e1d200d2102908248004843c43071003de80884377808438208000843f820fc00dc102e0c338035820cc1046007a0f81d002d0406821d40054100a0c3c801c82064105de0d20e0a40024106208110021043f0307c003c082e0407003b03c0b00077a1dbd04c000c087a060e801a81064082c000c0702800480804041c000c020a01808007004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b05558156c0bd61e948f1ac29cc15c60ff3077185e541de114358200818a415ba0a730caa82e0409220a91056783ca4097a12a90ff4818ec167605c9021582cac1cd60f7b07fd816cc09e60ae3077183bc232ab0bdf08aac100415ba0a73022083f2c2a92042b02218190c1d7605a28bcac18a41cd6056b0215818ac15d60b5b0f4ac3aa409aa05b48d4ac2dac14f605c907b882dc40825109582008694408811715856e8177417ba0fdd021e818f43c0a1dc90aa483b240b921365031483a2415121ca50534853940b660f7b027d82bec0856062b0595817ec0c0e0f5b0a644539615ba04e305de87e1429f21945075944d960802062902208124415220f290ff485e9417c605e30eb483bc40bf6042b073545e9614e605b307bd82bec08560b2b02fd82eec09e604c307918168a394b0401024082c24350910a5858383a1c1e0e0587023b8163c23411525892c813ca324b1245027187e14258a0eb28d12c18a415ba0ac309228138c1f7a1dc90b8c87e140b920eb302b886a1409aa0419078481224258b194505918168c1d760bbb021582cac0c360e9b028d839e437d119458539813cc1da60bfb031582dea248b040102d9866141df60ac10c8247e161ef60afb021582cac0bf60bbb0ef4466160b66047d027d818ac09751a858314841a41d511c85879182a12290b0e6b07bd867a40b651f05853982c8c282213058ba8813ca3a0b042b075d454161df619058555813ac0b911e058200818a41f0204710538812a4165e0f2f0f6c47fe6295205c88bfcc3acc08060f7b021582aea2bf30fd90590467e6094a04e488fcc2a242df11ef9876983aca2df30e89076946be608560b6a897cc2bc409e204128a7cc2b54164605a30fbcc3eec1e5604db02da44de614e60aeb02f5810ac15560ebb07bd8101c0b4605b3059183fcc09e510798b0083dd23f730629026a82cd41d520e690305456e60c461d3908dcc2b7414e60eb302d983ff40aa60e85074d8166c0856062b0a6c82fec27911d39853983dec15f6042b059583a6c0bf60bbb02c28168c15aa10398761813ca3fb30a7307e5814ac08560b2b07bd853641ff61fc88f6cc4aa4159116d982798154c171512d9822082c241d5114d9856e83aec1ef605a305fe83aca36b30add0539871640b460bfd07e183acc09e60f7b092cc10ac0bf51c59853983aec1776042b0595817ec15f604f302a983aca2b33041902c24666614e60fcb0295810ac16560ebb07bd83fec0b461099875982a2c09e51719853984064085605fb027983b241ed604eb059582aac17760efb02d182a2c1d65101985b583b223fd30ad5059187ba237d3110107a982ae23bd30add09c4829ca33d305e305f183bc23dd30add02c283a6c0b36042b031583aec1ef6053b02d186da60b66136985de812f23ad30add053982ef409c604f30b34c2b54164605a302c283aec08560e9a8834c2b7414e60aeb0775817ac08560b2b055583aec1ef60b3b020385e2225531dc90311852a614e60b6b07b5813ac08560b2b0555817ec17760efb0814444a614e60aeb02f5810ac15560ebb07bd8101c205305a30fe4c3acc0b66055309e4c2fcc09e51dc9856e82dac26e20add02758462415560bbd077d816ca299306290539829a41cd205b5056a813cc09c61f308aa4c2b7414e60fcb0295812ac08560b2b055583aec1ef60ffb079d85e260b6604bd09c4c2ef409c605a30591813ca23130add053982dac1ed604eb021582cac1556063b02fd82eec1df604bd02d1816cc164611098271813ca3c130edd07be840223413040102f083f8408811409825e8178c0b651009857e83c2a3fe30579022283c141df113f185c8811023be30edd027c8140c0af111f18200814ac0a361891022044bc62f8205788e78c16ac14d6042b0555818ec0bf6047b0b4844dc6097a042b031d455c60b4619718dd882bea22e30ae302d9479c634e204fa8b38c10ac1ef51a71831583f6a24e30bc30785471c6158e173107c3810741cee04dc8bd8c161c178d1bb1859582eea27630529073982c9c172e0a7702c786f4417520f5d074c811741eea0b0b077947cc60986060a8b98c14a41ce60f47056383c1c1f0e06270547839dc17520ef3022e83d72286304350779460c616960f748818c2d2c1de51fd182c3829da2fa3045d077946f4614ee058f0b00813722ba30edd027b83c3c1d7a0bb30301811ca25a3062902b482da40c1518d1853985284382204628ba8c2cec16560ffa89a8c3c1c08ed1d518300811dc26420f07028882c443e211a51856e829cc1f961b910ff04614615ba0a73057584b843723042b02218190c3b011591876e829f416fa04728f48c2fec2d2314a10b8846a460892063502cc4724608021a010314462461e720a788848c3c1c3e230b0702a045c4615ba0a7308888190c282212a102794444615ba0a7305d183e8c08861c118565813ca28230add05398190c24c11fe1856e829cc1f96052b0255810ac16560aab075d83fec1e7619608970c2b7414e60aeb0775817ac08560b2b055583aec167604070cb0c528409e60acb095083e8c24c30623025e471860a520b9907cc82ea220c305d1055847e860b220eb08bd0c3b1c178e0f0702c382a3c14ee11a18b0083d723d430edd05c18160c1d7912a185658130c08c514a1826582c8c1f4510a187e4810a40a921b2183048150226430edd023b829dc1e0e0587058382ddc178e0667075e810a40b0617c107bc47f060c5605ba8be0c18041dba0fb90281815040c4204f888e0c3c1c0b0e0b0705e3815040a920fc88a60c163c2c021a408860c1804178e06670aa0810a40c4205788aa0c18041d0e0bc702a0819241f911a41826382c9c14ee0fb105d8814a41eba04dd054c83ba417511d81875d82e8a2b03057d02bc466060c020e8705e383f24085206490e40c10240a81148182948119c0ace0f0707c38189c1f8e0ba907c483f2232030ad50880c2c8c17091e0182dc815022c03180107394680608820ea9029582cac1dd5180182e582f2c1de5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe905a682d44161a042d078982a4c2a461c5b876e8516e1d7a185b859c877c220b70601076e83f34179a0afd0f4d82fa408420b0d02fa47a6e1ce6050b07ca82e4a25370fa30e4dc2b7414e605230211813cc254204bc8d8dc15240cb9131b830083a1c178e0fc9021482e243641161b8f50813e2343711eb07d14486e08a60bb28e0dc2b741d060a83025e4406e3e5605ce8ff5c10042a0a0ec90945813c43e8515eb85aa8432a33d705230279447ae15ba0a730db5813cc0bf60ffb021582cac1ef60b3b08e983aca36d70add053983f0c151604bd0a3583aca3cd70a73031d817ec2c55126b82d9851cc0a49146b8b38818ea30d70add0275852a415560bfd077d83aca3b570add053982dac1ed604eb021582cac1556063b05dd83bec34560eb28f95c10040c5204710538813223a570ac30302454ae15ba0a73031d817ec2d95162b8d65813ca34570a8b02a984da40b45142b856e829cc17e604e308e98168a37970a6d079f44f2e35260f9d08524572e15f60b2b05dd83b14200516cb8884812f235970add02d983acc17c60553025e4432e0a3a0f0a8fa5c29cc1d760f7b02d983acc1ec60a8b078583d0c0b45164b829483a5c1f2e0f0703238189c0aee15fc8fc5c29cc15d605eb021582aac1d760f7b0203842641f45168b8985829ca35171d0507d144a2e0c520f7b0a82810ac16e21f628f85c16d41d660e8b076a44c2e1d760f7b023182fcc0b65110b830082c440a2205408d05c10ac1d860ebb02314502e37061bd08c05c14a41ce605e905aa85d0c16b913f3829483f9417ca0baf07d783ae4218205d50a408161c164e0f6702f382e5c17520f7507c487fc40c6216028cb9c39c417e20baf07f283f8c0b660b250a39c13ec0c560f9a8839c180409c2056107a246ece0b5e064d0b59476ce0c020bb107d8815841f8205408b59c29cc1e460fa3075d816ec0856062b074d817ec15361c85059a82b5433c51933830083f2408520b890e40468ce27a60fa30231852843da60f7b0215818ec0bf6171089e9c2eec36a60b2b05a98750a23a70bfd025e47b4e15ba0a730759816cc15160bfd0c8182ef409e61751025e46d4e14e60ebb05dd810ac165605fb057d845c409e51a5383148425430a20fa30754811ec0b220aab0535812c2272704530ae84764e0aee064707cb4664e1e7e0bad025f47a4e085217b10de846a4e0a520e730743842940b0e0b9d05938163c37a21b8305d44744e1d660f7b021582e6c08b60bc502324684e0c520a73078a83b2c0b691813820082f84082204408bf1c10040c520fcb05758578e294604408cf1c13cc1d8604048f71c3ac41f2218628d71c3fec398512e38211812f239c704f305ca816d231c70fcb021583aaa3ec70aeb075445d8e158604bc8db1c2aac1e7604bc8eb1c29cc0c760b3b021582cac1d760ffb0a50840e431a1146382e282fba30c70ab107588418415a20b910e4844e8e0802063b079d810ac155605ab025582ac41d620ad109f84528e09a20ea88c51c16ac14d6042b0555817ec08f612c28e91c18341d191523830083b7409b20ad902bc4588e1de6051d0a114488e17d204510ce14508e0cba0b5c8c11c39cc160e0e8707838161c1f1e058f0f9a4570e1e9a0b2c8ce1c2a8c17d2055105a645b0e0a82053907d244b0e08c61cc385398132c382118c382158141a2187059d058c47d0e161204408ba1c2e741de51b4387ba83c940ac91d43857d83aca2a8704290bd88530222870601029482c1c0c4e0541022882ea228870ea502d2810e40b251f8382e183c2a2f0705e3025e46e0e0a3a0ef289c1c18041dba0aa3074382f1c0cce0617077b815041fb20409027c877c40af20bc907c1819941cfa0ba48a81c15b41e7d1903857183cfa22070ec707838145a2c0706010a4083f240af20ec707ec8424220070add05398110c0c8605a289fec10ac16d605c88afec3d741f3a0ba888fec100415ba18fd058082a040c7a0f3d08da463f615ba0a730b1e852f4377a103d03218150c17ba053d02d186f341d760bbb021582cac1ed60ec902e4815c42e191bbd8200818a409220a910567814040902171508da8188c2ae211b88a5ec10040c520add05398110c207a0491054881404090217150adc846d22c7b0401056e83c041d02043d059e850d2207b0401031484aa41d9205c90ace815c416e20469053485c54379a06230fec8110417420fa10bfc8154c24ba155d0215859722abb0a7307bd816cc17e61a948b2ec29cc0bf61038892ec53640b46042b02dd82eec0c560b2b020d847c417b2131c8acec100414e613ad0a76878742e6a14f902798783409c61e3507a082b04391a131d831d85044160a05a30fe082a6a3c3b0401031482b74166a0b9509bc86d6433320ea90e52810641e1204890220817e41d8219250f82812f40b461d05031d453b615860bf9031482b7414e617350d56810ac15d60e9b031d8141c1d5204bd0a088135408320619076182e1409e60ffd05c544eb6299a1f2d0b9a86ab40856170d026184f32355b0a7302ad83dec0b6a05b3056a84f223e5b0401056e829cc081613cd0215829ec1ef605b3031282ef408261f05057886f343fb211b90be6c168408811bcd89fa84552279b0629056e829cc15d605fb0b8683aa409e605dd020c87fa2299b0401031482b742b1a1379075482c2408320f090244859a4209a042b07e585c34088205dd076086892209b0a7307bd853641d6605b307f9865122b1b0a730b9a853e409e61e0d027185c34391b042b02ad853640b6a04d50d4245c360c520aeb074d818ec1d521411026a856623c1b05b307bd813ec15f6042b031582cac15d6060707ad87ee40b6913f5820082b7414e60a810740865d40886064307b98168c1d760bbb021582cac0af60f6b057d83b2423f20eb28cbac100415ba04bd0954818ec0a760ec90215818ac17420e890544816841ef6059b05bd864043df111b582b7850d23d6b0fe7020b83c1c150e062705478165c38c210788f9ac3c2c1de517358314817ec080e) (ReplayFast.packedGroup 6 0x62703078171c23ee22a102144be860a520e73057987d3c0c96044b07ba82e5c1f2e0587032382f1c0aee0429057482d727d430af716e04ba860c520fab077587f3a75430a730295865ec3ef522a187e487b1c16652ca1830082c3c091e0f07032382c1c0c1e042702a083f240a92064905994ac861dba0e73077988484151e058f055e83c1c0b0e0bf709c9484860c020e73077982a3c1d1e058f078382a1c0b0e0ec7028783a1c2a82110707e48641c16652021821483b1c1f8e0427078383e1c0c8e0b7702b38123c5b830edd0f508401c1f660f79078183af243830fff0eaf810a41d8e05c705e383f1c1e0e0a8702c383e1c160e0be7021b83cdc1d6e0b77054782a9c1f4e0417022b82cdc1fee044f05cb82f5c14ee056707ba83d546d020ebf09d782f941fca24410739814741fda0ef307ea810942886041e9220c39cc17d20b5d0a9382d2c167e0601076e815340aa2048d0f778197439b605410af58124c0a920f4d075e82fd4155a063307cf4da060ade0fff0a7f817fc17fe04cf02978177c0a7e0ac50326818a415ba0e7307ff848fc3bfe0ef302f986ebc3f1605dd075485bec72020f1d053f4e4060802060107ff82fa43e960e91021583f2c16360a7f02a88150415860f2102318628c088205bb0258817640c5605d1054d82be40c091dff87ff8122c1faa04350b7d8157c1fde0ad3025c8744a29ff13af022682b1417be0fbf07af816fc15ba0e730e3f814741de6048b0b7d8177437dd1c7f856e82fa416ba1527054e817cc3f161baf02ee85bec3e96042b056d8176c297e0f4f020687cfa297f048d078583d8c3df51f3f8314818bc1d52052305e883e322a7f0add0539818ec0bf605070b6c812f2247f0fff02ff82ffc0bbe053f056285d7c1ef60afb021582cac0c760bbb023183e8c15860e7307ff86ebc282205f30a1883fba2ebf05b3075982f8c3a1d1d5f873882fc41fe20401056e8787c2a3e0fe50d8f8567c283e04f5057a818fc1fc605b30f3883b322b3f0add053983ffc0cc60b6305b983dfc0b6604fb031583f6c08760eed056646c7e16fe0fe30ae5816ca2a3f059f074f8147c283d1e1f820082b740cb20f590cb983dba283f064d0f7785bbc27de0ac50df7c743c360d13ef8762867bc17c61efa8cf7c3c7c0bc61efa8f77c3f94163d16ef8314829cc1e2a0a95056f8187c1fc6126a8fb7c3e8c331e1525075d44dbe0a5204e9032a810a41df20ec7078382d9a34df0be507f283e7c33020b1e8c37c39cc14ee058f0be882d72375f167b098344ebe1ce60ec705e385e841e0e058705a582a3c281512af8294813a40bd21e928c57c14a4245e05870a9382ba41fda042902e38109c150e064707fb8123c2435122f85e38103c1e1e04290dfb82eca3f9f0ea905e8812c2379f052909678161c178e0fc9078c812641eea1d9305ae44b3e0a520b97053b83dd41d320b5c8fa7c14a4220e1fc702c3810a415d215268ca7c14a4161e0f0f024783c1c0b0e064705838189c1d6e0a770213810a41f920ae90ac7c7b1c2845198f87d182e2c31860eba8b47c18a41d860463075d816ec0856062b05758181c1d520aed03054743e0ca60b150a6382efc27ed1e0f829483f241d8e0f070313810dc1e6e0ba907a683e7409591bf787f88114a27ef1997023a839d408fe16f688fbc10a42c6e0fc88b7bc14a41ce6117707b6813b4212e1e67032f85a5c09a604ff05a483f24280e04ac88bbc18041dba0fff0edb82b641db20eef0b0083a3c3cce0a87023782c5c16c91db78f4b868dc2c020a8f02c782e3c1e0e0587032383b1c1d0e04a7021483f243d8e16370c9b474de32660bf105d4464de3cce169702698117a2c6f15970294468de15ba0a7307ff8799c0abe1b67030083b7414e60e7307ff817f409a60553057f813cc169205f307e483b1c0b8e0f07054382c1c17ce0517021b83cdc16ee0a8f020b83d9415ca0ebd077983f141f1604ad075683d3415c20e93028485b0a2b2f11c70aa04665e08fe1e170f4bc4a5c204d1697856e86d9c14e51297856e829cc1cda1517025f4425e15ba0a7307ff83bfc1cda04ff0a8bc2d4c09a6122702794785e0a520e7307ff8639c16da0f6d027783bfc16ba0a7702c382f1c1f921e67032f82d24330204ff024f83f943a0d1ce787e48440c09c918e7881382b7414e616670db3c12f40c76042b075d8118c3bf60fa28f33c2f94330d166782fe82b4c38cd1267831c8150238cf0a7302698154c09e605f30300839cc1f3e04bf05a483f241d8e0f07028b8195c1e6e0a8f077982e741faa0ead057282b841fe9132782c383a1c3b651527873982e5c14ee058f07ba840c416b91227825e8682c0c751427821487b1c1f91102787ff83afa3f8f0edd07638109c1e0e064705bb8123c340d11c787c48761a3d8f0601029481524370d12c785a581972398f0b0b024e4531e15ba05fb07fd810ac16560ebb059d8474c1f4515478300814a4151e058f05c783c1c0b0e0647076383a1c094e042907e486e1e0a8204490ec3c17c417511587876882e32330f0ad309834461e0a520b07074383c1c0b0e0ec70593810a41f920ff1022482ea2360f1b3b075944c1e2bf60a728e83c134c16a616fa8c83c15240a811107876e813dc1e1e1a07875e83ecc1cfa0bb28a03c3cdc300f0f0707634401e1dba161b0f5083bf408e513fb8fe882d723bf70a8b081c457ee2df605730d3d82b723df71b3b02d945bee2376147a8d7dc3f2c0a56042b059583aec35c604628fbdc3f2c0a56042b059583aec1ff61e7a8cbdc2cac1ff619ea8f3dc730c1f45167b8e2c8686a34f704bd08f586a2c0c75147b856e829cc09e6168b0215818ec2a5604bd02d9865c4254111bb856e817ec1ff6042b059583aec1ef60b3b0db48118a3e771a410bd883f2236770f7b057d810ac1656063b02fd82eec2535163b830083b741ce60aa302a0841cc09c2056105a1811141df2055507798152c16ba05ed05a645b6e168a064505b0814c239b70e7305518416c099a0b9d0c058670c1de6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9f079f83f8c25e22e8902de83af2720b060102948b3e41e0e0ec7023382b5c08520fc902248152417520527059383c9c150e058707c38155c096e0e87031b8135c0a820f4d020483f040a42062105ef816fc1dba0b1f079f83f8c367604b3032982cfc25e20ebd07fa8b0e43a46055d05964b3e60a52062707538bae4175128f9855a83f9417ca377907af89de26ef313f3149c49de617be06010294839cc34de058705938169c172e0ab702c784ec417520fe907cf83e2417aa0b1f02a783f241eea0ec702e3811541e0e0a870779861bc160e051702a3811745c7205990786814341ea231b90afc815041e4206311f1c82fba637306010da1810243c012eb9830083b7408920f9d07e48783c1d8e0f07032b810dc1e6e060f07a683cb41606373907b083fd26e7305990d48884e276730bad09e94ace61dbe0adf076582eb42ddd2d3982948126427f6131a9c9cc4b1c1ce52939853783b2c60b1213985ea814ca7c730f230d294b8e6398e0e729b1cc39cc0a160b0b07e64a8e60a5205a907d483b2c70712c39876e829f409fa04f89c1cc14a41ce62b9905da813a40bd20f9505aa84dbc08520ec702e382f1c1f8e0427078382a1c0b0e0f87032382d1c15ce043705bb82a3c154e0457059b83fdc14ee0567024789d641de528d98314861441e460ea907d1813543ef1275995ac8602c204d2b5987ff813341d7e0e73095782d74089a054b1dcc8664c158a0bdf025f83d7c54b2054d059f4a9660c0216db07df8c1640b7e0bef079f82c7c1fca1a32982cc100415ba065902ac82d640bde1bb29dcccb7044d512b99996888b44793210270cc983fc41fda04290f4983b1c0b8e0f070543810dc154e0457059b83fdc099a105a9e4cc3ffc5fa23aa911748a8647c320f7507aa83afc4a3205f102148171c150e0aa707398a06455d2064b0779494661ce633f1105483bcc0a3a2ca89f0cc2e5c73e2058702f882f1c08512a1982eb82f5c1e0e058705838189c178e1ec702144a0661ce63de905798cfc40be2042905e38161c204e1527030e82cfa7bd30e7307ff83bcc415205f102148171c178e0a8702c382a9c17ae0ebf1574c4ebc0a3a12229174c39cc15460fc907638171c178e0fc7078382a1c0b0e0f87021b83cdc0c1e0aa705cb82f5c14ee056707ba83d54204e13af02268d1a474d20ef31054814746f513a69873982bcc16961527025683fb41e99346987398194c0c960ef302f98147416ba0a9d19d44dea60be20be902a881144169933a9876e83d7c0b7e0fbf1c5483b74157a053302ea82fbc098a0f230fb7829ca4d530ff1082d4eaa6151e15470783815241d8e0fc89654c18040a92052d17484e2a61d7a0603078183de24153060107398f9241f920ec702e382f1c1f8e0f0705438161c1f0e0b0705b382b9c17ce049705ab817dc151e0aa707d38105c08ae0ed7059b8113c098e0bd702b3815041de60fff075f818041dba0aa3028e84ebc7d920be907f88d0c417ea0f61075e816c43c122bf105a64fb260c020529076e82a8c1ed22949077c8ad2468620bf507b082b841d7a04a302a2814d439ce0fc5024983c2c09fa0fa495a4c952438b60a93021683c2c151a05f492a4c78241e26042c94a4c2a8c16a2065105a64f9260c020529073983ffc0a920b4902a08551c160e048707438461c1de60f0705438161c0be60f47076382e9c08ce0ad7023b82fdc1f1e0a9707ab810a40a6a0bf1057483da47e120ebe9744c29cc511204b307bd82bec08560b2b02fd8c024177604f302c583e8a51130a7307a98531c09e53f0985ae86f44153a044d02df83d7c1f7e0bdf02b782b141dba3e09075e83e4c167e12710c2d4f8260b7a1e0915f88c8246ba20f8502d84c8261dba3009021583aec08c60f430af583bf40af13009856e829cc0c7605fb025e813cc1f86153e95f8c170c3a4533f1876e839cc7b62064b075e816f443e139f1830083a5c23820b9690f8c39cc7ee20fc9076382f1c1e0e0587021b83cdc172e0a7707ba82d2c095a0f4d081383fb416b93f718300814a415ba0fff02a482d240a820b0708c383c1c59620ec7074b811dc0c5a042907ba82fc415d2043505ae83fbc0bfe0bff05778177c0a7e057f054f8157c098a0fe507f183c8c0c9a1b3b07d1812cc1d760ad309b84f6c60c02052907ff83f4c76622cb105fa81504160e0f070763811dc08520fc90574818b416ba0ebe9658c18041ce63431078383b1c1d2e0fc907ba815241696263102a04ecc60c020e7307f88461c08520541076382f1c0a920bf507838161c1e6e0b970c1883ab24c63048705c38461c150e0f87025b814dc2b853431830082c1c086e0f3702a083d340a920aac97e8c2ddc09ee0af707838161c0c8e0ec705938111c284d35d1830082a8c169a05d707eb83c1c1f0e0b07075b839dc0a821b1b05ae4cb46438222d188138180448a2064102f8810a41d8e05c705e383c1c150e058705a382a3c154e04c705cb82f5c1eea13af1928814a41ce60af3021a8549c1dd2061d152882cc40b612a51855182d3264a30e7307798147417d211430ce1491461ce6356113c882bcc5f4205d30c5782fc4404127919170888441ce629910aa082d240b0e0bb7053b8163c2c4529919a888ec440a3a3a909f48c3a74331d2e9182a082d7426a20b069d48ce2440a921d5102c18db8416ba0f8707db819727123060102a082c1c088e0f0703238119c161e3ea09d88c39cc56420ef307f882a3c300e04289a88c39cc17e2042907638171c1e0e0a8705f382a3c082e0425077982c4c0b4922118300839cc1f920ec705e38109c1e0e0587032382c1c086e0f37075b82a3c14ee048f02a083bcc0a3a0b5d032e82f4c7dc20bb3028983d327dc30bd305fa82ab26dc3060105c38159c0a820fb907bc48b861dba0ebd109082ddc1eee04f7057b814741e0e0a8702c38191c1d8e047702db82c9c088e04290ac783f226ac30edd055e8be8442420613028e8d984329e0bb29b30cb2842b220f0b0c1183e3c089e064f078382a1c0b0e) (ReplayFast.packedGroup 6 0x3f65027c4aa760aea2f64994ec15d42c020a8f02c782e3c1e0e058703238d852613b21ed07a5815d42c020a8f02c782e3c1e0e0587032383b1c1d0e04a703268f872723b0401189a81104521a27749f0ec3efc1f9e05bf05628bfb41cde0b5f1a0e812bc0c2a34ac9a0ec442c08523aa9108a8e854735a0e71159c4bfb669da0ee107ef8c2b416de0aaf1d54847dc422a3a1507cf82c7c1e7e05e5176a487b6445a0f4907df819341fbe0b6f02df82b141f9e306d1676c3d7c69db3e6d12f28e3b608020add055883b4417a2329514b6810ac1d760fa30e4d8108c080e04bd0555890540bd6286c94b6c10041f960aeb14364f9b608020acb0e618ea840bf60407021582aac0b5605eb055883b4417a2286d99c68110260db0ee1023c83d7c162a35ad13d6c100428c62d5507e8899547f2a0aa117ca4d6b61e66281492d6c955417dd39ad85f283f94173e1981030f4fab61f96052b025586bec08560b2b055583aec1ff60f3b1dca4d2b6745a055b196a8b4b2515b0b4107fc4c2b6341220ad87e5814ac09561f7b021582cac15560ebb07fd83cec39352d2d82ad83d6c09b6042b059583cac1f960f6b023583b24439a05c89d16c18a414e604950d09488b6559a0629053983c54092a0bcf025783b141d96061502da8156c1eb604db021582cac1e560fcb07b5811ac34123fa502e481934439b0401075882ac41e8217cc9366c18040b8236b49566c10040c522f4d0238829c4165e0f2f02e78d5941d8a0615127a813225e9b274d030a82aba4e9b0add05398e9340cc60563075783b14429a1a0907e5810ac1ef60ab290a6c193450ea042b0559891d415f53a4d82df82abc771a0ec50d0483f2c0a5604ab021582cac15560ebb07fd83cec3986064d1b2a4ee36158a2d8d1a864ce360c520ea9032687e825b1b0401031483b2c23fa24f502e483b2415820f4102b88d3d408560aeb058d818ec1d520af9020c83cc417560fab0535818ac16560aab054d839ec15f6047b02d983acc28561d2b097c4d436521a0ecb16da89032521b0401031d82cec1e762235021582cac155605ab05b583bac09560ec9100681102481b0401125a8110449ea37f49006c18a41612327507544dfd60b920ec9058482a24486a277514fa810ac0b560e6b193a83bc253eb0629053982bac0cb60ea905348c9d41f56046b059583cac15f604db0f854d3d60c9a2874927ac2dac09d6186b021582aac1df605b30ed5854aa4eeb0add1eba813ac30d60aab129a4f5d60c520add02e483b241ee20b09075482bac08560f7b0a4283acc097a0bfd08944c9d6080206290234815c42f9a0f30923ac2cac1f562d14943ac10040c5205ab05b583ac4156205c90764811a41e8205a1020c872425b6b064d07e8873c4156139b582028f0d417b131b5877983af4163a0f130fc14dad617820fa4935ac180408c2066105724cad614e605b307598e19415c63244925ac82d415ba04ab0fec86d8a416b0add07e5812ac08560aab075d83dec1e760eb302d9850ac177a1998929ac3bec28113935875c8175416c93135857885414446a0add02d98178c15c604bd08f587fe2446b13fd031d4f0d608020505026081012486b0a7312ea8fc540b661acb0771813cc3cd60ffb0203810ac16560aab05b5814ac0bd62a1492eac3dec1df6042b055583f2c09d61fea976ac664c367605b305718178c375d32d5821583f2c34113cd59d9c82eb408c61d07075983dec0856063b02fd8ee525eab062905588418415a20ea9194a87e843836109496aac16ac522a1cf092aac10047c2a0fd107508815242ab1ee309d18706c39e136559dca8118a4cab06290c288758c09620f910754813547aca0e9b02cd810ac0c5620e4902acbe547f2b0b9102584be56080204410c7181842772b0a73081c82b741f46046307e185d8a6b2b0b3b079d82cac15560eeb02558da527d2b0eb105588da560802062907c882e442bc532958200818a416760f3b059582aac1dd604ab075487e8408813f15831d82cec1e76042b059582aac16d60eeb02558a8525a2b0eb1055883e44172217e2948ac10ac0c761c1a908ac14544ec93e1587e883c8c1719361587638129c742b056d12724a8561d9205c90200818a416e204f1096c49056754204c30d7d4a056547233a4980ac10040c52058105c083c4409220aa905628db9267cb042b059583aec167612e307d1497960b560a6b021582aac0c7605fb023d84a6a6dcb04b102d5829ac08560aab031d817ec08f61cc3094d4939656ca04289c72c118c1f460ac30a08483961d761e909fb2cbe941ef12f659d54858026ecb05231f4849d9608521d3702944ad960a52131b07f882ea27acb0f2307e882e126acb0eb51e32495960a520e730593829dc0b1e1bd107ae82fb41fda24649d32c29cc0ae60ec30da98168a78cb1cc302fd86be4203524658be882ea270cb0add0759816cc09a617829fd2c68241d912fa5830083b74177205b9093383af2674b064d07658f9141ebe056f05ef82b140c02052917a28a09417520627029382c9c1e4e04a7078382a1c0b0e0f87032383b1c1d2e05d7023b83b9c0b6e0e87027382e3c08520fc91862818241f7e0541079082cfc608a05ed05ae8137472720f75074a858ec0c520fcf02a782fbc1e460fd1146c82ca434a52825898d8161c14ee0b3f030083b741ce605ed10628b4e4379e186f05ae83f240aaa050b07ce83b1c0b8e0fc7078382a1c1f0e043705bb83e9c166e05670266817346c720521077a8516a618b10a103004831630de04550de74bd160a520fe505f2869bc163e0f9f02c382c9c172e0ba905ea83dd408aa186f02f682cfa7c8b0fcf07df8a3e40ade0ac511224a9160b1210c29922c2d4c2609224587af89e1433260bdf025f816fc3a0e1b069822c153427621f3b0aa1871c4264d2785830083b741ce62fd11d548e4142762164b09e58161c178e0667021483f24169205490f63815040c4e0409031083c1c08ee04dd07ae82e741de605f30585810741eea0e7f07aa810fc163e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x64d12418706c0c760f3b021582aac0b5604ab0d048ed726b470bdf02df83efc7d46047907658f8f27d470fcf02a782abc177e042f05b783f7c08fe04df05a783d7c08b20ec51f118dc8c7e06064d13d68d3b26e472d23159183b9469052b239ffe816b4162a335d140a4b48e089a2b5d077082c54502a202302d68fff27c47057505ba858040b1e058707438d08c7ffa05ad08858a67268470be507f28442c1f3e377d058f4808e082a0be507f283e7c163e0abf07658153c58860fb5053a8718408b21eb503138149c164e04a7078382a1c0b0e0647023383e3c162e0e87027b82e3c1f9e0fbf02df815bc17be0aaf030a82cfc490604830e0d8bc0c1e7e3a9d031d82cec1dc2042b05958a1d40b560eeb1f4e8bd5471060bef1c9a8f80c1d720aa505bc4b10e0b7e056f07e783efc17be318302d689e0c72062f5d055749e0e3836063b059d83cec08560b2b0555816ac1dd604ab18ae8f8f263073c830e0d818ec1e76042b0555812ac7c7a06150d048a1d279072903030a8d20e6bfa0aae9241cc2b469d93883876e839cc0c66043318da4fc0e0c9a339c9781c11b43836063b079d810ac15560b6b0255868240b920af114864e40e0c9a2e9c9481cc00c085e0bdf13014f80e0c0226b51366815024c07054f02b78100449ea24b5184e8fe943412391d0de58f7f4097d300394ae82f7c7ffb042f02b78c274155e0e6d0a81812fc0c9a3cd49efec3a245b1a04409afec3f3c0a9e0bdf11de8bbf41dc2064d10aa4bbf6502a05ad07368540c097e20fd195a83dec085605fb0283829cc1e463a651cee483f61e6a04b503268f1f26efb0edd074382f1c0cce0f17027b84e0c7cfa3a9d0324816e40c061df10cfc82f227cfb0edd07438199c09ee13831d4e83af40b7215809e3ec86741d76042b056d8176c0bf60a731cce83c8c09e60ae3020685a3c0b3a043107c648ef608020a7303268fab4427a281507368540c097e3cd5079a812d4733a3d3d023183aec0b76042b031582fac163605fb054d8181c15f204f302828f0d415c612d1022085a3c2fc62a449e9ec2b7414e60ec30561813cc0bf633e507fd484f61dc234ec9f1ec3a0c17be0fcf02a783efc0b7e0f5f05628706c0c76053b059d83cec0856062b059582aac0b560feb024d8156c17b60eeb078d83b6c1ff604ab03268877273bb04f305a982b54573921dd820688374090a0af902008857460ba04b507f282e446b2a39b5022082ac41d460ea10ac34837617de25ad10aa4bd76502a0ee107628b3b276bb3d9d05584ad761f9e2cec99aec442c1d0e13cb02c38163c2c0225650cc94a5760c9a359c98aec68247d29215d8200818a414e6305d1aca83e4417220ab10754811041d420b8d02c68148c0a321ce2982ec10045d4204b1075881654094228ad17ca4ae761d3a0b8a99cecd3b4415a18129ecec2f441da232949acec2b3c1d9e30149ccec2d4c6ec9299d954e8ca743325219d8eb18e3927d3b0fad025f4ba764bca20ad0d048e3b2753b) (ReplayFast.packedGroup 0 0xade1027055f83ccc1d8a0ecb1ad182f7c0b7e054f07e783efc1ebe))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 72, 76, 79, 90, 113, 121, 169, 193, 200, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h72, h76, h79, h90, h113, h121, h169, h193, h200, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b100 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
