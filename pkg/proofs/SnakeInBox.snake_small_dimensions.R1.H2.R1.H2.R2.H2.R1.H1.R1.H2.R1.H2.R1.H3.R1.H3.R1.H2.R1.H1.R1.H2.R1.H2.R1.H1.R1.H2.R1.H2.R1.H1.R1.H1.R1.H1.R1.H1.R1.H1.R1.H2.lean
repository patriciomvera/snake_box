import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(59,false,false),(54,true,true),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(59,false,false),(54,true,true),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
  (∀ z ∈ ([(12,false,true),(59,true,true),(59,false,false),(54,true,true),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(59,true,true),(59,false,false),(54,true,true),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
  (∀ z ∈ ([(41,false,true),(12,false,true),(59,true,true),(59,false,false),(54,true,true),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(41,false,false),(12,false,true),(59,true,true),(59,false,false),(54,true,true),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43432789794823) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 48929945329673)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 103915460010125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 34638307680279) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288604825) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933166964745) (leaf 48933166948361))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 119311039013063) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688525)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306960662733))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232238784583) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 61028197556239) (leaf 61028197523471))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 118211661586583))) (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 123710025179345) (.fork (leaf 141302345490641) (leaf 123709890961617)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 141302345474257) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 128108608430249)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 62129722499121)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300533) (.fork (leaf 112434676543674628493180980) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 66528440393833))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528305946681)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4456913))) (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4456935) (leaf 4473319)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 37850546188) (leaf 38119047188))) (.fork (leaf 38253281302) (.fork (leaf 38521847846) (leaf 38924746820)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39730249820) (leaf 40401535092))) (.fork (leaf 5046837) (.fork (leaf 5128809) (leaf 5210681))))) (.fork (.fork (.fork (leaf 5210739) (.fork (leaf 42820592185) (leaf 5292603))) (.fork (leaf 43491762747) (.fork (leaf 43625996859) (leaf 5374599)))) (.fork (.fork (leaf 5390985) (.fork (leaf 5407371) (leaf 44834103871))) (.fork (leaf 44968337983) (.fork (leaf 45102572095) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 5571231) (.fork (leaf 5587617) (leaf 5636775))) (.fork (leaf 5653161) (.fork (leaf 5669547) (leaf 46981849669)))) (.fork (.fork (leaf 5735091) (.fork (leaf 47116083781) (leaf 5751477))) (.fork (leaf 47787254343) (.fork (leaf 47921488455) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5931723) (.fork (leaf 5997267) (leaf 6013653))) (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 6161127)))) (.fork (.fork (leaf 6177513) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6587163) (leaf 6595163)) (.fork (leaf 97) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 139035177109791426989293708) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 135804653068439) (.fork (leaf 142662397276985583665217688) (leaf 143871470688569400049107100))) (.fork (leaf 135805190037703) (.fork (leaf 151124878140404171691163828) (leaf 139105067180221)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4489693) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 116558433779736) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 116559910174766) (leaf 116560312827956))) (.fork (leaf 116560447045686) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 116561655005256))) (.fork (leaf 116561923440716) (.fork (leaf 117661971955796) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 39034206347267) (leaf 42333143932933))) (.fork (leaf 48929945346057) (.fork (leaf 51131384569883) (leaf 18144022454295)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 1499191) (leaf 56629748359175))) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 57730333745161))))) (.fork (.fork (.fork (leaf 48934106505241) (.fork (leaf 103972048137830297584173080) (leaf 69825364353055))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4505991) (.fork (leaf 4522455) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 136349643374616) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 136351119769646) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 136352864600136))) (.fork (leaf 136353133035596) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 3 (by decide))⟩⟩, ⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scIncC 3 1 (by decide)), (sz.scStep1C 4 (by decide))⟩⟩, ⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scIncC 6 3 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 7 3 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 8 3 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x878107a003d0fee07ee81f761bdc0bdd01ee8777037740bbb86770277403ba1edc0edd036ec35b815ba02dd0e6e066ef026e0c6e8237401b83eba0f5d81d706d7416ba035c1d5dc1ab80aba195d04ae00ae879760e5c065d0d2e829700977c38b818ba045d0c2e042e801761f9c0f9d03ce86e702e74073b8767036740b3a199c099d00cec3d381d3a069d0d4e054ef014e0e4e832740938313a089d802707c741e3a071c1b1dc1638063a1d1d068e028e86476091c011d0f0e838701877e1a1c0a1d010e870703074083b040e000e87fb41fd80fda1bedc17d807da1ded06f602f6867b609ec01ed0f7683bb01bb786bb02bb405da1cec0ced0276c31d811da00ed0fb607b6e076c1b6d05b680db075b41adb02b60cb6825b402d83cdbe0e6c066d0d36829b009b438db06360236861b410d800db87eb03eb40f5a1bac0bad01d6c3b581b5a05ad0cd604d6f00d60f5683ab40d58355a0aad80ab072b4195a04ac18adc1158015a1f2d0796039686cb60b2c032d0e96834b014b7f0c960496804b43c581c5a062d868b028b4045a1c2c0c2d0216e082c002d0fe683f301f34379b05e601e6877341b980b9bc3398139a01cd0f66076681b361acc0acd016687330333702660c668233401983e9a0f4d81d306d34169a034c1d4df06a602a6865341298029a1e4d839301934349a0a4c024dc3898189a044d0c260426801361f8c0f8d03c686e302e3780e3076341b1a058c198d04c6c03183d1a0e8d03460d46e0a8c028d0e46832301234311b0446004687c341e180e1bf0d86058680c343a181a1a050d864302434021a1e0c0e0d0306e1a0c0a0d0106870303034081b0406000687fd41fe80febc37e817ea03f50efa06fa817d619f409f500fa87bd03bd7037a0d7a82bd405e839ea0cf5813d063d411ea00f41f75f07ba03ba86dd416e806ea1d75835d015d432ea09740175c3ce81cea06750d3a053a809d61c740c75023a861d021d7801d07ed41f6a07b41bb505dac07683b6a0db502da0cdae09b401b50f5a83ad01ad4356b055a015a872d41968096bfc3168116a00b50f9a079a81cd61b340b35019a874d034d40a6b864d024d4026a1e340e35031ac3468146a02350e1a061af021a041a800d43fa81faa07d586f502f5407aa1dd40dd5c0ba833aa09d500ea0f6a83b5606d41ad5056a80b507357c19a809aa18d5046a006a87d560f5407550daa82d500d543aab83550155432aa095401550f2ac1ca80caa1a55052a012af0e2a062a8115430a810aa005587e503e540f2a1b940b95c07283b2a0d9502ca0cca8265601941e95074a81a506a57e0a9402950e4a832501254312b044a004a87c541e280e2a1b15c1628062a1d15068a028a86456091401150f0a838501857868502854042a1c140c15020ac1028002a1fe507f203f2e1be40be501f28779037940bcb0cf204f2807943dc81dcbe06e41ae5057280b90739419cb02720c728239401c83ecb83d901d9436ca0b6403650eb2c1ac80aca196504b200b2f0f3207328199434c814ca026587190319408ca18640865c00c83f4a0fa503d20dd282e9603a41da506d2816906697f04d200d287a941d480d4a1aa582a900a94394a0ca404a50c52e08a400a50f9283c901c94364b05920192874941a480a4bc3248124a01250f120712818961a240a25011287090309702120412800943f881f8a07c586f102f14078a1dc40dc5f02e20ce28271403883d8a0ec581b106b14158a02c41cc5c1988098a18c50462006287d160f4407450da282d100d178751035140a8a1944094500a2c3c881c8a06450d220522e02441c450622811106114108b00220fc283e140f08370bf05c201c2876141b080b0a19858261006143d0a0e8406850d42e0a8402850e42832101214310b0442004287c141e080e0bc3608160a03050e8206828141619040905008287810381703020d02828140408380a0c05810102014000a1ff80ff9f03fc0dfc82fe407f03bf20df9817e067e413f201f81ef9c1df00df21af9057c017c873e60cf804f90c7c823e003e787de03de40ef21b780b7901bcc3af01af205790cbc04bce01781e79073c819e069e414f3013c0e3c831e408f030f3fe087800790fdc83ee01ee4377305dc01dc876e41b700b7219b9c137003721eb9075c035c86ae60ab802b90e5c832e012e7862e022e401721f380f39039cc3670167203390e9c069ce05381939049c804e078e41c73031c0d1c828e404703873e0c380439041c800e07f641fb303ec0dec82f6407b03bb20dd9c0bb033b209d900ec0f6c83b6606d81ad9056c80b60736783360136431b208d800d90facc1eb00eb21b5905ac01ace1d580d5902ac86560256402b30f2c072c8196434b014b3f012c0e2c8316408b030b20859801607e641f3207981b9905cce03981d9906cc816606664133300cc0f4c83a640d303533c153005321c99064c024c86266089800990f8c83c601c670d8c058c80c643a301a32051986460246402321e180e19f030c0d0c82864043038320c1981060206400321fe80fe9c0fd037d20be901f40ef4837a605e819e904f4807a07ba783ba01ba435d20ae802e90e74c19d009d218e904740074e1f680f6903b486da02da406d30eb406b4815a432d012d3f805a079a41cd206681a690534c04d038d20c6902340c34821a700340fd483ea40f5037520ba980ea076a41b5205a819a9e09a801a90f5483aa01aa4355305540154872a419500953862a022a401521f280f290394c3650165203290e940694f814a064a4125201281e290714c0c5034520a2901140e14e0c2804290414800a07f241f9303e40de482f2407903b93c1b900b9219c904e400e487b260ec806c90d6482b200b270e640664813243190119200c987d203d240e921b480b49f80d2075241a920548194904a4c02903c920e4903240d248292701240e2483124089030920849801207e241f1207881b89e0b8803890ec4836201624331304c400c487a241d100d1386a202a2405121c880c890244c3110111200890f840784f81c206c24161203081d090684c0a103212090900840f04e0e0806090d048282008243813060402048202400103fe3c1fe00fe21bf105f801f8877c60df005f10cf8827c007c70f78077881bc435e015e202f1873c033c409e218f008f1fe00f01f7107b881dc06dc416e301b80eb8835c40ae032e20971c02e03ce20e7103380d38829c602701c710638811c061c7821c001c43f620fb007b10dd8c176007621db106d802d8e19b009b100d887ac03ac40d630d58055880ac439601963e04b018b10458802c07cc41e6303980d9882cc406603a63834c014c43262093001310f18c1c600c621a3105180118f0e180618810c4106000621fd183f401f4437a20bd003d1c3ba01ba205d10ce804e8807461ed00ed1036886b402b47e02d01cd1066881340634411a300680fa883d440ea036a20b51c06a03aa20d5102a80ca88254601501e51072881940694782940094438a20c5004510c28c10a000a21f9107c803c8e1b900b9101c88764036440b230cc804c8806443d201d23e06901a91054880a407244192302480c488224401203e2383c401c4436220b1003110e88c1a200a22191104880088f0f08070881844342014220211870403044082208100011c3fc01fc207e10df005f080f861de00de102f0867802787f00f00f7083b840dc035c20ae180b80738419c204e018e10470e00e01f6107b081d806d8416c301b00eb0835840ac032c3c12c002c21e6107300330869860a6002610e308318011870c300430801843f401f4207a186e802e8407421da00da1f02d00cd08268403403d420ea181a806a84154202a01ca1c1940094218a10450005087c860f2007210d9082c800c878748034840a42192009210090c3c401c4206210d100510e02201c21061081080208400430fe007e081f0437801783f01e00ee0837040b80338209c1807007b041d8206c01ac10560e02c01cc10660813006304118300600fa083d040e803683c168006821d4106a002a086506094001410f208390019070d200520809043880188204418210001043f020f800781f0dc005c080e043b001b02058186600260403021e800e81c0d0035020a8101400e4083206048018810440802007c0783c001c0436020b0003010e80c1a000a02190104800080e1e000e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb650f494e9263dda1e929524c2ccc2e9532498600876c417620c490502891263f3616eb044d82ac2609309490a7487da43d912f898b1288a826f130b9b047587aea771330c10b244ae2619321fd899c4c2d2c2f961f6d0ffa4b62652221e3c9ac4c73b43c5125898b028d0c2731334e10ee14a626117229110f01878f27d131fad0bea85dd26d1309eb05c349a262dda39e09d44c30043b8e17c7047585bac2e360aeb05588e2262ca21d409444c580c3c793089850e878a241131e290f498256c3bd608269384c23ac3b8d3b098f8282b8a561317210f404cc261002179d0b7182c042e021d030bce823747f220c2b051585e243c6615330b7882bc42f560bab0aa18d2c2581316e3057185eac3f561e330a99859ac16d608530ff14dfc61002179d0b7187a043a063d9091f8c26343ddd3df18e788b3c25be316e30b35884824be3167304d587e2418e208a290f8c275411da30f09778c2414158936f18fb582bac11d616eb04c385f1c76813cf18aa18fb4259e316e30ff187e8c3cd6153305d54c3c6139a32b104838f104698137718571822f43f5615330e954cdc63ffe0b670b2687b9a5ae3097512708770a4ae3153305a54e5c610e617ab112882b8a42e31fff0f3885db4154a08529338c5b8c2a862bc11938cb8843fc5227186158af0278e31e3304554b1c62f560a6b0f19822cc16e61d731038cbe443f113fb18bce82cf43a7a27b185718eec66fc21dc295d8c212c3da933b18476826b47b630c01135085bac15d61d410b2882ac42e360c9b0475827ac3b8e0b8715504aac639d6159a9958c9a84139a3cb18b758741a59630af112584d2c63f461ce29258c5bc43f4538b18f19859ca51632721044d4c2c6100215c10ee083214114537318558856a43e361ceb0ead4ccc63c52179518d08316a5a630b230ff14d4c639ea090c9298ce6843e3539318602855441562171b0f8d823ac39d60c5b0ead8b0c43c5132318b7582baa44631d4305db4f0c63daa0c749618c5bb42b5134318f2287e8a48631d430ad34e0c62c661e331ee84c0c62f3a16e30be18275c15c62b910bd5878cc2c6533d18f40823c43d913dd18bce85eac14fa1ce292e8c5e742dc60a7d05218874639c63ed18ff185eac3c66166a9368c5e743a0616e29568c7a0439e208710f644f3462dc616330e99878cc166617ab04b58738c7ea30b530ff14bd462dc629510f1982dcc2cd62f910ff185e245aa31d730459829ac72a30b530e714a5462dc616730bd585e245ca31ce317c882d4c11e62a518ff1822cc2ad522518b91879c278a30ae30a9e8237268a330910b71491462aa2171b05584a14612a21e289828c79ac3fc520518ae087a027f231e4313484be46129208e90bb487b22772315930ff14ae46100209610fb087a027b23179d0b71858cc3a661f330f1982ccc116617ab04b5824ac712126918bce85b8c2ce61d730f19822cc1856166b05358e24611ba0ae31848c550c41231d230ff14fc4613320ba49788c7e742b7a33109388c200414c21d610f404cc46177a15529188c54e411f22d118b5c832e26a230b9905d2494463b060b99053c4a4463f3a08b90fbe854e27c230c2b046e4b8462a6a1e749b08c7e7448221e3d066c854e43e7209990ebe8d046197214f89208c7e74146a1d990e86832f411713fe1846e8bf863c660c2a9bf0c838410d527e18ed18237277c308ed0e7a8543267c317330f0548f863c6617aa9ef0c5eac5bc31e3306454d7863dc61f431d104e7861936246104f582bb47dc30b8705ce4bb862cb61e289b70c31a42e6126e184d085f4275c3089b1570c5bac3f3532e18fce82df43afa1dd29670c7a84196134e18f3a8938615560b3304a54a38611ba16830ee14838616660aaa9fb0cf1043c512f6184f7855442e1d27618f718596c2cf61d870be389a843c521d9d0ab4858742f2a09530f4948586131e15510bcf4b9863ca2095104474998667420ab10b8d8326c11d609eb062d82e1c5d4124618f7185c6c193608eb04f58316c3b8e0b870f1487a4c2c3a1d9c99d0c30042d4229209ed0c5bac11352da18fb287a4a6b430b9d1f108543273431ceb0efd4a6862ba61e9298d0c23ac18f521a18b758761a7d43161d0f494ba863c5209690ece49a863b0e17c71550c8804173932a1847585cea45430c010fce824642d4e0b170abb85bdc3fae0a0504888a6042a7227218b7587f6a7643080104a487a043d921f210fb4858c26a431fa50ae285512724309e11490c20443a8131218baa877d2424315430ff14f8864f821dfa9710c58ac6c430b3304b54988611d609869d10c294c3f052a218b4c83212644309930f49488862f3a16e30e818f702684317f11210c23943ad1382184008d004129130218599874ca404308010b308f9025f8309830ee14df0639d6153a93e0c73ac2b0d3bc18fe987f8a5783179d0b718740c65813dc18bce85b8c16e61f730479878cc166608b30455858ac2ad615430ff18f50465831e43046e48b0612921fff0f3787b22698309e905f4878a2718314e90ec8878c261830b9b0fcd823ac2dd61dc70ec38ed0644021d9c95a0c25242dc60ac90ff14f5063fa60a830ee14d5062c921e4904048a5063ae21d4098a0c2d8411aa09749f20c2d843d012e41840085cd42f9a15210f3a4a90615621e290b8d8f10611d60c5a9620c23743d02092b045987cca50831e330bd58738a40830c010fce87b643efa1d410410822e25703168304fa4ce062c061f3891c0c23ac2dd61f6b0fcd875041012164894c0c5f1c4402348090c0c30043f361fdb154087924104215389540c300415d61f9b0ea087fc42c913481844d8596c3b0e28818558832c441031d9d05ce825a43d521e289380c78cc3a953b01847587daa56031fc5050187f6246030aa504e2824525a030bdb041d823ac13d60c5b042d878a417e216489700c2b643a8136018f14827443a813a018fd282b943c0a0c849100c90043dc53c018598855e410f13401940087a0248030c33051987a4a50031d33059987dcc3d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x236584a485eac58e21e330638889a272cb16e30ff1859ac3cd61e330a998762c2b160965048a4a9963f3a0c5b052d8596c11d61ceb0b7582f6c3e7609bb0b5d8311c2a7209050acc85ae4198a1e3d047e853e27b4b1f9d0fed8311c531125a58fd68a6e2734b08ed0ace4a69618020cb1164c8fa962ba21d409752c5d943ba21795192c832c2554b1dd30f494ca9613461fe29152c949412222b249652c7b8c17361f9b047585bac3eb61dc70b3d875a42f2a161d1d92c56943d252b259118821b476092325845585eac3b86159305714949613922c2511008771c2f8e08eb0b7582e6c15d63c251512c300414221de10ea04f09610da2af89612cfca44849342584558770a484b302511184e0962f8e28259d2489a82604b0c0119628244410da2f850b2482e6c2f361f9b0475873ac2dd61f6b0a9d8226c2b6e09a50f2882cc42f2a0b790ae8821e4558b09990ea04cb163ee234f904888ed12598b1f6b0575823ac2dd60c7b135088316135217949fa2c770c15c61ce305a98ee42768b086d11a24ad163ab615a899a2c26942b6d234597c287b8c3f6e357911c285e54195209a90ed2826943c920b9b0fcd823ac2dd6099b051d85cec3b8e1d87065c87a4c7e0a099d04e98e76416112f85863d859ec11d616eb0fb587e6c55f123858b7185e942aca0c771242879143c660a8b0bd5854cc39c61e6b1fa849a16490a1e33045585eac3b860ae306418548c2aa524858b718322c2cd609451042c568c3fc53f058f71826a43b4a2d4904ce4ec1643721fb71abc88fe42c920b9b04758316c3eb60abb0f5d8271c3c5209050bb28881429ee0a1d1902c77443ad122058b7185734400a0c7705628db642d461d5310e8480162dc617a31fac85eac3c660c8b0b358d7a4128923f9860087dc469f224b90f148316c2cb608eb0b7582e6c15d63d789b7cc5e942aca3139063b4abe6180216490f248d3e412e21d409a7cc7fc46ef124f98fb285e5271f309990a9c4a3e61136165b1764483e63ba21e289fbcc31ec3b523f609bbcc31dc10121dc50a7b87dc43fe230b89ebcc75045af31d710f244d5e6164635b9193c82b8a52f316e30a9a831d42c962e798f19859ac4cf309430ff14e9e615c61e85193cc7eac2a66170a9e3cc3004174209a10b7c491e618020cb10558857443ba23e489fdcc59243c9237b98600832c4156209a105e08750247731e3305854f6e6180226e106584d6e62f8a0b23055282a125373158d0bbb4c6e63ada085290dcc5f143f6d3eb98aa882ac25d730c9b1b4482e724d7316e30be28329415c61ce3048a82c8c3ea61fe2925cc5fc417e214f7185cc31dc7eb217a31ef0875126e731ee30534823942c920b9b0fcd823ac2dd61dc70ec38e4e63d2629398a768267262733f590bd18b1a42f552e39853e823726c7308010bd5821ac18d61e33059985ccc45b12c398400822ac15561eab0f1982ccc1166163305b98252c3f6624d89decc7f8c5c4208dc99ecc5a642b0923d98ff18f50475d12dd98ea0877c417a21d689cecc7d6429f129d9866c878f263b31f71063482d143f3216f89b6cc7e7417e20ac5046282bf42cc522d98b1982dcc1766154b126cc7a04404230490f3a87c842c613f598ee285e8c39c5375991ac8263a4eb332a10b8d4ed662ca20b0d129882ac246b32c99052887c6c6f82167892acc73d41619395993b085bac3f3616490b34829a43b3a17951d2cc5e1c3bd6097a992cc79ec13d60c9a9e2cc5e8c10592c598fce853d460b23859865e878f250b316690ece4c1663f3a17750bbe853d25f330c6b05714de6644021dc70413823ac3bd60b9b0aad8256c3c521d5104b8856a4113a1e4890ccc7dac15d608eb0b7582e6c130e165b0f248f1a417393c998ede85e0a59330a5105584d2663c922ae113504e2663dc60c5b052d823ac39d60c7b04c3821ec2f2a1d9d0ae985392463315391488857625a3317c10a9c4d4663ed60aeb047585bac2e36165b0558879443c5136198f7182bac6de216eb060e8596c2f8e26a11d24878a2483338c904004e066100208e117344c06639c617ab0f198242c191627e98b028251277d30c050f534afa6129216e30492820cc12292de9969487a026bd30c650ff1497a629e208650f224a7a616e61f730f1982ccc1416162b14d487f6275d31643046e4aba612d63dc89974c5e7418fa1d589e74c76cc2f661e330b99859ac3f163dc9048a483a612663f698a998202a5ed316330e9987ccc3c660b330459822ac12d6092b1ee48a3824ad3179d0ed98d4a43c6616831f084f9a667c21fd89734c55843d013669840087a042dc22a698b19878cc1565226985b987b2278d30aa90f144b1a65bc209449a34c242c191616050f224a1a63c520c1d1d24481a615161e449fd4c200414561e2b0495854cc2e6608b305458742c3e661e810b0282bc43c8929a98bce82ff4485121a984a4830ac2c561e330599859cc3ee628a89954c5e5418f61e7b0475827ac52920c9b05584a2a63d922f910e7885e227e5308050adb4bca63c1629c90bc449ca6100a1f0e9d94c74f42cfa08dc9994c5e743ffa1dfd046e4b4a619a21ec89a94c76cc3f661e330459859ac3d5638289f14c30043f3a09190a8c854e2745316d10b184a8a63dda2c289914cc08412d522299e3882dca785316eb06234b0a62a3a099c9a14c93244d41242984018237270533dc90ee14a0a62dd617c69814c28142f2920298e9987a027f933a490ad44bf263dc61e2904b4858742e621e93057687d427b9316e30be98ef026b931fed04344972611d60bda9ce4c23c43d0129c98b99855ca63931f59047c48726166a1e809f64c5d0c29f12ec98f1487744196126c9848187ce275933689064d4ab26156225310a8648b262a3a159c9e64c25442a192cc994c085dd4499316eb0e7d4e3262ec21e611bf88e0c43d013f49863d879ec12f608eb04f5877ac18b60c9b0bc38a2025a930c1d0f494d5263c92254995708a60272931deb05234a52618021f6b062d8f9263a820c510f144d9262f2a) (ReplayFast.packedGroup 6 0x2cfd04f18cbf4125e0ccf1876878cc2c660b730b79830ac5f222efd0fd5821ac14d615330599822cc2e16178b0eb98e00c190a09150638879943d91380384a485e7439ca0ca50f648aff474f227fd8b918eff6148608dc95fec20042dc60a710f40823c42f1209210469821a253fb1e81047885e2412420868977ec5e7415c61ce30b9187a8c11b932fd86328568c50822484967ec5e742dc6227d0f19858cc1856166b0ff18d5e4199e1ecf107685a9475d2080104a48748c15060ae31bb88b0243f563fb10f7a82ca42a662c7106258ae4419820ad4913ec5e742dc6167305858762c115609ab0bd582b8c39c61523125e8748c6af20b9310868333c3d9e1e8d1ee88fd6411ba0bcf0b15826b416661f7317c882454148a1d890ac6826343f6215cf10f88773a497b09490b7187f8c3cd6096b0ab5854cc166608b30545874cc2a16162b04798be44507a325d0f64898f4199e3a5d0652831c474020914931ecf0f4122a3ccd0ea189f74171d3c3d8fd2829144fba1d89063882e3a507b179d05bb821dc14ee2fdd8b9182e8c11b927dd8400825242f3a325d0f64824a474ba3f5905d188374122a0a450ec485e243e820c7106308228c179e09cf0f67854f43d021dc30f1087a346762098d0ee7483761292179d1e66874a4139e1ecf0fc48237418c22b910a9e8573c3b861fad0b268d204131a16eb0ee782bac73c23a549d2ece594194a0cce992ec5e744bd2092f066785c8c7ba208dc9c2ec20041292179d0b71830642c321e1904538245c3aee15f70b2e855744eda0929174e8309418ee1fb710768d5e44bd92e9d98aa888c4668a1f9d0b7189fb42f2a0c7b0b3d823ac2dd60abb0f5d87e1c3fb60905190e87f8c61da1e3305b9883b45f220c770fac8bab4118a16a30fb88738c14d608b30eb985e2418c2153913b287ce2643b09490b35879ac2ad61e330a99822cc2f560a8b04798738c3d9216a31f3a49fb6129216e30ab28cbb443da0c769ef6c56a416620b711f52497b63c6617ab0e718568c43db1fe30f35855ac2a6608b30545823cc6ed932ed9c76855943c660c770bd5893b62b461ce29c76cf9545be20bb69876cfc342dc520ed84a482dcc1916376d92f487b224edb302d0afc85b943bca0bb70adb8a4b462aa1f9d0b718beb43c66166b12428f9543fc60c770ea987d64535a16eb057587f6c188e3fad0a9c87ce45d5a15991db24feb672420c0097d6c2c2c2f561ce30b5189ab43aa615a3063b87d642aca29ad0b758bab2535b1ee30b3d85f1c764a17949756c5aec2b7626749356c25242dc61fe31746879ac2ad60c610a99822cc151608f30fdb8321418e208890f64879143b520c770f1487d642aca0c5b1532823ac18f617949496c5b8c184a0c770fdb8d5e4490a1e33058585eac190a1ce30ad187f8c5d1a1e6b0444854cc40d1302d8b718b13462aa2ecd05f287394639a1e3315a687f8c2ad60c250459831dc3f6e08f31e664c7362dc6166b1ba687f8a5d9b2d4d0b7187f8c569a1e331da6831947a993ccd84a487394194a24850f64878cc29e216730bd58ec243b11374d95a6878cc769b24851ea64ad362f561ce30ad18f536184a0c7696a6c25242cd61e6b0ab5878cc2a6608b3058582a2c11e60c25063b87edc4bd2224d8642831c43d912c4d9c26888c2689b1e93047285e52709b097918868d15418c2315517468bc34114a3d8d0e718268c135a14f69ec6c25242f562c710f19874a416e63e550f648fde42f292e8d8b7187f8c2cd61e6b0ab5878cc2a6608b30b3985eac151608f305718738c5f223af49f86c5eac72a12f0d8b718a4345f222f750f19859ac3fc63f75048a85e2c4a1b0b3304358e542521b24f50b714c43662aa260c9086c8c942dc53e0d8b7185e4c172627b09306c252469ea08a51a06878cc16e63e551efa4d036129216e30bd58738c16a61fe30f35855ac2a6608b3054582eac11e631f51efac5e5418f608eb062d878a43b5236f498fac25246df21fa312f48dbd63d920ca50fdb4ebd6129225f10bc487b244bd23df0967ac55946ce934f59cba8f8d249eb0b730479878cc116617ab143a4fdd619a616e297bac25242dc616730ec585eac2f1209150e7185ea4148a0b531cb24e5d62a2a3a7494bac2be411f21cfd0ba14f9d64bd22c55063b4d9d63eb2267584828331274eb16e30fdb881d45f221769152a823cc46ca08b3143ac738c2ad63f50903ac25242dc615b70ad28e2d43c66167305858762c190a091506388334c3fc61e6b0ab5854cc11660a8b047987b243b5225e90bd4878a418ee17890fac8318454c938b584a485b8c3dc60b730b3587f8c3aa61e930413877ac12b61e290ed487b2418e20c850b85854cc17161fab135c4f8d62dc61fb7191a878cc2f562e51166a4c8d62dc60b730b3587f8c3aa621550600825243dc60c7b053d825ec11d61ceb0ef58316c140e1dc70b4d8541c2f0e1e290f49876a429da1ec904ce831c4143a3a790aa68548c159a08cd061085dc259ab09490b7182c2c3b1617ab06428245439c60c710bd287d4c2f2a1fe3063d855ac11d608b3062d823cc3c521da90f644c5566af21fb690aac5e547cab17a50ab28921418ed26558a7682e7274ab3ae506004a9565f22168905b988ee419092c558fac8331268ab25a51ff287c74446209791f0a8825411d60c5b055d87aec3f0e1dc70f14876a4632a17950b3d85bac3fb622e498cac5b8c3dc608a50adb856943f6e1e931abc826b43aa614f70ff1880142ad639650459823cc5f2120958b8d82f6c18f617950adb87edc6af209ad0a7b8801418ee1f590a9c8a99417721e290ee882cc27c2b1ee30bd2854542eca1f650ab2878a418ee0c5b04ad823ac3bd60c27041387a4c132626849ff2c3004446228f90b7582bac3fb616bb0add8311c45ca17650f148316c11d6171b065882ac42ba21f79168c8750275cb0cb1055885744711122e58fce87edc120a357904d6853dc400a0c770fac854e43e720cc513b2c7af476cb0b7d0f1e4ad964772166a99b2c236411f1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9150bb082e4c3d0227db991487f8a77b7179d0b71830ac2cd62c229eedc7a042ec22b009aedce16c174e366b064b820bc2f3a3cdb17c882dcc3c6617ab0e71855f445b715a317114f36e2f3a3d5b0abe859142b461d43040085b8c56d61d230ff18bd443cd61d210a998202c3ab13d5b8bce8738c2f561fab0435878cc2a660b330b35856ac2f16325b0fd2879f45035325b8b718245417261fe31dd58d1441145385b859185c8c4da2202b198d8e66c4ba208010bce823741456153304058556416b21d2119844e66e1002179d05f28ec6c61361e330bd58738c2afa08dd0515858ac2a660b33040587dcc16b2150117c84c26e10020b730ff98be442a02227104ac4ec6e10023e1b04a44cc6e2f3a16e3167987f8c2b461ce30bd5878cc185625d1046e4f86e3d6215b106424d86e122a1f050ec44e86e2f3a16e30afc877e4142a16e50ef288f2c3a062bea940dc20042f560a6b0f19822cc3fe61d7316158756257d7080104a485e742dc63e6b05918748c3b260ba71b358adac39c617ab0fd5829ac3c6615330459858cc16e6090b0645830ac39e61d730b02823742a8a1e590a7887a0442e61ec895b5c20042f3a157d0b228237418560a2b0f19854cc2ce6080b1bd54f9ae7556266b1b35c3094199d266b840085e742dc63bab0ff1859ac3cd61e330a99859cc2f56080b0e71855f42c8a37ab8eac874842f113bab8bce8568c39c617ab0fd5878cc2a661ff304858322c2b5616050aa282bc43ab2085d04514eaae2dc62f2b0ff18fcac2b461ce30535822cc3ae62d2b0bc285c143b113f2b929585e725e57179d0f358b3cc2a662e2b04058738c2afa15589695c5e744856252b97158738c5dfa157d05158fda42ab12e2b840085eac14d61e33045987fcc3ae609591615c7484114217889215c5e742b461ce30f3e8e60a405716e3058585c2c3c6615330615859ac3f56277291e5c200412921eb104d8856c43b121e73064b854cc2e160c849765c200412923d4b0540856c419ae2b4b064b830942d2e32fd16798ad02519716e305058782c3c6617330615859ac18d6277295a5cd5e4192d334b9d3c8325a469717231d3c4f52e100209491b39832043e22089106488579c2c02150105a487d246ee60ba70bce85b8c3ffe337315b98b3cc79e609e31abc82c8c154a0ae30bd587eac10d60c6b0535878cc2a660b330b99822cc19160a4b046587f2c18560c730b858312c169617cb05b582ecc2f160aab0f598552c3ae61585140585b94561617a305d182074741608dc9585c5e743ffe0b450f7882224103a3a0b046e85b0c42e2098d0bce877d42cfa1e750b6a4e82e2f3a085d05418ddc4581221710baa87bd4196a168c9405c9fcc15063d411bb88b0243dea217093f9c5e7411ba0ba31979824543b0a178910f98770c42e20b8d0bc685b8243e7179d0f4187b541586167d0518831d42dc132f38f7287c2416893cf3933c85b8a59e7179d0b35825ac3c660b330bd5858ac15c62fdd0e714ddce184a1fa693b9cbbf43fc53b7393108316a56e71df905ec4cdce2dc60a0b0f05878cc2e66166b06358a5ce15c638130e71485ce734608009f39c5e743a462e389b39c5e742dc61dd906128b78c4da22db3066787b3c2c0a090b0a858742c3c660b330b9985eac12d61e2b05718738c174615a316114b6ce1292211317c88d2cc3a0a1505065282b8c3d9217ab0535878cc1166090b0eb98781429e21d889a59c20041292179d15698a74c2b462d1306328738c3c661fab0435831ac19160c2b0a9982ccc2e660b450b8585e2c3d66154b0a7882bc43de209150f6488d942bf20bf90494831c418c215850b918e74c3f2a0855062a82ddc120215ef062782c3c2dc209ad063a87a3457c627e29ce9ceff42f3929d384978781412161d0b0f1985ccc2f561e2b177e4ab4e2dc620d30f028242c2a161e33059985eac12d62d3105714834e100209490bce85b8c5a261e330b1985bcc19160c2b0b3587f8c13260b23057187eac10d60c6b0535854cc166617330459831cc2e1617cb05b585e2c3d66154b0eb98561418e20a710f648219429e2230105a285e2417f216a30bd182e8c4d260855062a85c042dc20c7505c68570c42e12693840085e743d022b91046e8248415060869160485fb43ada0c431989823ac130e159d04ce826b42c9a1f1e9989c7b8c3b8e162715524b44e2ce617ab05718738c2e0a08450ec44844e2dc60b730fb9823cc3c660b33045985eac2a16156b05718738c3c0a381385918821250270c9b15f1827ac39da3ee097f1cd864143a36f093f1cd204646229a495f1c326c48c209eb0a768fb825bc7179d0b718c20c2bf20a150b72877943a0608010bce8850c68460ccf043b8273c3d9e30190f0782e3c174617a305e78d98c15c617ab0535878cc116616330615876ac490a34690eb98237459620a831bb887a04198215c10fc44d98e2f3a2e231631878cc185624850e918237258c7080104a485e742dc616730a798868c11ba0a2b0b158fea42a660b330545825ac4bd21fe30f648764c734708710f9485d043f1121a38400825242dc61d230ff1879ac12d609ad0a9982ccc15160bab0e99897a43c8a1ec9165887a0410e21f8906308ae442e8215cf0f94859343ada348105ce85bac170e0aeb04f58326c53492e238bce85b8c3ee608f30599822cc2c56156b1611c824411b934238400825242f3a16e31abc87f8c2cd61e6b04b5855ac3c6615330599822cc2ce60b0b0bd587bcc15161d330b15823cc150a0c850e7185c8c18e20a71141e87b243b5225e90a97824bc2f1e090f046e87a043b4608f10b9785e24135a0c6115c8824843a5e08690b2685fb46c321d9d1d648a6924287080104a485b8c13c632fd04978333c550617530f518e60c5dfa0c2b0515858ac12561e330a9982ccc11661673058587bcc3ee61f330642831c414e229fd0f644e60e2f3a17ab0fd5878cc2a660c2b0b85823742e460a849541c5e7439c617ab0fd5878cc2a660c2b0b8589ff41509308384a485b8c4da2) (ReplayFast.packedGroup 6 0xc010f718e8bc7c522c1705ce8254c77ce1eed0bca8316c11d6161b0b8d832c415621f79168c87d42745f0aed05ce8261c170e08eb04f58316c19360cb105588774450a1202f860087e743e861f15061988804178e2cb70e75854643a320bdd0f9d8331c7d9129cf94bb878a2639f2acf1f148b05c534a0b9d0b8d8f10477cd2acf8f7187a4c3eca179504d2891847c5229a49c67cdadc409e1f770fd68a6045e9f16eb0fed8f8a24e9f1ee30f4987d94183a17950ece82694130e24610475832c418b620f890a7c771c104e08eb0ef585c6c130e095b14404c93e2f3a17ab04358b13e3c660b33061582aac509f1dc30b418eba2409f2cb711008e3dc10da09ad13db8eedc70ee270f1ac7820cc4b1d358f8fd687a7a4b1f27f70bd587eac14d61e330a99822cc2c660b730b798242c19160acb0f65830ac2e161d7317c8825346f6e21370efc85b943bca3b0e9387c7eb4166d3b0f8400825242f3a3a171bfb82c8c2c8608dd140d8f03c2f461e051adc85a1415320c71044487a043d9209211ae44f03e10022ff70f028d6e42d0a0a99044487a041642082c97fbc7bc4168937f784a18f9da4fef16e3143b830ac2c561e2b0f1982ccc2e660bf30585825ac3a1626791f7bc2004154a0b2305718238c140617fd0bd1878146b7234f78b42827042d3138f78f718a6047e922bb70b7587a4c15d61f65160b85e54173a1d9d04d48587448c21e2914d28a5de18b60ba50475876ea7cef16e304d68eedc4f6e1fe30b35825ac3c660b330bd5858ac50ee38778fd682bba50ef179d1bdb82b8c39c6172313f04dede7d6e179c93dbc7eb4153d3bb78fd687c7a576f29810b7582bac582e265496dbc568c29e208e30ec485c142a8931b78bce8bbf47d6f17fd0afe823726d6f0ca705b387a9c596e1fad11008909a796f26470b0b4b2de3b8e17c70413823ac2dd61deb0b8d82bac12b624789b9bc25242dc609151a9b87f8c18ca1e650f02889326a6f0b231adc8238c170a1e04989bc2f6c7c5121378b718750c4bce09e304c982a9416460ae30bd587eac10d60a6b0f19854cc166608b30b1982dcc13160c2b0b8585e2c15561d7310b38975c3d06098d0ee14975e12923957061b8569c3c9e2f911d0b82454572217a50b278583c2aa20ab10b8d8326c11d609eb062d8771c3cf622010bca826943c5224610ed482eb43d92096504a7831c43de21d889cabc30042f3a1f9d0b2182374127a0a831ea08b0242b1a1d6d1c2b879542aaa09ef17b08ab2270af3997047b85c7c7b2e171b064d823ac13d61dc705c3888043f5a0b9c9ecbc32c43ba2088f1a8c8a692732f3de70b7582bac6d2e0ab1148b8e9526d2f1ee30fa185c6c3e360c9b0475873ac13d60c5b0f7d8771c17761dfb0ba3879ec170e1cf5110087a4c2b3a1f650b0e85e543c52361704d28e45e3f060b0c948bc55443b6d3117860087e743caa095517b34d85e2aa2095105d24e85e10022c710bc488d9414e239c8960bc261c170e08eb04f58316c19362478900bc275411da090c97f3c261c173937e792288583a4fcf17231cf34ef9e3dc61eed04a98ba943c513de7844d8a3e412a20ab092f3ca39c73cf179d0b7188b9c3fc6166b04b5878cc166617ab0b158cb9e5c721ce29173c5e742dc60a4305a9823746b4e1ce29473c5b8c2e460ae31fb3cb9e42f552f678b7787eb45991276784a48be44122a1fa50532878143d920c710b424959e2b321e3c9cb3c5b8c1856166b13b94859e100209490f58856c42d092667864d832c274cf0aa9175c82ac264cf0c01045c87ce42f822e009a33c7e742a721f390f5e89e9c18c632e1175685bac124d27a78fce87d0c3c7a09030fc3823ac128d2da78be28738a6b4f23e106154969e129216e30fff854942e9208c905748afa26d4f09490b71874943c092aa7859185612654f094d041648a9e2f3a1d730459829f414d61ce29c53cb5442dc528a7840085e742dc61d1517658a51c3cce1797060f85c0412ba2c2717c882dcc2ee608f30f19854cc116617ab0405855ac15c61ce310038568c3fc60b230f674b09e504e0c2504974909e502627e29c13c2e1c3b39282797a38ef1c15c617ab0f1987fcc3bb23f869de3c77644b8d2bc79d2a87c6c73c21ceb0b7682544568925c78b7187b3c164634c70fd28db1c79e21ce29b63c5b8c2b4616450ff1859ac3c6616730ec58d86a698f16e30eac8a06c10161ce30a998568c60a12f478b71857e43bf21d59140d8202c15c61ce30a9987b3c2b461e6b16984a51e570e0ae30bd5878cc16e61ff311234991e100209490f58826c43b1122478bce8be1c3cfa1dd918238be443a86281a9823c20042a023f878ea1875625f0f080104a487ac42b62334a95c3c200412923a1b1aed89c1c3d6209b10ad88335c650e0c9690c3c26343cad3e878b39875cc3c6608b31ded829ac49d932878b7182c8c40560c8505f2876242ce61d730f19822cc1856166b053589dca4e0f22fb1368820045bf60ba71ffd8f81c5f221f7314f482ccc3a42176110144f81e10022a070e90822845e521fd89503c2004600e1e3305058ac042ec224190f40883a42eb130078ff98801e3a8617589ffdc20042f3a157d1c188596439c61e81063585d847cd12dfb840085e741646172314658ac043a421e7d0bce82374145615330405899c42eb122fb862c8216414b226d1187d82c8c2e46331a987dc96ec3dca08e90bb4895ec3c660a0b158085d8470420ca704b38e9ec2b4d257b84858322c77b616050ad18738c2a8a0c6b05448f9a274f71ee3050585eac56023f590630873843d4e14e705b38cdc4175a27e30b8d8326c11d609eb062d8771c170e1d9d05ce8d6ee143a286892ddc20041292179d0b718e4ec2c020b49105d8738c2c8a15a306228ef6c3c6616730ec587624122a397105c98ef62417716e30bd587eac10d61e330a9982ccc77b61e8b0bc58278c18ca1ea5048a4e4ee10022a3b0e7185eac18d61e330b99858cc3c163dda951dc20042dc616450ad18311477b61e330b398762c2f12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51618ee182aac1666086b057182c8c192d4e618bce87b8c97420b250b9287c9418ce0b6f0bca820cc14f61ceb0a9d9ae8498c2085d3430531862dc673c104f18e79cb0c267813c60561869d02179cb430dae8473ce6fa1064187a0c10de1d0f0aa8859e2df43179d0ee182aac1666086b0e71825f4cf023988b5d0c5f142d9d4ba18400825242f3a5fc10f8882244192209670af38779c102e16010a80820ccd942085d31508770c19560aab0a9982ccc18960b4b04a5821ace142179d0b718e79c39c60ae30ec9825f417ea3c30b150c5b8ce14239e70ac99da02d943179d28509628411ba0c2b0f199c284ef8158a1b5a08b5c47f6270a18be282e9aa1434b211a948770c15560b330b59821acb6420815041287f1414620ae0ad90c5b8c72a273c0a590c5e74190661212a908237418561e330ed9828c4102a77c0aa90c5e743a7a0a830a9e8f97c52f20ae30ee28250ca00161218bce960843a7a16830541854f43ece1ea70526855441562171b0f8d823ac39d61efb0efd8f97c52f21cf505718539c161a08250b7685c9c2f5a39e0ac10c5e7411ba0c2b0f1982accef8208250fe282b82bf8359c10b0f820cccf8177c190868e79aaf835ac130e059f067cbe164331e092f04cf016bc18f4187f8a978317c504e75cf06d9027a80a9e0c25ac3fc563c184a19d7042f3a39890f3a9ad04f80175c18a9a9e304d8025ac10ee29ea02b383179d0b718740ca98171c18a90833043d0161c18bce85b8c2cfa0a7d0521879d43fc6154b0ac985ccc18d61762ad60c59ac12d61e3305998592c2c56383ea160c58cc3a661e330599822ac55d21dc2aa60c7f44a88257413c60c20042f3a08330ee18e6245ae208ab0f19858cc18561d35046e9dd0611aa21c8aba0c5e742dc67a41041990d04d683179d0541874f42a7a2fff04ba50d0611ba0c2b0b15878cc1666164b04d585eac12d61e7530a08278c421a1dc50a9a9b002c28316e30ff18e79c16a617c5045185d8aec8308dd2b20c58accc830b3304b5899e2f483179d0b718330c14860a7d0b3e879d42c96154b0f1985ccc2cd60c6b1aff5510691026780b220ceba4100216830baa831d4111a0b210efa85d043d014041855885c6c3e3608eb0e7587bec3bf62558b3c0c20042f3a083338c08217473ce167d053e8738c3f56086b0635854cc16661733062582aac2a961dc3063a87a0c19821ed4b8c0c5b8cd9027a8104f18e79c2f3a56812740c54f4ed033e5f057155a062dc61dc3128682aaaf503179d0b7187f8c421a1e3306158ef6c11ba0ae31bf08f502d903179d0b35825ac3c660b33045585eac2c563c510ee152206182a15e514ff877141002179d32808770c11560cab0555878cc2a660b330615874ac129620ff06608230418ea1d35046e822f49a0309431ded5d40669022ae10b24594061002179d0b719180419821d3d107f8592c3c961e330a99830ac2cd60c4b046e87b543d063fdea300c5e747cbe164304a19b00452f215350541831d4f80308dd17f08592ad803179d0b719400411ba0a2b0b15854cc16660bab04b587e8c6bfd50018bce82a0c2a7a2cf10bb14bffe2dc6164b0aa5878cc2e66166b063587f8c16a617629affcee442ec525ff8b258d97c129529ff95c88c7fe2c661d330f99878cc166608b30455825ac1256209e917fc5b8c3d062cff8b218250c687d24ff8ee18e3fe115628ff8f198c3fe18563ae8907fc20042f8a1dc50fe288cfc3c661633056587b2c18561dab0b3587a04129a0b211f3f831d242ff08690f644f9fe487e086d0b218aefa4cff0c010fce879241736179b0fcd823ac39d616eb0fb587e1c2fd60bbb0b3d875043c7a17951a8885882577f179d0b7187ffc11ba17550e9e82cf43b860cab0555854cc166617cb05b5821ac2ec60b530ff187e8c10a62e410eb685db42fda092904ce8261c3b0e08eb0b758316c3fb61e291f1488c7a467f08010bce85b8c1566084b0455826ac2f560ae10ee182c8418ea1d3d0f6a87a0c1146176305a9829f4687f385f0ff1490fe2f8a0a369c1fc5e7412ea3b290f3a480fe11ba3fdf852187f8a5fbf179d04ba879d43daa167d1ff08212a47bf335f05b08a77c3c660b7318248fb7a53bf164b10868c50473cd3edf8bce85b8c185638df04ba8552c2e660c6b0e7182b8c16a60a7d1ded4e37e1002179d1fd887b0411ba1e3105d982ccc1296167d0f3a4cd7e2f3a16e31b1c8b0e415c61dc30ac9854f473cd315f8412877142c6d3e5f8bd5821ac6cbf1e330599830ac2cd60aab104f4897e3f3a1ee30b818220c39f1245f8eac82d1270bf179d0b35825ac3c660b330455858ac51c1279f8fce87d0c2c3a096914d6832e452e92d9f8ab48dce42eca174e9ccfc771439c5299f8fce87b8c14461e2305664ba7e3f3a369f8f1e85e6452213a9f860087e74159a0ccd05de8a27c2b521fc10406878d2513f1ee30b2982a8a413f179d0b718250c47b1371f852c823724e3f0acb0f658ca9a563f26a10a7687a4a463f0c01057587e6c2c921e490ef88a502523f241f0ff14c47e3ca215710e768dcc25c3f1ee3040987bb445913a1f8634878a2543f08a91d334c87e3dc62cb716d08f1ba583f08eb0b8d8dee2483f1e830ee14e07e6a92164906548dee47fdf1ee3064d8918413d609531f704afbe3ed60c5b1b0048fbe18021f9d0b8d8226c11d616eb0fb587e1c3fb61f39045c8566413321e3d0f6c8750265df0c01147c85bac59df0aeb0fed87ce471df08b9046c8ab1261df08b9145882ac27edf16ad065687cda6edf0855062a831d276df16e3045582aac3c660b330b35821ac3fc60ae30e7182c8c3d9e0bcf1737c768c77b5366f8bce85b8c2f861fc30a71820cc77613c6f975285e5465521e7b0ae8827ac4ccd306f84c38ec04582d3faf8b4389ebc39d614ea93d7c2a1c2d0e08eb0e7585c6c7b5f0a5b123c4b6be53023f4910a785bac15d61fdb0f718c73c6e5e1e930fb285e54615e158705c3873ac13d60bbb064d82e942d520ab09857c2e743b3a09a90b0e8a73a6e5f) (ReplayFast.packedGroup 6 0x179d0f719ee243dda1e930ea99cf0410ba53f0bdc4c56a4e6a2159104c98e79c7f62658926c4828342aa615233b40536263cae4e612d2885c7acb131fff0b418770c1956153319c4526263f3a1f430f7687aa4e5123c99043c57a2639da15a90f2882c3aed131dc30efa895c4195546899b378320c2b1e72890f28856a2e5131ee30f7687aa43d2616790fb282ae2d9130cd7273096944153d54898bce87e742a4617230aa98320c139a1dc31788822ac3c7a1e33043e8f842de1340093b4053c263dc61f4f2d848563ace131ee30f4782d3cb6131f650f288ff22961353091730856a2a6131ee30f7685bb43d261f650f275b4263dc61fff0a6f82b7c3eae1e6f0ff79d8242bf21d4f0b4787d943ca20b310f49856a416f21e530b3c5d8262f3a1ee30fff9ffc42f56086b0f1982ccc18560aab0ee19602410ba168339e082e7c2d1e1d530ba887a4c3bda15a8ac04c7b8c3ffe39e715e08264c5b421d4ea004c2c8c4fcd7ff185718738c2e4640f0a7f8c7a34bde25bf0abf8c77543a8167f18fff857e448f21d4eadf8c7ffc2d1e1e5105585cfc62dd643f0a9f8d2e4481e24a90a1f8c226c3a76167b0598821e416f21794aaf8c22f42b0a172b0b998222ab3e3153305b55a7c6132649f1967f85b8ae3e31e031444547c63dc61d870be38fa8413395ef18f7182e6c3f3630c1047585bac2ba61dc7141256bc6195209a91a4c52bc6183a099cb978dd3c42dd61f9b0b24829a42cd217951d2c82672e9e3167b0ec385e542ad2099cbc78da3c42dd6231eb478c7b8c2cf617c71a26543c618020ba10584503c63f3a1ee30fff85a8c2c4a56512f3885f74107a0c930e6f98dc4c9a20caeb9b8c287416595371852682e72c6e361713cb8939842d3e71710ed18797c181216492c4887e6af2e31f1538b88768ccf621e5eb8b8d9244a2e317c50617585c62f5a1e5f2718830babce37f310f8a82a5485624670ab38c7924e7621648a338c7b8cc8e21e6d04b69f4c4c9a21f2f3a388768c18be0c093638c5924c8220b2cba38d9244a8e317c50be7591c618021f9d0fff94ec42a320b1904fb88804178e64d10e75829dc13760cc4a7d8c7ffc3b460a5f33d8c30248f63164905cd823ac15761ebb17785cec6d2a22a80a9d8c5e74c9a20a7d0bce85b8c3ffe08dd3248828ac2f8a153305d582d4c3f4615cd0fe7830cc44020bc70be3873ac2dd609bb0ae382bac2d760ccf0600824143c1e2ead1b6c82b646f321d40a158c7e743dc61fff049185b7cc9a216af345885eb42abe4e310b175a2c6de621da30aaf830242c92378905625fcc6ee626d513798d92449e6317c50b175dcc69a627d31259887ffcb0621da30ed68297a96630a6d0bd6939843e3e4e310ae75f4c63ffe1d5f0bd6978c29a631ee30fff9d8c42cda1e6d0eaf826743b0e16eb0fcd85924c9a21f2f0604978c618be17cf2718c5f1489217631860087e7488621519058c948c4c9a20a76a518c7b2410ca2300a918d50c418124c310e7b5f0c63d261dc704758c4da986344913a18c5f1410ed54318b248de242d894431b8189b544b0631fff3248920c62f8a1fceb818c5e742dc66d51046e830ac3c561e330b9982c2c3a160b5331e893984c9226bd18be28573a97a316eb0b3d85f1c6c9163d1b6e89ab442c917dd18f718204c54516dd1ad68993442dc61e050ff199244132617c533689bb4418b6165b047585bac17b60c4739685bb4618020ccf3b68c2fc43fe25150b368c2bac2dd678d1066756b463c926ad18fcd85bacb4a172d18fce85b8c3fc664912fa885f143c7a16030f9c85b64199d64d18ee29a14289a31d990ea05e3463dc6165b0b3d85f1c3d260bf105b2878a419521794afa8c30043c0608b90f9c85c643b3235b90ea082b64199d6b518b7582bac6f7173518f71859ec3b0e17c70bca8a68413396d51853e85e729aa31d430ea75d546100208e104ba877043fb179518f24925442c91695185f89614292a30c01040491142a2a358510ea0585462ba6151ca0a8c5b8c3dc60c4305a98774c64421fe2ab28c5e7412d60b330b158b8e2b4a3164d14c05a946189a3eb8a528c30043b8e17c70413823ac2dd61deb05cd82bac12b61e490b24911463a8217f12c28c25c43c51685185d19924290a31f6b0575823ac2dd60b9b0b2d97e463c9216490ab885fc43c515791840082d843cea0975054687b0418614b918400825243ffe1eb10ad88332416ae1f57056b8575c3c021d010ea491f8414ae1fad2f4887b142f3a549139708eec439c55e91bd88888043b8e08eb05cd9f2442c9240e132489ca4495233e5f0e715ca4617461da30b4b830242aad7c918bce8585c104a3e5f0e719524614fa6491a97085b8a89231da304d19cf02b123164d0b758d20291231ee30b2d8536c2cf61d870be387a4c3eca0c1d1a1085e54ce233f050f1451c4611d61f86bd88c5e742dc64e11053e82d4c11ba0c2b0b15878cc166608ab04b58770c3fc60c830f418795c109a6911847682754173a09870ac3823ac39d61efb0efd8d4c29c235c110ee1968442f3a3ae92b2085b8ab423179d0b718564c2c8608dd0615878cc2f561762ae08ce3fc2f396c1184a19af0298232a21064b5d0462e8a0ae50ea259046160e4411847582e6af02315650fac886042dd6163b045d859ec11f21795065c826945a022310bbf0c57143c8957e185e28325acfc321a104ce51f86f1c216430bce85b8c11ba0c2b0b15878cc166609b30ed98212c2c9617ab04b59df04102a76e12c1093b842ec60b530ff187a0c10a21ed5051882a3418e94ee1b37085b8aedc316e3237099b862b262678a370c5b8c2ec60b530ff187a0c5fbd72e18f6290b82a5c373c104f18e79a85c316e31cf38f8342b260ae30fd5854cc2e161685064b5e3862f3a1dc30455878cc185608dd29b0903862f8a0c96bfb0c770c5ae20aab057082ccc2d6557618b7194d84e78209e31cf38f97c15c61723064b54d862f3a16e3042e8e79ca2c21e830ac982b8c3f560c6b0a9985ccc1896154b0f6a859f418e9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80904d082e8416621f5128dc9716411f271b98adc85e52a3731e4f34ec8253a83730c0105d782a7c15de0a570ae792c642bf21de50b2787c3cc5b2171f3d9c878a418b60a5b0b2d8796c12b608eb0e7585bac13d61deb05cd82f6c18f609870f9d85a1c15d61e3b0413879242c921d710ea082024134208d9212c5ece62dc6231f21cc8b67c3ba216eb0ad28a6b4f02251f10ea9874bc3ada2cf3329cc7f8c3d060b231604564e63fca17c505679af443d9e61398400939843c027918af1cc5e742dc60b5d0be187f0c18461fe704eb831743d3e17630bd587eac18d61e330a9985ccc2c660c8b0bf985c2c3c16154b301c877143a860aaf06219ed643e9d603984009ef643bf275511c0c85f643d020ca10f3a59f6617f257911b1c5ef66d7b25bd9a2ec828bad7b308a50e7290e643a861e290fa78316c11d60b9b0b2487dc4b4b21545055751766beb20800bcecc2c84b3b31f410f405a766e3b249d98a9a9bb62e3b316e305718738c50ee0b2304d18c9c2ddb3179d0bd5831ac3c66173306158552cb5b30c75356cc5d5475d14ad98a9087484168952d9a24892a42c5b30a4d13b09d4046a9239e135a8533663ad2342129cc553662c9a5a51226ccd524ea0216eb057587e6c6f72381f0b8d8e5647ec17f59a2488738abeb334f705425bd663f3a1fdb06238f694ee522566a3acc5f14145d7b599680855943eb2153910c085bac2c7608bb0b3d853e45a221794a6acc59344ec216eb057587e6c39f61e490b24830043ae2231f0ea0878a42f420c5b0bba823ac3e9a2fe6ab2cc23ac662566598ff18568c3ec57a599ef087d8ab4b30bf10ab28ccc294b30bf10fac8a9943c5162598f418214a84b35c59118885e52b8b31ee30fb29ae64727174598f7192164463e4f990b758254c2f760ba4a42cc78a418b60a5b0475873ac3b7609870b4395e629f33166933f088c7aaf331ee305d28204c29da2c28adccca4e417496b99b0a887b8a97330abd045c5ce6614c647b0a9ccc75943cc563998be282b3a873378f10a769cbc2bb3316e336ccc7f8c2c86385ebaccc7b8c2ca60953056651666649e3f58bcccc2724125208333a4c526663f3a0cbd0ede822e2c33309490b7187f8c3cd6156b0a99822cc3de608f310bf51a663c92179b0fcd873ac2dd61d5b0ec38fc142b51429990108e8a2f9330cd7064b8859c56ca2b40ba4cdc464195209a904d2876943c920b9b0bcd87e6c11d61ceb0b758281c3b8e1d5b0ebd8541c3d8e1d873e8c9cc647e0a154d3b7452c667cbe7ff0b98cc7ffc2d1d5319862682ac2c63315cb1b2f8772afa331fff268c8fc142d1d4d198fff855342d1e68692d78514662f8a7ff0bc8cc335c14ae6919864b85f14aec17119bde492ba48c32582905cd87e6c11d616eb05438761cfba27868a30cc30043f3a1fff0a6f82b7c3dee1e6f0ff78297c195a0c9f0ab8879241736179b0fcd823ac39d616eb0fb5828ec140e1dc70bf5854ec2a0e17470f638226c2cf6154d0bca96ba4173e098d3af4875042faa0ccd0b6687aa42bda16210bde82a8a9bd323e10fb15d7a63ffe49e90afc8753c2d1e15d10f2882cc293d31ee30fff91ba410261f65055c9dba43d5250c90b475dba6199a0acd05ea82a8a8dd31ee33d74da7c43d255ae984ea827b419994ae986009f0a4cb524669040483024d6d21795211487b8c12e21e4905cd85e6c10b608eb0e75827ac3f7609c70ead820eceed214e50f699f5a2eed31ee30fb287a4ce2d25da90af6856a2d6d3167b3e9485bac12e263698fcd8792286d30b510ad45f5a6e2d21f653194825c43c920b9b0fcd823ac2dd6151b044d91ea292d30b2304295c5a6835209710f2485e6c10b61ceb04f58756c2a0e0a27041d9eea28cd3164905cd85e6c3f36085b0475873ac2dd609eb0a8d8756c2a0e0a27044d859ec107648690bca5e1a639da7350ac34d27c42e3d68698ab88ea7a90d31f9d0f71855c4df521ed30f49857b493516fa986009eea43eca632904c091ea618a25fc8bdd4c30043f3a1ee30f49906a42bda15a9379485f045b115da9860085f04522215390fa28798acb531dc72528823ac10120b9b0b24526a6de521e3d05be82bf43e7141a9860087b8ca452164905cd85e6c10b608eb0e75827ac3ed60b0705438771c3ab616db0a838289c10761d410f4987e74e15215710af69bca43c7a09b5048e87cb2e1531eed2054982a62ae215a8a054c22a43ca25f29974f9bca65e220ca304e65dca619b23380ab94c2ad43c7967298bce85b8c2f861fc30fb15aca62dc61eaf060f8247c4cf163298f7187b4c9a517d298600831ec4702167aa694c30043dc652290b2482e6c3f3608eb0b7587dac160e089b0b3d8201c3b0e1d410bca8574c3e5a1da10b5a968a439da099cad14c7d0c16620cb104a887932a4530c010404908a690a21d40be14c7e1c188e0a47047585bac3bd60b9b0b2d857acf2a158298ab887922d0532f690bce520a612920b730f6587b243fda0a2cbfe4c21942a895fc98be882cc2df9326210fb553f2610360860bbe4c302c2d16245eb3e4c5b8ccc821d32bde4c7ffc2ae21e4905cd85e6c3f36085b0475873ac2dd609eb051d87e1c3b8e1d5b0a9d8541c2e8e0a27044d859ec10761795216487f942f8a1fcf2f7887a342f8a0acf0517886e4d5915ac984da82182d5931ecf064b93984b4a215ceb164c2ad42e5942c9840085e743ffe68c9050c858643c3216770f7b857dc3fee22a4b464ddd249fe21fff27a4543263f3a1ee30fa1859e410f21e531e4c53d26da121fcebba4d7bc43d1a6a490afc92c24ce124f09057a975242b5245490f288543afa931e510f53575263dc61eed0f4987d94157249890b07515263f3a1f430ad49cd4413265a4905718548c2aa666490b078210c52921dbd046c854e2cc931f9d0fdc8560c5b115a499fb385b8ad4935e89234498924809152499c1f8770ac493156f3c24856a4e6a254490fd785d442a1d5449992782b8ca9120acebc24c7b8c3dda16ed0f4987d94157249890a8750126d912) (ReplayFast.packedGroup 6 0x1f430fed8551c4d9150558b2d822ec3c5217652fcac774415f16f958fce87f6c188e25670a9c59e5615e21d58a3cac7b443ab17b958bb2878a2b72b179d22d285f646e3e08010bec8ae24fb497d9585b99e6543c6616831a125d656463e55958ab8878a2cb2b0a4312b451656d4ca1648bccac5e743ee60b330b158eff2e32b15650462546562f3a16e32b4a8f5043b861fe30a9e937a42cd55695845582aac3c660b331ded821ac3ec54a958655967c410a55295be8a827e42bf21df9050a858543bca1fe50f8b9bc54b12a7895bccc9da92b12b2201165b996a4149a164d0aab8795c14ae69d9064b5bc56796e1e730a9985fcc2e164c110bce8325c7636173d0b425cc562dc61ce3057182d4c77b57d158fce958542c2e77653b0a8765444024b910ee385f1c127a0825047585bac17b60c470f1e8a4442e32234b064b5d856f02a4b90ab0ac7764e42a0bd31100996a42aae40e1296c5c856f02a4215060a92e42842b4b910bf28f7242cd61e33064b82fcc161616991d8d5e056127a1dd92eb2967948fca4de50bce95d842bca41e52bf099f942d061fd13fb059f96149a1e56a3f2c5f4c3fa617e5060a8f72490ca166b0b84878cc1566164b3af2937962c9a0a56baf2d179412ea1fd10570517962f3a0b3d3e4c56796c9ca42650b759eb9414ae0833348c507963e7a1d3d059e8770c195615330b8582614192d46e584128585af5cb0c010fce82bac3fb61cfb0623878f460b21603047a87ad42dfa1d41051085ce2c9cb0c0106309439414ae1e110bf0903943a8150e5afb28a89481cb0aeb0b7590992becb16172bb291d94eecb0c15243255d962b12081505c451d962ce609730ab9878cc16661733061582aac2a965248beb2c2094a4c95d658f46955943a22158d052b555962b1a0a57060087e74ecca16eb0575873ec188e1e3d0b018c16411ea1eb50bea87502eccb0a052d2855996a74a1ee2b332c2814f33262d8bd32c78a43be21d40b532c5bac17e22ee0b932c7ad43a8152659fd89ad045ae142658f718596c3b0e17c713508767429da1ced21d251196156a16b50f1e87f543a8148658f0a8f7242cd638b11e5b5019618020be10b0887502df4b1e3d27d2c7b8c3f0e0c47047585bac130e165b0be389a843b3a53a58b7682bb4874b3ea10f145f69618b21e80aed2c578418221d40a6d2c7c6411321e810b2c823728b4b08010f3085d843d0169a5b3e487a0c858171a58e7489c442f1161a5860087e742db20ad93752d13443c794ea58f9989c42ed4b4d593d5287a3489b22760bd52c20ccb84a62a50b3b82ebcf84a0c6eb152c20042f3a58a5050c858643c3215f70ffb85ddc29ee0cad159256296a60a62252de2857e4be4a0cad0b2793c943e1d5f2584a78323c9e4b43250bb2878a418b60a5b04ad823ac39d61deb04c385a1c104e5c58a192d749487323330ae92c3004b44a1e29062d8296c2cb61e5b0475873ac2dd609eb05cd82f6c2b361f3b0575878ec3c9216490eb8929643a8250f104d088c42b44b231f0ee885bac113608bb343c5889615de0cad0af75f096195a5304ae12c30043dc67c2932d492144e60a0b9b0fcd823ac2dd60c5b0fad82c1c2c4e1d8713b0878a42fe20a1d1b9c826743ad214ed232287a4ab78b0c013d4294d143c520c5b052d8596c12b608eb0e7585bac3bd6171b05cd82f6c18f609870acd821ec2d0e0aeb0413879242c9273050eb896214890a2a810ea0943c4134262d9246285c7c3e3e15cf0e9785e8c9e8a17950b7187b8c90b23e5f0ad287d8c3d260b230ea99b662918b0cad05e78567c9e8a5f453a2c85e52be8b4f4525a282cc29e8b5c590a729ae643aa6099d2ecc875b4154a5f84a5a2c5e5417721538a9a2c30043dc6231f0b758536c3b0e17c7049389d84e70a4399045285454988a7c29242885fc4143a73050eb482674173614ed047587a4c160e4645b9228274412621d410eb89f112e48b1f9d04318774c29fa1f2cbe22c7e743c7a1635133f53116b10a44852d828a6b42b4a1d5328f8875b4c08a171f2fc28573ac08b0cad0acf82f3cbf0b4f8537c2c8bfc3b854f858b71822ac19561e330a99859ac16d61fe30f41925a2e70b0c010fce87b8c11da4f993978947c4133a16490ad28594c143a0b9b0bcd8216c11d61ceb04f58281c3f0e16db0a83820ec2a9a08cd3acc83084106a369ebd42c5f143b8a48850f1488c7c2dd643990a8a93c14535a15cf0667832b417e2739905e7512163d3e0cad04af56216153e0cad0b2f5221618b6165b047585bac17361e490eb88aa04199d4f05918f90e642dd617bb0ec392c14b60b0c8f065687c3a960b0a1d2dcc5cc166a820c00a982d78e4b2725e04a182c20042f3a16e3042a831543d5e0c1f0577831d42c96094b0aa5878cc166617330b3582aac18d63f44af02c20042f3a41b92e028215418aa0c750b258552c3c6617330b35831ac15c61ecf3e02c2c8cd6515c0586009b3e42ade5df90afc87e3c2a1e62d90fd79efe43c520c5b0b2d823ac2dd60b9b0575879242c921d710ea08aa04101243f8bdfcc8c7c3ba243990b759e0442b4a489121fcc78bceaf20c6eaefcc543cc5b20c010fd795be43c520c5b0b2d823ac2dd60b9b0575879242c921d710ea08aa0410121e2f22cc831baadf3231f21cc85bac2a2a092714d68c93c2c3a1ce30b518310c3ba57cf98ef987e2c4b4d6cf9b09c98b642f3a16e30e81857e41802557905c78773c3c1e4b790f148316c2cb608eb0b7582e6c15d61e490b24875c43a822a8104049b5e296f3231f21cc877442dd615a53c0892244daf30ccf05e79d5e693b23f58aabcd41e4463e439916cf85bac113614db0b1d822ec2f761d870563999e4174a160f0a7689e7c1339667986008a6b42c3a587928dc921442fe234210b249ce6413a20b9b042d8750411d609eb04cc8276c10762318ac3cc7744d0f30b310adc8310c15f150798600878a418b60a5b0b2d8256c11d61ceb0b75877ac2c36171b05cd831ec130e1f3b0b4382bac104e1e490b24875c43a82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dad863a9d6b62f3a1d35046e82234be9979ad8600905543f3969ad8f7182c942e4a1f250b3382e5c2aee1daf0bb7873bc3c2608190502820ccd7424cacad56c574411b20809047c859248822173aa156c200415c22a690f405b2b611b21d40a656d9e042bf2084f0e879a2b4126e162538565a2b65722524d2ea65c2b63f3a086d3c96823ac17360bdb049d82d1cec5a14eb0af5873ac3bd61f3b05239b4b418f215993196c78f419b21f390ebe853e2da5b1f4324cc85e0aea5b1f43047c82be419b21742bc96c30043ed6173b3b1685e6c39d6153b3716875042ba23364b716c266414a20878bb16dcc1414de49d938ec85b3af45b7f4d0b0a87f94fb994a2d847585bac3ed67c2cb116c21b483a9422d938485c6af85b1f9b3982570b618021f9d11008771c2f8e0827047585bac3bd6171b05cd82f6c120e16c704ad879247c5215713aca878a43caa1d550b6e8293c3ba20aa3065883274119953cd8f7182c942e4a1794bee6d8634ef195dcd9f5282cc2db9b1d3b282a82694b2a955cd8bc4947343f1145cd8600859243c922d7923aa527363eb27194b8e6c2444f12951cd84008252418e20a7119e857b362eca279eb766c7a4c9d9b0993133c5db36100209490b788ab428d9b0aeb1fd65eb3610020bf935c688084999a6d8d23a6825d43cea1f550f9087a02999b1e151ee4859ac2ad61e330459876cc2c9608f30f18879d42f220b911d905fd364bfe778cafa6c25242d062b81189085ca43f21674d8b60822f28e9b7d4d182482dcc3ee61e3305998592c1156162b29245f536efaa1630aea6c5e742c661f330f19822cc2f56092b19735e5361222086d294a5a53616460a36a4a6d99342f39714db3e482a0c8581614d8bce949349f1a1e330b398592cb49a564d95c8999363e6608b304958eba2b49b08010fc4825d42b822bb0a926c5e742dc6085d3426878cc2c9617ab05718748c167a097504a189f6c5721684d8b198ae44ff1a154b0b99831ace6297f8d8400825d4ee821e74a7c6cc3fc2f39778d840085e7412ea1e750baa87d54ad196b8da16087a0c2dc61d33341482ccc148653c0aec6c2444b3816d8d8bce85b8c2c96094b32c6c78cc16660c2b0b3582aac3b8616830f41880fac31b164b0aa5878cc2e660c6b0e719b544e629568d859a874d45881468d8f9c8566453b15a8da8f8878a2d51b080104a487ffc3e020881064085c443e220c910b648749c194e0c6704b382b9c3dce1de7040b85804bf6a09f90afc858543bca1fe50ad387a9c10326a0d0e888feb412220b670fb582bac2e4e08eb0b7585c6c2ab615fb04c38596c13f617c711009c434149a1f670b569f9d2e21b7e0d0fb39f9d4115a4264bf06c554411621dd10e7a878a4134a16ed0ad482e74169a150cb506d07d4132a1d15044a858942e4e6c0d19b88dadad81b0c010fce87b8c2d5a28a70b8c947d4596e7e750fb38f79c2aa216eb055882bac3fb60c470b8d87c6c11d61ceb062d85cec3df616270a9d879e417061d830f49878f419b20b43059c85be465c21dd10ae89599439ea39310ea083084559151f585269f9d43ecd41f5a57a9b3d444022cb7052682a743ece7e75065685ab429ce65a90b9352bd616ce337137ac85bac113628f93ea482ac2d9eb0bb5347a829343ece7e75045685ab4cd6a1726b47acb2dc60de64750fce9f9d43ece3de70aa885bac15621fdb062385c6c3e3623ef0475873ac18b61efb0b13877ec39ea657505c18760c643e1e3d0bdc8a442caeb1f9d0f7182c343a1a0aed2b3285af43d261e3d20bac7d9465c17e758b61979d62f3a164304a1931d4a4ea1e3306158ef6c11ba0ae31890895c43f5552758b718752c2f56312105718764c73cd4c75960482fd44e023bdab23ac22b42d5a0b9d0b93873b4f54948758f7187a4c535a15a50bb29a5543c515fb5840c948d4106649b526da822b4c76a0b67053682eb42e4e14e7041294b62c76b6935273088804153a2cb71218536d6c16a0bb52cda858942e4e16ad349a566d6a96a4eb50b93526d6100a1ea6b8dac322c15161e330a99822ac14561e6b104f53ad6140a46b5110099ad6f3327aa4a35ac771c2f8e082732d4823ac2dd61deb0a7382e6c12b60cad1f2f959c47eb21fa6aa5ac2814916a1d430ad39c2d4405d68b5beb29bf52916b16ad25d05c2d6b1aa6ad52f6a582d6fe6a0b66a05adccd43f397f358fce90cd4132a1d9511008771c2f8e08eb0b75823ec7b4a3371399adeb943c061fbd0a7a50cd6140a33712d2885bac39f60c47389a9a4d4f3aa1709041290f52d26b1ec5378482e9ae26b1f9d351a858942e4e0aad3eea8539c127a6ad52aea878f43ece305905aa9da22d46b79d53d72824f4fba952358630820cc97aa70350b56824442e4d4c358ed987ecc3c6608b30615859ac3d56209eb41ac7a0ccb2a1fe2b81ac24442e4e3e5f04129f59439c66fd5b24895944e7a977d58ed982ecc6a521e330599830ac1296383ea5eac744416cd73d58bce987042cfa3988a1eac84dc174d7dd585568539cabaa1f670b2196752abab33b104ea85ad4599179d5bf6a85c9ab3ab179d046e830ac3c66084b117f9fd5283ab75950f245fb56f3324d58af6ac293466e21f67189085d543a9676890f19859ac7b916ad58b4187a9c77d21f670526855441562171b064d823ac13d61dc705c3888044d120b9cac6ac5e74149a1f6724f887a0c49fd60d58b7582baceea97f558b6a9da22beab0a510ea05bd56173a4f55ab3287672eeab0c010f7087f843a8147558ab89e992f6ab080104fa82fd43d821f90b9aacbf8c7f5953558ea18593ac6ab098905a28748465d15d558b2685bbadaab094905b985bcc3d9214f10434515562dca49f0bcaad86943e7159558f28859e2d2ab0c010f2890fc4166209991f525055611b20cd9375257956704a1ee2b72ac54142c094e558ac687ddc3d1a098d047b85bb412a22eb9298c52956543e3548b92ac57e42f6e1db71f14826943ca273f10fed531563e86165b045d82b1c3c5217430bb2853e2d0ab) (ReplayFast.packedGroup 6 0x1fef050f8547c12021701052e825d42c961e4b0aa5878cc2a6617330539859ac2b6617f305a585f2c2ae60c6b1ee49d10c13f215f90efc82fe4142a1fe50b4c82064dc8609950b128a29c2a6d6e4384a485b8c39c60ae3262185e24f8861fe304d18568c2be215490fc891bf42be97c438b7187a0c3b2609f4a621dfff42a6d74438b719b04473116443840085e743ffe6c83060c828642c321e1905538745c2cee1e770ebb82bdc3dee1df704078fca4103263830f62826541066162538c158e0e106679831fd68244415d617d70b75820942f8e22011c2e5e60ed306518311185a60e437222a538c1ce1742fad51838f8a82a54146622010ee382f1c2f8e08eb0e7585bac17b6093b05a387cec15d66d2d0adb98a0e18021f9d23369b6743a816c838fff9420c3eae1e6f3d165920e3e861dc7165b823ac2ff61e4ca441c2e6c12b6622ca841c25242dc61dd9397e8789414ce09970ecb825dc135e166f0eb7823bc2e921de30fe898c0aa6072a25311658c0e10320a052c019840c10666902a681c5e742c96154b0f1985ccc18560c6b19735a40e2f3a778d0b258b13c129561038bce820cca4062b910412858cc3e661e330459822ac2f56092b0ee18738c2d062e38a901d8e6484056203941488802840744030f19858cc18567cf90b998552c3e967dbca201c57cc3b1625a6ac01c57e4142a16150ff29dff43c6e16253ffec244410da66b50519970b2effb4dfd15c887d842c661f330f19822cc1366164b0ea585eac12564dad0bce85d5465cd4dfdbd7e825d43c96154b0a9985ccc18e60b4b0be5855cc18d61f89040082b8c8dfa5afd0b4185c8c3fea0ac10f3851bf63ffe1f6cbd7ec5d54b5fb179d3bc68a3fc2c9572fd8400825248afa16b10f58826c42b620b270a8b8565c3f2e0b57056b8575c3c021d013abe85c24eeca08193bbe828543bca1fe5378a5ddf62f3a5f65063092e4410ba16830ee1822ac15561e330599830ac10d6082539e08c6dc192d757d8b0b87fa42c4a794ca2bedeb34f45a0c6134d682814180208192bde876c4176217b105eb9cc743c2e1625042485e6c10b61ceb04f58541c3d8e083b04199e1b410da747d33c0931f62f8a0a96ba3ec7e743bca1fe50b8b82a5cbf7a0c7505aa85b34199a14ed05518566497315fbd840082c84f5ba1f41215655ef6bb7a16151ee49ae342cd6096b0f1982ccc2c961d4b0b159f6f6c882179caeded72f43d8a16250612820042f3a16e33c3697174cf021637051b8779459e609430ff182c8c15c617ab0fd5878cc2a660c2b0ad982d2c2c8608dd0baa831d49b5a1f413d6e5f2f6ca7216e2ae5ec7e743dc647dd061e828f4144616230f1187c4c142e0add0aee9e1b4b8ba09b7043693cc4cf0215f90ef28233ca67a1d8ea39ec5c6c113608eb0b758316c3f3641d4a99ed44f4b27a683d04838541c11d61ceb0fb585e6ce60a155f34ec858bab27b1f430e7683274887a28f8a89ec3004ffba683d0e76950f43a3a423d063a82d543eaa16cd2156875c43c42162f0ea092144d3b2155ea11ec24d42a6a155f2428854b4c8227304aa1ec7d0c6902443d997785bac2a8e0902b41eca67c119a1fb105aa858bcf5ba0c74bfeec241c2a0e08eb0e7587dac18b6179b22e651f7618021f9d3a6e859043c820a910b4887a442fce0b310b8d87c6c113608eb0e7585bac2e761f870a9d87f6c2f4e17c533c0857e483bb1da704d397b76cdba1e3d066c873e4adbb1d7d0f9c59b762b324999053c5eb761002179d0bda82c843a6a42ad0ba082304eaba08dd0b4185c8cabe174ddbe2e9e1b4beb964dd843687a74f1bb09870ec382e1c11d616eb04f587dac3f360c9b1fdc57d76e63a5471040085e74cf021de52b2e85ed416421d35215687d042e8208c13aae823742d0637710b9185f3aeabb16e30615858ac3c561e33059985ccc161609ab0bd5825ac3a1642ed0e7182b8c2d061e832576559762f3a0c750baa8590c11ba0c2b0f1985eac15c639e7059185f3af8bb791d362e57176104a68acb62ec30043f3a731d0e9b87f5c2d6e499d0f8a82a54146622010ee382f1c2f8e08eb0e7585bac17b6093b05a387cec15d66d2d22ce90ab416821d41121f99e042bf20c37041b9b67611b215d137ca87ce43afa16f8a2cec30043c421d412336820da933b179d344e822ac19560aab0f19854cc16660c2b05a5874ac1296086b2d6c820042f3a16e30bda82c843a6a42ad046e85d0411821683045e87fd43b264e610ff28e59c146d689d840085e742dc66f850ef287f94f0da75ed0bce831d42eaa1643046e830ac3c6617ab05719a53473cd731d8bce8ae443ec216330f99878cc116609b30b258752c12566ad926d65e4763f3a1ee30b84821b4a43a1fdd041e82c0c2e0608830e6e82774cc3a517133c0598762bf25a6d0ba78263c3ae26dcd157087922a43b0c010fce9afb4146622013436970b43b8e0bc70be38209c12f208eb0e7585bac3bd60b9b0aed8256c3c9216490ab89d6543c520a410b6e8777417e215d9342a5afb61002179d0b7194db49cc216e50ef287f94f0da7ced3af6c2c843a6a42ad0fa085d04118242ed0b4187a0c11ba0c2b0b15878ac3c660b330b9982c2c135617ab04b58742c39c60ae32576c7f8c114615a31b538321285db088d2f3a5f3b610020c750baa87d54855a15210e9085e742c8608dd0615828ac3c561e330a9985ccc2f560a8b05d58742c39c60ae335b68e79c12860b2312c45adb6e3b209cea5b6c22346241736d8a96877baa6db686d3c4a58db612866198a1b6c30cc44021dc705e385f1c104e08eb0e7585bac3bd6171b05cd85c1c2b8e685504ad859243eb217f10f31878a42a5a1e510b8e82ac28cdb09990528879e2b4db0c010afc85d3c131e6dcd0b7582bacd95a6854ae36c300415620cb104e8826843c5208a904245e1b6db1a1fe530c65a1b618021f9d048c854643a3216f70bfb8283c3dba0bdd342a85bac2cb608bb0be3888049cc215f9392a85edc3c5217650ee8823e2bb5b1f4136d6c23042b09))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eeb2391823ac13d609070f03823b4cb6609ad04d18768c2a9a3bdb0f19859cc2c9617890fc482f343f62167505aa87b32af6717ab05358b1c43c6608b30b1982dcc3ae617893b669d6ccfb6722010be385bac15d655b2bad9d96ccab6708771fd6596ce3ed60aeb2391823ac2dd609ad0b8d8556c2bf609870b2d827ec129e7e0d06475dace8d661ce30ac69a2d28d67158d1f2f5eace2f8a7ed32659934cce5670c19057b877dc101e17d739619b34c7f594cb38400825242f3a0855062a8799c2f2e0b7705f78287c2a3e15370b3a8feb42c96154b0575878cc2e6616eb05b9855cc2f8e2f910bc487e2444020c71213287b24135a1cf10af7534ce2f3a16e30e819474c8da615f9050a9774cd86641332fe9984ce2b1a6a8ca099c5adc136e08b70feb820dc186e3fad0fb582bac11d616eb0b8d8556c2bf609870b2d827ec2f8e22013f065b0ce2a2e0b57056b8575c796e3fad0b39875cc8e461e330459826b418560a6b143b8555abfa716e327a999a8c15c62efd059187f8c72ce096b0ab5878cc166608b30b39874cc11e655ccaee9c5cdc3cae08f7042f87d9c3b3e179f27a98feb4e3b2159f04d68bf8aa3a70af505c69aa34a1057ed38bce82d742eba1fe704eb99ca49ea61eb6a369c20042f3a4cd3060c8286415ee1df7040785f5c7f5a385d3669d880c15d54cd3936885634860a6f08b269d002415c544d3845685ab47ede16b704db822dc3fae7354b069c2814bea67352bfa9c74442f5d5f5384c687444c6254f538bd5829ac46ca1e33045985da42c661d731d0b52d4e3a221f76b9a9c7ffcfaa6081930a950d4e197208f8bea9c7ffc47e271530eb38315c3b5e17ef040f8787c163e311705c6827bae2a71fff27c99854e131a0b9ea0a9c5b8c59e6297304a485b8c2f561fab0435829ac3c6615330599822cc16e6090b064582dac2f161d7317c89414c3fc60c650ad182454194a1ec90a7887624dcaa1544a829c252416460aa50f418214c16da4a30a7c9d5e4c131a179eabc9da64c93264b9327499764ab72716fb0ef5830ea97271ee30b36879b42eae16f70b1299372bb27158d04368263412ae08f7042f9e04c2e3d7993860090c4c3f396993b8c99264e131a08e6b8c9d864c131a0956b0c9dfa4c8327098d0fb35fa4e9d26769304c68767a9d27098d04375da4ecd26098d042f59a4e426e0995214994a4c2b1a0b3726498a29aa5271e5705c68295a85270bb529898a29c430e4c9392f38200416460ae30bd5831ac14d61e330b99822cc2c660b730f59875cc5f223a17046085b842a421d210ec4831c4160a20ed04c683094165d531384c685cdac627158d0b8f50c4e2a322f88be89c2814f0255d13a9099908ada271f430bfc9fb543e2a0c3311008771c178e17c70fe3823ac39d616eb04f582f6c3e760cc705758311ce4263da50f1d9dca42e8679ad1a085284e16221f26b909c5894deb1521384ca888046a921649160f8771ad8271ee30b2d8761c6982166d0f3685a72f027162528b15604e2f3a16e30bd59963410d55013aef18b05c74aa53631ff757f8e18021f9d0a7a9119411e957e38f71859b42ada0b9d04ea8261c2b0e08eb0e7587e1c3bf62c59100b5778e74aa2bc7150f8e782ebc71ff916d75578e2aca39d8b2f1cd304e5c60c5abcf1d1cf46f7159e3860082e6c3f3608eb0b758316c11360ab106589bb8e12a216511b005db8e18020aeb0fed873ec3e7208f50a7a87e84afe172e38475857ec402d62e38bba8300476b20cb13671c76843a814ce38f19858cc4e2154e38f719fd8c2cda1e6d28719c18c3d3a09952f315438e172a1e952f3185a72fec74f630f4a9518c69814f638fce9118cacc609950b018780cdf495b638ff4858942c914b638e758541cee4553638b7682e72c6c71f6b04758241cee455d639f2f8fd62dac71d9d0b3488662eac70b730fb9823cc3c660b330459822ac2c56156b104f5458ed9467ed4b0b1c30ac2cd6209ebf31c310c2df15e63bee18761adcc71cfb26d15398e2f8e7462bb31ce5242bd55663b05191c8c44021dc70be3823ac2dd608fb06239a48ac4c71775047d873ec11d616eb0ee39d18e44025a22aa31c316cc946165aa231d1c8ce74578638f71855dc2dee0a0f3e185c18e3dc6166d0f3685bdc2ebe08df0ecf82674109a09870ec3823ac2dd61f6b0fc39f68a97471db50bba5ce8ed9465a2327d285bacfb471cfb22915768e39f20b150f7c5368e188e4522bad1c20143a1d55a38b9d87cec11d61ceb04c38296c178e6f54b8d1c20041292162b049582ccc11661f730f9987b2471821e80b351c30ac2c56092b0f1982ccc116616730fb987cccab9942a38fff9f28e100a168eae51c20143b6d6ca38eca888043b8e17c73251c23ac2dd608fb26e15628e11da09d505ce853d449921d86b051c21349f4a5a23239185bac39f66922bb91c23b413aa08ccb391dd88c8e470aeb1b7885bac2cb617c72b3289a82a64716e3045582aac3c660b330b35821acccb1752384ea8b164d22165238512959c28a471f9d3b119c7c4d2470c010fce853d411ea15d50eea9f88ee4ca1e3caf11c53d411ea0bd52b945d88e8b860c00ab11c2dcc521a1e3310865e88e2cb65a8cad11c596c3b0e17c727aa89a82a4474223040282c3a844758230a9b8244410da4c23b21182bbc18067822b211c593494aa54d8bc11dfb54cd695823a3e182bbc10665fc2b811c7ffc2fda081d04ce876a46b115fc38b569bf0e104a0c0321825df0e3dc61d870be38e4e28f870bb50b268e1dc84ca16eb0575873ecdb864dc2a1e1ca604fb8716eb2ee1c73ec9b856dc3aed2830029b8740b51ed25d70e16da0852aae1c21b42a6d65c385da8e1da8b8717e10f0887502b38717c50f675a70e134a1e28a4e1c5b8cd8221dc2a8e1d79544ec161c38400825242c621e3105c885e445bd176c3a2d285f643fb208010bc487e24114209c10f405cb0e1002179d050c8e172858708010bce87ffcc8861f95042a8315414aa1f5d0ab385e5c10ae0b770f57856bc17de) (ReplayFast.packedGroup 6 0x87d26805a56e82b60b570b37820ccc2b741eb21f55056e129216e32a2d87894124a1d2504cb825dc135e1d6f04778778cc4b658eb0488878dac4b75c5b0eca9f16ee0b62200ae2dd63ac3c6e6aeb0b1299992a8b76a9b05e9826543b2a0c330519907ac8f35705b8ee38209c751208eb0ef585c6c12b6618aa7cdc5fdcf0c5779b8f71826dc2d6e1e92a3cdc7b8cb3d615170acb87e5c15ae15d70f498771c2f8e0827047585bac3bd6171b05cd82bac12b6499b3baa9466a93373a892e369466eed661616b0cdc59443ae20ab11d7087922dd371f430a869362c1219569b84889922acd370c010b24959c4174215d8b54dd07acc9354a9b8b7587f6c2a8e1f4305028240c16715c9ba575987aad93777553ca85326e134a0878ba4dc2ac44d12658ab24dc20ccb6367b1b384d9426ced661d36b84dd2baccbd5509ba04d9dacc3fad409b85029922c9e3608ed05ce53c6e130e0b870475827ac1936742abd8dddacc126d5b1b8b849346c10da08ed05ce85e1c3bd6097b050285894a7994d1b8fce87b8cd8361fdd041e82c0c3e06086d248dc23b4173a09870ac38761c170e08eb0e7585bac13d61f6b062d877ec3f360c9b3baa82434161a622d061a825442d2a782b06585b06e10da08ed05ce8261c2b0e1d870475873ac2dd61f6b062d877ec2a0e17470fcd97faeafd66deb3baa85894c45957eb860087e743caa15550eaa85b74121a150d0466855446bc143eb8ac691acc8ed663c0b6f5c283cf3254deb93d3822e2ebd76a8d05c687d9acbd7086d22f5c5c9c2c2e59eb8ac691acc4bfe1e750e9a98f02c3d76aeb20f5c5634cf017eeb8b1987ccc3c6608b30bd5824ac39c60ae31f398f342b5d775cb0b9b5abae10da1e36a575c25242dc6170920b5824943a4a086704cb859dc3d5e156f0fb78778c175e58eb841985e742b1a656b25b5878cc2c660c2b23b582374ff1a3fb10aa59c0ac5ae1476b8bce821743a6a4d030f3a52dae10020b0b0b25826ac2f560975364582b8c7f6230b124a687a02cad7179d15c8858cc3c6608ab0bd58770c15c6153d24a6505ae1002179d2535828643a2e1e77057b877dc3fee080f04198281470b94a6b93689f1ac3fce6a8d0ac682d9af8d7179d27d582d7413ae1e9f2a35c20ccce5230310bd5829ac58e21e330459858cc16e61d7317c885e24ed9a720aa7d5d80ac15de0a570bd78227c2d3e099f0fbb8595c2dde08330502936ac2e3e09ad366587c7a9b5709ad047687c7cbc5654ab29aa8300460de2cb71ef3856742dd617ed05758311c3a823a550ae885c6c11d6173b3655874bc3de23f590bd185eac3c660acb0f65825343f996cab8ab282764df167ecaaa55c3004a6aa09e10ea087dac29d60aeb0475873ac2dd6171b0aad857ec130e0b470f9d8331c2cb6163b04fd8567486567e0d0f14832e412d2504aa195c30043e8609c904a8822c42d421d410a7582bac9d161ceb0b75820d42d0e09fb170f873d4fc1a3916af15c5944186a0811156482ac42e3608eb0f7d873d2b4570c010f7187dac18b61f5b0ee39e0ac3a821e290f49858244841742b865882ac4c857165104a89e0ae57de0c00ac15c56a413d6175aa415c24f411b9702b8b99854f45f31602bb9e5825843ec257cb21e582004ab961e80abe5c20041502776535e5826b42aad6bcb8ac691accfeb173cba1e5820cced6563cb857a9b62a879708330ac69bf0abb971e1517c8888a4b99575cb85c69420aab9716330e9987ccc3c660b330459822ac12d6092b2ec55872e3eb241cb8ab283312fd970a3b0b9d90d4add971d951100908b4116156cb8fd0823d2cd97098d35c69be1411560aab0f1982ccc16e609730b058be44ed855ccb84c69be12d997098d296c5332ef8962016ba65c23b4173a09870ec3823ac2dd61f6b0fc3873ecdb867522b065d2d2c3ed60aeb0af5823ac2dd61deb047d857ec13f60a47162c873d4402d4b4b860087d0c3a823a550ae885c6c113608eb0b7585cec118e1cfb057c8c1642e85594b8fce87b8c107a0b030f8187b5c2d3e20170fd68275411da15fb0efd823ac39d61f6b0f8d853ecdb8662e2b925c30043b6217b105eb9b12af8971dfb2e25c9f0417396c4b847687eb413aa0ccd1e5889a8288970c2b0b15878cc166616730fb9881c2a09708b104a8878a42c3a17653a965be2e3f3a1ee30aa8901043b060b830f1e87a4c2ba60b430b7c5ce2e135a2fe31fd69404a87173de70b759a152bb17158d104f5b62e171a42c2a6c5c55443f05758ba3918feb4cb170b9d1ed88261c170e08eb04f58316c1936618b865882ac413a22850af45c5f1c2dd646cca745c7dac15d608eb0b75857ec2cb609fb0f1485bb439ea3cc8a945c75047602171aa145c771c596e08eb1bf35b22e2b1a0b350f3a5d22e8e463facaa45c7744d385648ba2699e22a89175fd30b175e22ef566430b0ff2820942a6e16b704db822dc3fae17d7055b87adc7f5a51d3057585cdc2dd64e6304d687cdc2b1a153512ff879d28617179d290582d742eba0bc30ff38275c181e1f5f04ef99ca43d6e3fad0bd5829ac58e20aeb0f19822cc2dd6163305b9875cc2f8e2f910bc488804ed9a42653905c26b412bd520b8400825242f3a16e30f719caccade60855062a829543cce179705bb82fbc143e151f0480829742a6e16751fd68592c3c96154b0fb582bac3c6615330b99823ac2dd60b73063982d2c2b56157306358261c2cb617c717c887e2415c622010f388228c1252152905948264c2b261e290f4985fd42c3a39a50f7755bcef1e616b704db822dc3fae0ab71fd69474c15d617370b759398c135a1f370ac6854d43cea25ff0afc904caf1e71f9d0f7185f3cb6e6083d0a8182c0c3e063fad28e987dac2f3e08eb0476857ec42c20b0cbdb9ddb342f115b738bce85b8c3a0651d30ee79f5ccc2664e72beb9c200412921eb104d88545c2bae57651fd6859cc3ae647230f19822cc135a0a6b0aab82b8c39c66e7384d18b9ba9ce776b30afc828542c5e57b305718738c2a467db3043b8feb43ed6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1678b1f3c7ffc2c4a0c25065b87f3c8c4e08aebaf3c7ffc173e6d8b05c683184c3cd59e7847c87ae42a7149e7844d8596c2f8e4874b0f3c7ffc3e86731d3241832dc2c4a626727b3879342ff61ffb04038301c11d61ceb0b75827ac3ed60c5b051d85cec3f0e17eb0fed879ec3f9e68e738739059ad1cf1f393cd6822e2e1cf16e30f7187ffc2aca1f6504579459c3d254f678b7187ffce8ce29a50b8d87c6c11360c9b11f7823ac39d616eb04f58316c1476173b0fc385fac3fb61e7b0fe79059c2a2a1565190f822bca2cf09931679899e282cf0c010fce85e54134a1e290ee888c44f35a08d9066c875043c7a0a510b5e875c42c4162678fa187c54152a7fa70f269e19ce8cf0aeb1a8c85bac139228f8bc33c7b8c534a171b0f8d8226c11d61ceb0b759ee9aff4f1ee30bfd87fec100e08eb0e7585bac3ed67ba78b9d854ec2e8e1fdb31418314cda5963a7840c9f49c3d1a0a4d35469420ced8e09ef042f8795c11ee086f0bcf8767c3f5e08e7379382f4c3e2a0a9504ca8765414662201054e8771c178e17c70413823ac39d616eb0ef582e6c17b6093b05a387cec15d6095b3853857e43c9e088f1fd69229eda5a6282b853d856c104a1dc50b9b82cbc7f5a6522b793c20ccb64e615b0f62820942e6e0a052ec656c9e13f215f9050a87f94dc4e40073ffe85cdafa4f66c73b639d7aceb9609ef042f8795c11ee086f0bcf8767c3f5e08e72d1387b141066615b050a9b89e2c4a0c252d758773c165e4627b1e38b3cc878d5a278eec82814e44d4a278ab28c722e44f083339fd9509c165e1dcf0be297b1c44025dc73ee35509e3b8a5ec711008773c59e67dc70afc828543c9e088f21e398f1c2e6e4bc70b7582bac3f3629a50b8d823ac18b6622cb5e3c78843d014bc7844d8a3e45cc20ab0b1e3cae44bfa543c7a93d85b8afb8f60d327305771e3dc615f90f278223c2aca1f591e3785694134a2a650f498a3e43c5216eb0b0e87f6c68cd5ec7965b8793c2bf2615abb63c749ceb960956b363c2bd4ef0e1ec50ff283054c2664c7d35d090b1ac58f1d43042750b1e3f3a1ee330638324c2fce1cdd04ee9c31c3b8a0caf050294d1c918f1d430ba75c31e104a09110b5b5831e3f3a1ee331a387c4c142e0add0aee820943b8a09b70b5782444140a534739a3c750c119d53478fac90e2ac68f6e470eca830cc14664bc1060087b8ca8e21e930be385bac15d65147054885a44dd955147af23824447f5a7e47841287f5abc8f4f9b382d5b91e3dc66c470b36879b42dce16f70bf785674130e08eb0fb59f11c116e0bc50be75f11eeeaa0a0525c95b11ed08e54470be285e9aa88f17c5048885634140a0acf309c5a11e104a16170f1b87c9c2b1a5f870630917aabf0f0a052fe05be1e180209a116705de1ec2660c0137839881c2d621db105d887f2410521d970f6b82f5cbd0e0bd30eca888043b8e08eb0b8d82e6cc2b60a150b8b85544810e0ab10f0b82a5c18c25fd2af43c20ccb50e66870f0b9ea1cc2b56687848897c1c64917a87850a9001ab50f6487063082814b9360a150b8b855441562089b0b7587e6c810e40070f0b5921e140a43eb050a9001c2e2e1e170aa882444489240878b128244410915f078aa885c5ade0f0c010b2087904152216910f488264418520a290bf38285c140a08b10b8d87c6c11d61ceb0b9d87e1c3b8e153b0efd8269c3f3a1ee3270387a4ce40e1e3d0ea18769c3eca0cd9047c5381e15da0b8305865581e3f3a72070f1e8336411f25da30e8a95b72e40f1d830acc829e2c40f0c010fce9a56c13f215f9050a85854fff61e550aaa87e5c135e2f612803823b4559150078488874dc800f158d30a65ffee18021f9d31fd824642a3209770abb85bdc3dba0bdd0bdb94fece7f70c612b4d54fee95363de6b1fdc7e743dc665db277d82c0c2e061f03044182a4c2e9e216104c79b7342dd60aeb1fd682ac43e361ceb0efd823b416194efbbb3d903ec95f61e250acb82444126e5fd30b6752bee7f5a09110fb582bac11d616eb0b8d8556c2bf609870b2d827ec2f8e60fb1100943ecfc1a1f8f3245543ee2a1e648ab07dc23bcc91540fb8fce87b8cf2f6428b20bd8575c11de0add0aee8304c122608cf0ec78f79c2dd60aeb0fed8551c18021f4322458240cef3616251c779a152f2f70c010f7182c942e4a1f250589992ec109d417ba14593c6c4402727b2f9d8583aecf70c612a3d8789411de150f214593c6c4402727b8aa89daeaa4f716330f99878cc116617ab049582b8c636e2d30aa3dc30043f3a1ee30fa1946ec112615d7056e857741826091304678763c8516158d1ef3855442dd60ab1057587f6c2a8e171b0481823ac2e7608c70ba1916ec3a8215d1046c9a1543a2a16f8a2ddc5e74133208b90b129de6ca49a564ca8ddd40ec8576160f04278554485164f1b3b5ddd26c1562171b0f8d823ac39d60c5b0f7d8756c3bf61cf5361d50aee18021ee32f9d82c942e4a1f250589992ee3a1e1551055885c6c3e3608eb0e7587dac2e7608c70a9d9d76abe770c0118378b2dc7f5e3de70b7582bac188e3a55280985c6c3e3608eb0e758316c3df61d5b0efd85d1c39ea5c3b047685674fc76165104a8875043c52782b046c85d94fd957e3b860087e743dc61f430a8682c342b7a1e3d0fc18336410260c350ea085744135a7ecb0bb285472b8771551361dc23b43dc6150d0ace82c3417061e930b0e878a4134a0b4d0ad4540ee3e2a0a95061993f6c2aa257db055853f6e2c1e1d0f101755f6e18021ee30b8d87c6c11d61ceb0fb585cec118e1dc70a9d888043e4a084f0e879d76eea5a6e2d1f525976e18021f9d0f71859b43cda156d0b49859bc2ebe08df0aa782a3c2aa2158d3bad831841562171b0f8d8226c193608eb0e7585bac13d61f6b051d85cec3f0e1dfb0fed82e1c161a159d0ec187c54132a1e3d1b0888fbc52220cd90ea0875f4137215d10e7c5dd6ead361f9d05588ab242e361f1b05aa823ac39d609750fc3877ec2c96154b0586878cc2e661d830635878f415c6) (ReplayFast.packedGroup 6 0x3bdab997c20041292152904388ac2410615d2f8b719870cd06a3528ba97c200412921db30b39878c42c621f890bc4854a41582172105d48e082fc5f0c010fce8795412aa17750b77558be2ff20a4eb317c5fe4944d462f860087e743fa275b73c67854643a32151704bb82fdc181e1f770b26910bcfc8e17093cc9510be3bb2682ebc17c59246f1208c4b417c200496a60a05041996944429e16eb0fed8f8a43a2a1625061287f5c14ee087714538750c59e617b72767828542dca5fd328c7874842a42750f3ce782b8c507a1ce2bce7c5eac14d61e3304598322c3ae64d0f3bf05073ed4a215510f8d8df0410f14ecf8b7187b8c82a608f72ad18e8bc11f214f90f49877443aa609d30ff187674164609870571823ac7cbe0c5b272a878a2f19f09493aa782b243f2e0cd704eb8295c2c9a4f4f0b0b85444fa254f4f8b849dd948e9e1ec536db51d3e140a1d1136db969442dd60aeb0fed873ec188e28a7334785c64db1e08f4baa7c30043f3a6a772a278795412aa694faeaa85bbc140a1d1116645853e2a2217751664823ec29f61cfb057d85a54180a08eb0e7585bac13d60c5b0ee38786c11361d8713508216c3b3a1e4905548bf22a89f4a0f0f6285a54d51e164d27c75a13e184a1636a427d7e3c131a58133269828dc144a0cceafc7c2cbc144a1736a7c7c7444ef1f0c010fce969442dd60aeb0fed873ec188e668f29c7c53d411ea6d8f051087ef4fc456d8f86009063c16721fa10ea05963eb996098d1927822ac733e0ae30f1991b5aa31f080104608d9a2831f1f9d3347853d411ea0b390fea95a3e2dfa1e3cb347dc7c43f39468f85ce9ea3e3b3a5a8f8a768b522d51f0baf054f820ccd21e08010b1283094166e1d2f0ae7907dc514e2cf30ea18593cbeee710f20a982304142a16e50ef287a0415e26f0f8e909d43c2f3a1643046e85c8c15c6094312f385eac14d67cbd0f19822cc16da1d7310769343e160a1d88ba87c30ac14561e330a998b44c151677e0b487c3184a6aa710f8b1283094166e1d2f0ae797f4c9ea60a1517c89c76482a656230f8f85c7c3d1a738aa507d59dc86ee09f90afc828542c2a1de5333b82ebc153e164f0f87969dc3dc660f72fbb8573cbfa641f722fb85bac1136165b045d859ec2f8e7bf70f498264c4bcd7bf78f718754c10261f650bca826943c527a230ee8875b416627cbd0adc8b3cc944e1d2ea2fbc2bac3fb616bb0add8551ce5ae5ef7048293bda83ef1d331b1090f1abdef179d2e7b8eba29def16e30615858ac3c660b330bd5825ac15c61ce3059185a8c3fc661cb0ad1874bab9ef0801060087d0c127a16830b918240c5222171904cc8ddc43a820cc135e3583de18c240f7afe98573afeef667705d757dde2c9e171f0ffc95f5aeeef6677054f55dde90a2730505cd823ac18b61f5b0f1485d943ba20a1d316b50ddeccee0baf054f820cc140a69773cbb8b6bca6a9457784769d62af2ef3fad3f3b94d52d2ef1e8d052685c7cb02661778571900242b9d7e77857585baca38627610fb28b312acef4677333bc5934db6d4677841282814b4ef71cd059b5a9de2f3a16e30be187f0c184617e30e8f831743cba1e9f0b269b6dc3d8a63b70b1287adc106617630bd587eac3c6615330b1982dcc191617f30b85916945f220c250557828bc3a8645d9140d87394128963b7841985d8cd46e4f5305175b6de140a1d1121e15d6de2f3a16e30fff82ed48bae0bc30be187f0c104617e30ff38305c13ae1dd70607853bc3a3e1f5f04ef82b7c10320a05255b5aade149a4e62a55bd1d641002653705e98265444021dc70be38209c11d616eb0ef582b8c17360aeb04ad85eac18d61e330b99858cc3d96154b3e9b94cdcf66e1eb7163885634bbad7b37bbaa9484ccb521e8d17088257aa66f546b0f5b9dd54c4597d3786308c0c43d6e5c3704af85eb4cb516537841982b8c2f560c6b0f1985ccc2c661ecb0aa5928dcc86e4e3718189a8da9c6f08010ac69b22c12ea1e810ae08b1c4d46f16250f5b528dea8d61eb70bd68257cb86e158d1708570de1002158d0a9a831d4e382082cb21bda0dc18c230313c4a87adad06f08010ac68750cd91609750fa787a043eaa1f9f05269d22cafaf0a4d23919404a8faf0a4d0aa89d26ab7af089b0b2d859eca0aa1e290ee885d94e3720b30aeebc25d4d9162050a6ebc7eac2a6617f30b8596f628baf26d10fff98e9c39be16df0f738279c3eae08d704fb879bc12de081f0eaf90b5c10665ad6a36bc2e8c2b463bdaad6bc7ffc9062615aa56bc2bace5af1fdb06239a39ac5af17f10eb450b5e3ffe09f90afc828542c2a1fe50ea785a3cc7ce40d7063082444c7964007065b5435e3bd21ee90f145035e3f3a59570b8a832543bd21ee90f148316c14b6165b0475873ac2dd60bdb049d87cec15d60c4731419a39c197a27a70fbe875f4522209b90a7c5655e3ffe75e7057a85544eb2e1f15054a9895c3ed60aeb047585bac2e36155b0b2d82cc43ba21e292003832dc13da60a8b12bc7d0cdf2e0b310b8d87c6c113623ef0475873ac2dd6173b0fc3854ec3fb615472b0398a0c9332090304dc8a442df2f0c010fff877442ba21d4104cc9fa5c2dd6165b05ad874ec978e1e290f3c830342b52400704b8832daeb2f0c01240b9945cb92e1dd10ae88750413327e970b758596cd38643f0bf4bc7e743ffe1feb0fed8311c117215391488855e43c7a4007128885af4196e093b0b10825c47ec15c97860087e743ffe0b310b8d87c6c11360c9b11f7823ac39d616eb04f5828ec2e761f870bf5854ec3fb61e7b2b0385e542d7223110fe78a4443eb208d90f1e822bc3a8216bd167985884878e63c70eb8832daca2f1ee30fff854542eca15650fb2822bc93ce16eb0fed87f3c59e643c731e3832dc882e0b310b8d87c6c11d61ceb062d8771c3ab60a270f1487a4c12527bc905c1877b42aa6174d0ad45105e180215d10fbc8e3e43a8148178f7187dac15d608eb0b7585c6c12760c7b0b2d85f1c16621dd10f14826942f2a1f6505bc87a4c1706))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc201844f917fc2c9a5e62de00c2ed5b803179d0b218250c93e208dd1ded87a0c127a1755045e85c649efda401bfff82ed4195ad8013bbf9e08bb0031fff0fa18297c3a9e473d24289cc1417361f9b047585bac18b608070f26891e2ffff1fff0f569bffe2f4609430b2195a52afff1fff05ed87f6c107608eb0b75827ac3ed60c5b0ec38216c2c921e4930ff917fcebbe1fcf344f8573a8bff1ee30fff859b43cda1d5f044f859343d3961ff865697bfce60a0c5eaf7fc7ffc92a20a5f3b7fd6b7cf04556ff8bce87ffc196e08b73d9f82cdceefe3f6f0b218250c93e208dd1ded8264c3d06093d0baa822f4eede17190eb693dfc17b61fdb047585bac3b8e1d8739a88fc14f4454f7f9488937aaeeff1f15054a826543b2a2201051996b7c3b8e0bc70be3823ac39d616eb05cd82f6c12760b470f9d82baca4fe16ad05269b4b4bcfd497f8498877442ba21e290ea082dc42b515e7f8ea1939fadcff0b7d1756539fe186e6283041b559fe2c863bdab33fc7e743e86471ebd3fdd58c60924c3518ff880848bdd527f8b568750c90fd427f8f469d1fc3b2a22010ac69957ae8ff158d0502826348aee171ebc3fcd6e43fc5587f8fb98c1248add487f965b9484c186d507f8f718853c9e36658b2fdfc767415da2d48a7dfc5ab4155a1f1eabdfc2934405d67bf8fd282d128f7f099511008a0a4deb16bbf8bce87e742dc60c4304a18590c3fc608dd0b35824f43c661e3d0bd582ad419b21f630b5187bf2937f0c2b0b15878cc16661d6b04b5942fabd7f29d9059c5bafe1292179d0b7187ffc3ec615a305d187f8c2cd6096b0ab5878cc166608b304d98752c1796162b047987db411ba1ec90b41853c4f6aa0c8d30cc5c2fe9d9a16e2a85fc5b8c3dc61d87376697cfe2dc61d53060e87f8c133a1e8305918c6e2f67f164d359f56cfe91de16e2b59fd8cfc2dd617c7110090992c67f0c010fce82bac39f60c473347823d429ea0bd50bea9f88af27f4c3518ff89c448bdd493f8b7182454172649f0b09fc25242dc61ce50532859943d9275c30ff1558fef2aa08b8b31fc7f6c188e3da533479e552d47f165b0b3d8761c2f8e17951f82822943c5209150ed48287412ca1d533be1510fe3b8616830f41899c2d07f08010b7182ab4b72a45a50ea185f643fb241df24f88278c3d064bdf0500859643d321fa328ca52f7e100216e30f4085d643b8216c136a887fd43b261f62baefc5b8c3ffe63192e6587ab4115617a30f1987d8c2cd661df8591899e283bf080126d285e72bdbf1ee3060e9eba29dbf16330f99878cc116608ab04959f9bab5bf099511008771c2f8e0827047585bac3bd64882ae6fd18bc17a61f15054a826543b2a22010619828cc3b8e0bc70be38209c11d61ceb0b75877ac17360bdb049d823ec168e15db0f9d85c1c15d60c4704ad9e57c3d1a1d8d3d4f9327c9abd6d5f84548e87a9abf3fad36519557eeb6e655fb82d9157e131a171ebcafc5e742dc6405f0be187f0c17c617e304eb8303c3a3e0c5d0af185d8c2f56086b0635878cc166617330b1982dcc1766154b362f9d6dcccee1e9eb62fc2fe4609267d935b787a7c18c227110f5b99a3c3c9268e70f9c88104cd35405f840082524db3e1eb104d8856c4159215170fcb8335c3c021d01294a9f67c873e2a250b0b50e7e39d27aaebecfdd6dcdb860a56b6cfd167c17ee161f0fe89d6dceeed459fb54f857e417f27a9f3b4f9175ca33f164f0fbb87c3c7f5a2cb7314182934da59769f85da91a7c96a63e28a34fdd88cf63d7a9f860090a7c3f396a9f860087e74e63e5b1f364f90a7e3caa09553adb9a53ad93f549f264fdd6dce93f4b533c315527e7f5a489f0b849d6dcd43e689f8b269744a913f609f3adb9ec7c166d609f84129fbacae3e2b913eb29e304af826490ab8fdec7c7cbe6176a38fc75f42e857b1f8b269b28ab63f097704d79d6dcfeed731fba8f825dc135e53030f1b873a4104a616f2f575d47ed23e55eeaa8fc2094fdd6752f3ed7878ccc2c5691f86309307ce43e5a6f29f79a87c7c52761f0b9b821348a45761fb2d4959c4f026084d05979758c2b3d6a1f8fbb988b4166d721f860087e743caa095504f79f7bccf8216eea60fdeb34d71a581313889e18c3a867fef300f820dc166e6f59061b5807ed7de45190ae75ffbe18021f9d04aa87554fc5e171d25e08738cd99616a339b65afbeda26451905c75cfbe5e9e72aea9f7cc7fc404163ef84f782c44fbdf084d3131577be3ee216a30fac82d142a5d55efa61a90ebc8bdf08010bce858c415a216d138d191bbc3c6608ab104f8590c2ad608dd04599c53411e652eea377c20042c660b7329775abbe2c620ad10b6894bbebe5e1e80b177dae34f1de1e151ee4859ac2ad61e330459876cc11e661c2bc77c5b8cdf5e30492477c2dcc11e67d950f19822cc1156156b148f5bdbe17e60b0b19ec5ddbe7a820a83254a59dbe11da75951db982e72b6df083311ef5adbe2f561fab0435878cc2a660b330b1982dcc3e560bb305559870c5f81656f8ab891a628adf080105d987dcc2c620ad10f4090a64be5d616f8ec59338ccb5d7e6f942785e72bcdf09490b718245410ca0c650f6487f8c16da6258ad37cc7fc4e216a6fa56c8200294df080104a4921bc3f1217890578853c43d0208710f6482dcc3c6617ab0e7182b8c174622daa437c75cc11660a6b0e719fcbc15c57faf8fbb8213411ed6faf8b719ae34a75e1e330ed9822acc3861dc304799f6543d062a50a9d7c2dcc2cd65d2ea1d7dd58c60917daf855587aac166608b304b987ecc835d65af8ec585e2c3f161e33059985ccc2c6609730bd9906be2f1276af0fc457abe129216e30a928afa2ed5f08010f18858c415822b08bd57c2094ee5e1d88b557c5bac15d674aeb957c59ec3b0e26a10ece87b8ca38627610ae988312e95f76232ee1552be609261c2b257d9a3cbfc544af860082bac3fb61cfb0623902d43a82668f2b6585ce2fe5f0ba31f4357cbe12921ec90ec68e302ee5f16730eb988a9c3c6608b3053582b8c714e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb16172b087424c3967346f2b0c54b43c1215753b91830043e8617830b66919b410420cb90a9c9d4b42bb1b161ed1083003a2c30c0104feb4984132a1d9567308272418d2d0a10658b04854942528ae730fe98411f61cfb047585bac3ed6151b062d8226c48f23db8fd30c30058242a4a10ea087dac6a3208eb056d82f6c2f3208b8e930c3005f0c209c94230823d42f42cc61047585c6c130e0b9d0f54b118398c3099b14a485424125a1d9d05c3827ac1936c461850282ac308c3da410e7d7e187b0c20a05685076186180214f5047a85e8500c208eb04c3876742cd2092d0f148542455620a5ac030c30043ed60c5b05bd875043c52a4210fe08db831f430a056bd07de863c1a1f50dbd0d712c2a0dd7a1ccd087dac29d60aeb0475873ac2dd6171b047d8261c1376177b0b838596c69020cb1055882f4c3e2a0995056285abc62be9da10f288763b3b4328f90f148233c13a209690afc82cb43d3a155f0eda82ab42eea08f50f06827f4cb1e085eccd0c30043e86a22105e987c54152a09950412a3c85a14282a10ea0b0485d542085f7e9085c6c11d60c5b0fad85cec3d7608c73c15878a4158a17430eb4a3304143a16af0aaf82ab4cb1deaa18600b0a8419626a513c158568411d60adb05ed85e642a71c2a1a5b187c6b05430c0104c0b62843baa16510bba82ac42e3608eb062d82dec160e1e2939b8876d349430c0104fe853d43f820a211877762863e86c8210f8d873ac2a7617470bc1919b43b1dd0a18600823ec29f61cfb0475873ac2dd61507044d832c41562782b0fe0b07031e430c0104e4a4c8411f61cfb047585bac2a360c5b058382a1c11361d87123c832c4156217d10ed087aa42e5abb40c990c30055c421d416090b7485fa430cb10ae89cd1bba43171b0f8d8326c11d61ceb04f587aec160e0a870a8382e1c158a16af3b91abb0439da085f0fd887a742c5ee4210b968557c155a1ef124379054c142a1d88e090c300413fa08f50ed087e84196228b10f9c6b8863e860c51055885c6c3e3608eb0e7587bec2a7615070ba3a28842f06ca20ed10c53d4144208b8f510c5f5439da08cce510f48855d818a218b768775439ea2ac8e910c300410421e790ec768886690216eb0f4d87f6c2b761f7b0e7d8741c3e0e99c10419820952b8283c154e0a2083c84316b50a8e690862e360c9b0475827ac18b60b870f1487674143ad4c0e410cb2643b1d882186009dc8c10bee7c1065882ac5004217d560e06008618021d413c158568413a215d1047585b142a721e291c4c8586c17721f50f3e0c30043e86171b064d823ac13d60c5b0b9d8231c170e1e290ba187674143a09690ab48557da982c9c1366560f0618020aad0aaf82cb42e5a16b5050e875042faa16cd150f82f04548195c18600827f54b8314f5047a87ce411721fa105108750333831ec50e8aa270353832a1f57607270719821d40c4e0e070418b608eb0b8d8750c119e27e30ec770706178216ccc0e0e230411d6173b0463aa3059d82aec18e768a67b9d830c010fa1878a42e86a4c1064d827ac170e1d9d0bf68287412d2155f6a608750519827723042fab30413fa08f5049a83094155a37b70b57828ac3de217a30a998272c1859acc18419b3306155a6ccac660c57e4119eb4c1846c85be3a9830c0104c0876d47d11a4c18600832c41562782b04b4827443f820b2d25d16a306543eb0c10f14623062e36098714406c3061802bf4105c3827ac19360cb1055882f04f055bf418ece828742ee20c0104c08308497458f418b84858953c820bd30f8a876553a82d3410f24b6d04f3c5bb418a8e87a73b6831f6b0575823ac2dd6171b0b2d832c4dabe0ab0e9a0c2e6c3f3608eb0b758226c19620ab137c3831a452919d418b2482e6c3f36085b047585bac13d61f6b062d87aec11360afb2cf182b1448f20cb105588217c2d5e08cf04c6877142bf2a14104feaf9042c5da1418600853d411ea1fc136716f906b02675df32c7679075c820a053a806b907e482ba410f24ba9043c920a051bdc8a87c19361e2904f5859a4704dba418fcdb69062dd60a051a407a90618b608eb0b8d828146f71f2418fb589884dac5d241860087dac18b67a64d120d732c131a324f276f822ac195616ab2d9f98c643c6615330b9985bcc12160c2b0ed5859ac18e6170b05a5874ac16d61f8b0502a46043d2a0995044aac604115ac0417fc085894116dc0418fff85894196dff81bd9f85894186e0b3734278fdbc184a0a3724f882004180209490bce87e743e8609930f4182a941646085378c087d8c16da16eb0b5182e8c3d920aeb0ecd87f6c3e0e0c47046e876a4127a17550f1e822f4106e0cd90b8c82a6416721e810bbe8788412121d410f9682944bdbe1dc70475824ec168e17830f3c7c6062f8e50bed8c0d963c909dd1818bfc8553b23031fff6440824559d02f1014f4085fa410320cb6cf40f8a0493e20aa50be773a06100209490bce85b8cd99609430ff187a0c2d4a0b930fc987b243ec61fed0ed18773410d208dd0f6887a0419aa674d0ffa78a063ffe98813b7f8753c14be65a94240822bc2aca49f10b7187b8c13c6099305c987a4c3ec60a6327d887e8b09031fff32c7b3c04176a1eaccc40c5b8c4cf20aa5051b722062dc60b6905f2bc405ee020bb530ad832b51e02cf016500927c413c6694d0fb18590c3f45cf01bb7fb60031e03ca017f007dc063ffeb90143808757c113e45ff0b269e3730e031fff3b7f8327c3a9e8b0136658297cf8528d00c580c20042dc6cd0137ff8da9c12861fe3568093e14164635b905b685a1413821670d680c7ffc3f9dcd018fff87ab31a031fff3347b2804115e1f59060487ce42c92083b04f58216b72031fff065b830dc116e0b370b26880bcebc5f10184569b32cc2b6a1017080c21b44e1da1018fff8327c2b5a0a5eff00c7ffc3abe154f045b87cbc3eb215654b00822b42f5a6ccb062f6580784020bb53ae5832b418be0c092db19e0bc173608eb055d8241394031fff32c7822b4adfe57ff52008757d7802) (ReplayFast.packedGroup 6 0x97e1242882e6c2f36085b0475873ac13d60b070ebd8541c10761d47048187ce411720999772887504119a0ba10e8e82cb3ee63085f0fe8af843ae630c010fce8795412aa17ef0f0f827bcfbde16eeed98c23ac13d61f87041dbf4c396632cef060062cc63ed615eb0475877ac17b60a477e9868cc62dd215e90f1460cc646022670fe98c7e74ee522567045c674c62b6a1d2cf698f34c55a630c036488734c63dc6d3d10f1282c942e4a1f250acb879dc16de176f0a77877242f921e130589820cc180609110b12ac4c7dc62abd104379420c195a0a6f1814bf8c62cf67d290b75875c4c6d1ee318eca9e9fcc74e0cad0537adf4415ea5ccb0455832ac3c6615330615874add86208eb0fb59cc159463085b04f5820edb801b231860087e74dc5a0c790b3c875042b3209310404878f43db25ac8f618c586c2e360b9b05ed824ec168e73050b2487924da5a14eb0af5820243ae21ceb0ef58746c3e760cc70523b00c43a86084f3a96824c42cf21d0ee018c7e7415620cb10fa885f4418f215990f1e833643e72667f0a7c6df4610de0a4d30cdb6f443ed608eb0b8d82ac42aa21d0eede8c30043a825aad31636af4611dadcd129b8bcf46130e4a2d0ec374f4755a209112d6faf74347a316332c3f70f461856162b5a68824ab7ba30c0364e877746cb527c294bf0970942f361f9b042d873b42ae246991f82873ac2dd609eb062887944e6a216db0513820ecbe51c9d18b1282814f129f1d1bbaab074429d60aeb17f183075ada1c1d18f719dd543ed60aeb17f1823ac2dd61d310aad8596c2f8e9e110f4975b4639d616eb0a988236c684286d18b2d8761dbc21bad18a7687474d1e215150eb46ab463f3a1ee30a8182c0c3e060ad70efb875bc13be1cdd04ee8284c2a2684d0ee68c2bd411dad050f668c2674143a162d0f14855c41999b4d18f1982ccc11661db30fb987ccdb72184d18601bc9442f3e508306568797c12220c010fa1858948e7a48514bf082e6c2f361f9b042d823ac39d616eb04f58316c3eb609db0fdd82c1c138e1d5b0b6d82eec3af615070f63859ec3b0e083b0ea38240d0aa21ced2bbb878a42fe20a1d46a88281411721f3976a8879a43aca4cd94f2885763daa31d690bca8fc44f0558d51860087c543b2a0c9d0eb482ac4f05617c1045c615479ca21f15054a8765562a20cb10f4e825a43c52311f04c76c5462e3ac151045cbb944154609cce0a8c55c43ae249510f149e0ac3ad19e518fd087cb3dca30c010510878d39ca3099d05028287411721f390f14855c534a217950ad48a52464ce08d90a7266946180209a5144f85e64144209ccf928c23b548a2bc514888826543b2a0a4d24289678d2fc1bc5185269dd543ed60aeb047585bac2bf609870b2d82c343d3a09511844691463cbe0cad31d3945c4b6ddb8518fca8259c3aee1daf0bf78787c3bde0c0306569737ba0a3bd9104feb01441806c490e028c30053f220a9104c88300ded219f918fce87b8d6f22083d064982a4d2221b791860087e7557221e5504aa876bc2fde9b91060185bbbb723304961c866e46109a342905ba6ae461806939159c89c18c113db391c94885ebdd62193918fbb9febc162258a2e1c8c58c485320ad138d16f6463dc6c91170c8879b42dce0b57057b85bdc2cde0bef0bf782d7c2ebe1f5f046f8317c133a09870ec3823ac2dd61f6b0e7db46456522089ee8c8c213480ca57e2f0c8c30052d220a9104c882c9c154e0a670ab382f9c182e1ce75948bda462ece09d504268d6832d23ac910f128565c3cee15770ad7876bc16de176f0a77873bc14de92910bd7aca46f4fe0cad3adb64a46109a0b9d04c38761c11d616eb0fb587e1c39f640653a916b24618021f9d7b88b7c458922a8910f2a82554c7de16eee248c7e743dc60a230f118267cee46084d5bd06a24618021f9d758882e0418820bdd0fbb9febc13aa26a10b7587dec3b6a614eef88c7e743dc60b030f8185a7c109a4ccafb88c7e74176ae711041ea4443ce23fb11060c875dc101eeb10fd88f8c443f2a0b770a8fbac46149a6ab7788885baccb161f9b0b4a99dbc3c91e311ca8882934d56e0b9d239185bac130e15870fcd8741c11d61ceb062d877ec2e8e5feaca88c2f0c2bae08ef0f6f8557c195a63a7279896dbb322316070e83855341599c9118af387f9cd519f11185269dd54df920b9cc888c7e743dc61fdd058187c0c149a491adf08c29350c21de119ac4826733c231ee30409853b4ef860a1d0f1487694c151d6118b7187b9418ca50530ff1718462d5a45d6c308c7e743dc60bc305118588c3c4609230b898205c2bae080f04778547c3dbe0add0aee8304c1226fbe104cfaff8548220a051a4085bac18061f9b3adb85ab4b6c609b6d208c3004132a1d9506019d6dc2d5a0cad04db8557c2c926c71239e82e6c143a0cb10558823ac160e29490ed085cb37fc30a0569a08300ceb6e16ad0656826dc2abee7e104caa5f8690a27304f3f0cd2042dd60aeb0b129cc13f7c30bb547a0826dd1f421f7168b0a178411f61cfb047585bac2a360c5b044d8761d3bc2d0a10f148765450b19de18600827252bc209a137c385cc43b2a1ea905ce6578652921731055887fe42fa185e1d970b2784140a3481150f85bac3a0eaec0e4f0f078418d216690ece82e1c13d60c9b0502832c383c30c010f148316c14b6165b0475873ac2dd6161b0b8d8261c2b360aeb0ece82e7555c209810bd082684df0e17750b9883015ef41aae18600854243a82092d1f446cb8617a61f15054a826543b2a08255c70823ac2e360907065882ac4df0e0c697c70878a414b61ceb0e8d8566c1376090930e585f43f1c308a957606e38618021f6b04cd8316c13b60a3b0b9d87aec160e08c747b0878a5dec21d4114a482ac43e361ceb0a83ba883dec31f430ba18f1e4e68d8f618400825243b520c690b34832c43e36089b0e7585bac2a7615070ba387f6d9ac21e210b04828242abe16af05568fd6490de17ab0f19858cc16e61e8117c887b2410e21d88e6b0c30043a82))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16eb0b2d9435bb1935dc30b758226d86929d490af5823ac3bd60bdb047d8291c3f3a668f0a7a823d43e7215d52b4767d265f220aad05b9878cc2f560ae30e718268c3b462e22f3a4c2ab44e2271a522259ccbc4351bb498b4a87a55c6921f6b0af5823ac3bd608fb052399a3c13aa14f4f1a4db98c2dd6c349844d8596c18020cb1377194c633a930cb1321594c635a93d5490b14ad9231a9314f5047a85754ae51d549f2a485654a9c5e549e2a49c18c9ec5c5498eca9538b0a931f9d0f7187ffc16061f03064982a4c39be65e360a4bf9236293173b0f9d823ac39d60a5b4460705263b2a594ac0a4c5e641671fe498476b7c437c931f6b2208859243c92f2410ecab6d031c931e9d05ca85a736c93da49062b876bc3a22d7313f1782e5449926c12dd24c2c442c2dda498f71a81242e4a1f2505cb855dc2f920b13040c9fd4c140a74cb04ca9770c2dd60b1b044d87a1c3b0e5319065885945709208eb047d823b413aa1e9d0bba9832dc84217d0dc24c30043ed61f87482487504cd1e16fb0ad0877ac18761f38c824c7dac3f0e4522d024c30043f3aad89048c85464162e0b810f6e823b413aa1d1153c482e543d2a159517a79b04b4f134e630b7587a6c3fb61ee30502854e4132a162505ce8261c2b0e08eb0e7587bec3bf617470e7a9ba6cd2223cc90529bb6233b131e2d0eb47b6262ee221f0d6c4fd6256b12081927b17d627ab12b589840c9c92bab13672305ca9b04c2dd60aeb3b11616263dc61d870be397efc4d4199898f2485e6c39d615070f63833342d9a14ed05516462614662201064e8771c11d609070b63b7a26154608cccf44c30cc14667862d744c2654514dce898f7192f454111f689d344b6225cd129689f0809737bcd1316250f0b69a2618021f9d7244855043b620bb10bd88745c3c2ed8890b2b829b414920b9b0bcd823ac39d60b070fc38541c3b1ab8890e7182b8c2d4644910a9185b3417aa1d573164878f3c913e8892e6fa6225b112086d059b6e2263b1a3e5eec44c7e34b6dd988985daa4223d11308010bce828642c321e190ebba02242fad9089ae6f829b44e1da08985759d88ccc7d80898b1288a93fe1308011bb785e73be130b1105369e253de130c034784829b43e1d8f09cfd887c3bee13ad315bb8827e42bf20bf90b0a877943fca0c032e6f85ab59612f309458487adb961308374584fc744f129f309d184acc27c612c3093ffe82adbc6137ffd0b0b68c26fffa0c36e184fd02418c2fd098fce829347f5a09110e98854c42e6e1f6b0a7582bac2bd61e370475873ac2dd61deb0aad82f6c3e76165b0be38291d7c12ee09049e85a0c2eaa1e3d066c874e42e320a370b91acfc37c13179d0f1cbd8255c11ee098bceab8262c8608dd24df828dbec131f9d0b7187b8c127a16830baa878f43afa16f90a8a85d943eca86d10f1487a4c3a3a09930ad4828dc3f6249bf0b91957c4153209430ff1859ac3c6609b30b258752ceb5a0a74fa04c2004180278950f1b829342e6e0a377ef8824f42d0617550b91aefc5dbe227a763f885bac3fb64f7f0b8c82664abe208bd0ea0854ac3a560b2b0f10878cc2a660b330b198792c2e961e810fa082b0496da0a74e3f8c249c93ce0c1d20ba6efc63ed60aeb047585bac17b617c727bf85c6567e308bd0a9582cac3c660b330b3585daca17dfdf18bcea77c535e20aeacef8f67c5dbe30c015fb888fbc2dd614db0ec39279c183a86d104ce877441662bad15cf8c2945b5e1d9f18bce85b8c1886164304a1823741856162b0f1982ccc2f561d6b04b587f8c13260b230fb185a8de30216eb0feda3bc7cde21dc76578823ac168e6d2cf378c7b8c3d268571060e87d94acb20986ed78c58243a819af18b7585f1c937e3ae8e578c771c178e08270475873ac3bd6171b049d87cec12b694f15e78c30043f3a2911066c875f413321d410ae89768c3d720b30ca78c30043f3a27a737ca87af411b25f554638763c6183a1f65060087e743c7a4f7f0bbe82df465c209990f968549c3a8209eb065d8f1e37ee30aeb1fd6b2cc33ee315650bca8fc143c521dd17e387ddc61222a070dbb8e09c5da62ac710b93878dc156e1eb704198300cb9be0a4d0b9b82814b67e5ccb0455832ac2d561e330a9985ccc13160c2b0b35874ac16d61f8b493885bac2cb614db0b3d8761c2f8ee9710af282d8c93e285718f718264c3d061e9369388214bd2e3e6710b1ba05c43dca1d43061ba89042aca15310bcabf1c4ce218171d73882454114a17950ab28750c186dae718b7185e94d47e16650ff187a0cacfe613ef338fc9c43dc616430ea18250c93e23bdb061b8264cbcde1e934538c229449f1f27185f2942fc146dd2718eb692bc324e30aeb0fed8feb5b801c2718ea1a890304e30c034e387f1c6143a1e095d688267338e3c9110b569737b58e3ed310b0b731c6194a15cec638c79e4a9160b30da38c282c6cbe160aca38c30143cf1e471852b82ebcabddc4718fc69e9fb08e30c010f71876c4176216570f248d26477127d2705cd832b411d61d570ee396a3b40e35adf64e8701c610322fe336e17fec68b9abfb185cdb6cc410b59fb1840c999dbdf631ef11e2c6bec615d6663ee7d8c300d8c218fb18b4f821342f3db7b18f7185c4c3e2687b15958a06c410bd87b18ec7820050362085f0402af6c413ca17e5060a8f72479d2096b0ab582ccc11661d33047989c44d5ddbdb1d2d8822b4104a95b11bdb830ac12561e33045993a94ea5d95b1bf7589c44aa3da5b1e958b16c6f27e09fd1bdb830ac125676e30f19822cc2dd61db30f99827ec17f627110f188564413aa3be0c0d8e9ac5fd63eeb11bdbb7ac6d71a271137d77bac61856162b0495878cc166608b30ed987dcc3e66f2b0d358c27942fca0c151ee48f3a412d6156b0599822cc3a6608f37958c9c44c385b2b18426b4ac6133e7a7f0a70b0f446651c2b18ec7a0ac799621e8d4e58ab2c410bd9cb185c6a3d04133dacb18ec6af8439963f731057a87f4418021f43430885934133e0c032841832b42abe) (ReplayFast.packedGroup 6 0xc5b052d823ac39d60bdb049d8566c2e0e0b394a38824242efa0a530b9682f7c107e0a3f059f85ffc117e0bff0b5f877fc2b7e15ff0bdf827fc3dfe0aff0a7f87dfc16fe157f0f3f821fc177e09bf055f87cfda9321fdf0ea68777c127e1d3f0b9f878fc197e163f0f5f8577c3b7e17290fdfa7266187e0a7f0b7f825fc39fe1d7f047f85dfba9330949063f859fc12fe1fbf0ebf876fc2efe1ebf047f832fc39fe173f0b7f854fc187e1e3f0b94858fc2bbda09986008261c2b0e08eb0e758316c2e761d5b24bf85be39e3314ed0e7687474ef361dd30f138549c39d609eb052d832ec3c521dd10b7c66c6618021dc705e385f1c104e08eb0e7585bac3bd6171b0aad8261c11b60aeb7d0c6f46618020b0b0b8587c2c3c6615330599830ac2cd61fab0bb5bc6042dd60aeb0623b38657233179d0fce85b8d48321f630b5182e8c2b4608dd0ff1824f413261e3d3bcd82d0dcde1fe19cf0c85bac2f8ea218cf0cc300415d6a219670cc771c178e08270475873ac3bd6171b0aad8261c11b6fa1984adbc86439da1d1d0f14aa8663ba21d695cf882cc3e4330c0104ce828743c52e2198f288f7b3443316e3620c830ac2c561e33059985eac3ad6096b520c87d8de83316a30ad187f8c13260c43737869066c3be16e2e20cc5e757032f8198b918eba3703316c30b718310c12869fe90b258792c2a961e330a9985ccc2cd60b6b063587f8c3ec609930b51b9bc33fd308010bce8590c11ba1755053a82cd4111a1e81054c85614117a0ac105958a9246241dbe9feb489f8b37d3b3e90ac6acc24429e3f4915db89d3b67d31f15054a828cc44021dc705e385f1caf7e08eb0e7585bac17b6093b05a387cec15d648a6daf4c5e8dabd308013537976b43d01a5e9de7485c9c2c2e09b70f93878dc2d6e1fd70f0b874dd1a525cdf1fb785634f4fee2e90b9b96cfc140a8ae9581487b14d09e0a372e65822ac195616ab0f19854cc2e66166b05b587e2dac221d4351208feb415d616eb78c0b2ba6154a49f0c574c88042f8e16eb05758feb4eefde2e9852691c8d85d30a051fd69f16ca0fdbce98600bdda51ad209410aa085ac43b620bb10e938765c3dae0bd70ac6821b4f4fecf6905268255cb99608ab0655878cc2a661625204382444140a0c2b0e95b28c381d31ee305cd87e6c618208eb0b75830743b8e2b1ee7b4c589412228470fbb4c30042c821e41054885a443d2217e7050b87e74140a1625048882cc42e361f1b044d823ac39d616eb0b9d87e1c2a761fdb0ea190773fad31ee30b8d8326c11d609eb0ee382e1c8d1d8d69e634bf1a54ad28a690fcb826bd8ad1a5698ac6b24438ad30c010fcea29a412aa1d550b1e8787c2f020a410b6e8777588e275b70456ae1442c4a1f430502824450652a32914c085bac3f361edb0eed87f6c2a8e68552fc8859241206095b0604822e43bd615d90bcc8209c86da265513a7629a62b1af5290456830043f3a16257698854642fee22a0fe34c7e74187a0a3d0436824443fa28610e634c7e743dc61e8d7814a81a4187a0a3d05118588c3c4609230aeb823bc15ba15dd3d3f98e9c115a09115834c5894140ac2b0c834c26543b2ac2b0d034e6ea527520995110082a743b8e08272e6f823ac3bd60cad05cd8256df7520c010fce879543aaa16dd48c47eea7a7a21cf7048897e4337531f9d0fee820f415ae1d6f3d3f98e9c115aed30c9d4e0ea412ee09af0436bb4c307530c010fceb26a4123215190a8b87b7417ba7a7f31d3822b4195a1cf70b128281412221539342aae6a6107616eb04f58596c10b65f90e4d4c30043f3acd290f2a825543aaa0a410b6e877755a5208ad5c288293413de5ccb38da822ac19561e330a99859ac16d616250502824450652a3294c54825e505520c5b052d8596c11d61ceb0b7582e6c2bb668550b24830242bb182a98fa197e441736179b042d823ac39d609eb04ed82c1c2a0e083b0ea38240c3e7215d9060485cb43a5a1d1d7668662a6149e09cf0be285c3d765217a50ab285d943eca152f6f9482e6c11d60c5b2acaa6623be5316e30f7185924bf221f710b2d8256c2dd61deb342a8209c3f321e9305a28264c4109bb298f7185e54114a15a52f9f8a6b43d2616eb041387e6c3bd6e32984ad97e4346530c7b5e94859eb065309870ec3af4a611d616eb062d87e6cbf21ad2984369737b9a53ed314694c22b5ea531fd131d36d4a614ae0b67059b85a7c2cae1f770b778267c2f5e176705d787fa56c520bf9771489ca542526bd17b44822b5f851a1298f46b91c418c216253c4a9af44115af688f714c88042f8e16eb05758a894b5bdb6298502b88a5e452099511008771c2f8e0827047585bac3bd60b9b05758256ceeaa6a1ef914c58952d1208ad04889e08bc4531e8d6614822b53852fc298b129e254c1aa72aece14c8804b5be60d50be3730a61222555f110087c3c8abe4f1b393d790a6115acd30d214ea0a42ec617ab04358d8e43c660b3305b0a8f43505308ad0b56bb4c43d6df029d69882d9b60530c0367d898e9c115aed311fb7bdc24e55e44d30b75941fc2e6e5ccb0455832ac3c6615330615874ad24e1e7c9863d859ec11d616eb0fb587e1c3fb69bc99fd6958fbd7931fad4fd86af27de12df08e5e4e15242f3d8bc986268f79be79316a318ec875a3a7936cad047c64f26180215d10ee887505a9921e28fee4c7ffde9920b9eeee4c5e3439d2deb0f6e4c7ffc2c4a0c25065b822bc3f9e0aad20a9657263ffebec9065b828156392c0413e14992bc11f60afb0475827ac18b6085b364d6c7263ed608eb05cdb01042c92db410f24607263bd60a4733476fb263ffe098d2e659772cb67e0cab0b55854cc2e660b6b0fc582815b5920c25045787f3d7593505324f876b263f3a5dc30b758226c2cb6ecc90fb5857ac11d61deb05ed823ec148e668f045c823d429ea1fbd2b947b3263ffeacc9923c935439993683f3365633263d2ae4c8fa64eed254991b4c98bfc9a39ba99309ed05b890da3c99315954264693268546d8c94264d770df193)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb559fc7041618021f9d0a8c8746418823e2905ed820ec11d609eb04cd8316c2e76085b047c96d8cbf221dd105847e816baaa3116dd02d0fc528e216eb0a9d87f6c39d615390f8d829ec16621f790bca7881611e65b3f0459855ac7b91fc05845485dc3780b0c2b0b15878cc166608ab04b58f724b995f405ae65822ac195616ab0f19854cc2e660c2b7c02c2dac3f16179d0b21927c411ba0aa50f91979bbe00b1eb9059c6c016129286d10ed4877443d921d69063887dc41311bff98a989f98bbff322012f45acfa3dff3179504d2878a43ba28bf90598829441772d24112e4822e38ff30a4d21458c1bce4f5bbf9960b877443b3a0b9d060eb1f6397f30bc52ae662fe6bd9a3204f9fcc5d94b8b1b3f9840085e743ffe08330601adbe418320a190b0c87864114e0aa70e8b859dc3cee1d77057b87bdc2bee1df70ffb8203c1032d1f90beb820942d5a0a050adb9cb0c132a72b359f4888c3a3f3170940fc85635c85221b94044607e613f215f90ff282444176e15b70b1288a9567d208ad64e86dbe62f3a16e30fffbd3e4178617c30fe185f8c3fce0c1704eb8775c181e14ef0e8f87d7c13be0adf767c87adc3fd2dcf93adb822b5a1f24484ee7cc2fe43f1aa428f67cc20942d5a546b040c9737be9f31fff707c8540c17ce16d705fb82dbc2c3e0b5f0f6f8537d51f2ceb9055b6a3e63fd21fd13adb822b4b10ad0f9ce14bc74540e1e0f98fffb3ae53d72feb950dcbbde410528eb9046b7bde63dc61fff4bdc859b43cda096d0b4982b9c2dce16f70bf78757c2ebe08df0b098744c3fd21fd13adb822b4195a0c5f0ac6bfee43b3e0a050fcea69e42bf2154f0547824442c4af3d104ce87c54152a81790fb5853ac11d61ceb05cd82f6c2af609070b6385dec2e0e15c70b24830241012a1790a6e8a445dca2de88d0bcc798c2b6a152cc0bcc3004e60a0b9b0bcd8216c11d61ceb04f585cec3f0e08c70a9d85d1c10766d2d5a64919b4ccfe1d410ae8ad30334f35b3f0b129732c11560cab0b55878cc2a6617330488859ac16d61f8b79e899374133a0a952a38a41e41736179b042d823ac39d609eb0fb58206c14761f870a9d85d1c10766d2d783cbf8054482d6110be77c1e612f20ab9591882a3b20f31649060487cbc2f9ed61161387fee6149a1e9d04c38761c11d616eb0fb587e6ceeaa73050b4a92e4b2f731fff475c8737c2dbe1ee704f3827dc12de081f5b5c9d6dc2fd208ad06568297c140a09110b12921448e7a97e105cd85e6c3f3608eb0e7585bac18b60a3b0ead8201c3ffe4d510fa1891e43c9aa9b905988774527921e29054a9e66353730c010b288554412a21d41065c878a42eca5aacd0dcc7ffc196e08b7475c7fae63ffe166f475c879bb3d731fff05aba3ae43eadceb98fe8b3ec31d73b529040cb5ae36d730bf9623875ae63dc6df390f1282c942e4a1f2506338599c2b2e0b970abb876bc2ede1cef0ee485f243c260b13049b821b4eb461fd131d3832b414de09110fcebfce4132a158d5898857e4109e1d0f2d56a42e43ed614eb0af5823ac39d61deb05ed824ec3e760a4731968566493320c78c85cc3004e60a1d410bcd8df04dc59ff398b12bf8c4a799df398fce87b8d4bd209f90afc82fe4142a16e50ef287f95fa72f939061e828f4144616230f118248c102e0a1705eb823bc15ba15dd04db98e9c3b1e09110456858950561fd398fce87b8c3fba083d058185c0c110617e70f6b8737413ba16b731d382444115a1625330e7e4e618021f9d0f71aef643caa09550eaa8759c18ae09af0b6e877743a6e75b7052785c3c115a16250488ae14486daa3294194adf65687208ed0a76873b413de1e930fb283074139e9c39451c97e443c521dd10bf88b29314730c5b052d8596c11d61ceb0b7582e6c2e0e68552db1854b43f325deece1cc322c15161e330a99875ac3cd65f3eda1cc7b8c3e86099d060e828743d2615a50bca855942a5ef7d90f148316c11d60b9b05ed8241c128e1e4904668240c3f621523045c8273c2e3215850585878cc1916166b6f947df663ca2656edbecc771c104e08eb0ef582e6dc651c7d98f71853b439da2088ddece34a5c7b2d3d979ecbddc42e4e1617476c7cf662e220b27476c74f66194e1517476c78f6618021db105d885ec43b0208410f0b8225c2e2e408731d3b3da42c4a0b9b0bcd87e6c195a0a4d0475873ac2dd61d5705bd82c1c3b8e16270ebd8541c144e167b1100bfb642a2a29ad060e9c9153a61fed98f7185e543eca1e930a769bca43c6a0cccc76cc30043f3acad90a8c85a9c3dba0bdd0feb9737c2c4a091106568f8a4d0aab9a90e7b72b6618021f9d726c82a442d221e910f938769c134e1625048882cc42e361f1b044d823ac39d616eb0b9d87e1c2a761fdb2f6e79366b9beff590630824447f5a0c371fb79134c29d60aeb0f46854c439d616eb0f9d85f1c4402fd090e8a828e4fcc5ff59d038878dc186e08371fb7a6fa4132a1d15044a83094d09e57d7051b856342e6edbe95e8ca6c6506b216330e9987ccc3c660b33045985eac3ad6096b0495942fc7852b918c1acc5b8dfc321fb5043ab95641856162b0f1982ccc3ad6096b520cbd06540b1e5598bcebe0657cb1c55984ce8261c2b0e0b870475873ac13d60c5b0fad854ec1936fe590f148794499360b311e0085de54131fe59d50c830037cb3179d0fcea81642d460ba3046e824f534b214ed0e8e9de6c18861dd3678c8789c19b21ceb0423878f334b31f9d742c87dac29d60aeb0af5823ac39d616eb0ef58556c130e1f3b0b2d8291c133a1e3d0bf683074143a0cd93bcd878a4188616f904c9824a43ca215a9046898db43f6208450b427a16780b21f870623823ac2dd6171b0aad8261c2cb6f218d02cde965abd1c0598400830041292179d0fce85b8c3dc616a305d18568c11ba093d0b41878f419b20c43678ca8264133a17ed060e82874ef3609930ff1859ac3cd61e330a99854ac151608bd0b8c82a643d021e210e90824842a421d410bef87914c6da0a510582824a43c52) (ReplayFast.packedGroup 6 0x8e2c7b2c7e743dc60c3d05118588c3c460923056e85774182609130aaf8267c135a164d47d072d96100209490b7185e243b121f410f4087485aaca1ce50632821943fc61ec9063882ca42c0a741104b1ad59611860852eab2cfea52acb09490b718dedc18560a2b0b15878cc2a660b330b398762c2f560a8b0fb9825ac122a2301065287f8c5b6e1ec8c0b2d67643b11fe658b7187f8c114615a304717b9963e3637c1233673996d4de32e917fb7d9963a227b3edb32c300574ca1f9ccb32c30043f3a1d1114c085bac15d6ba658fed873ec188e538ef532c30043f3a1fff048c854642d4e0b170abb85bdc13ee17f70507a519413faa1050fbb87eb5574a16950f4a92d4cb4a22721059c65197374a74310419a84143eeebba57dd2aae94184a0877053b8263510cb5dcb71029732c11560cab0b55878cc2a6617330b3582dac3f16d6112829924fca645cfa5a21f822ac195616ab0f19854cc2e660b6b0fc59414c5be1fba5bfd7b8e93774b1fd70b12aae93374ba1050fd687ddb574bd3a50eca828cc1866a1053a4f74e9610325ca3625278e976c9208f6d1d2c7e743dc61f430529826f42f05dda5bb68830033b4b16570502b12935b4b0c710f947369616220cb6c6d2c53c4ff91f5a58558832c464ce5b9350a0796963ffe1709635287a34189a0b9f2d9f854442fd2c0410502b0695234aafb1675291653234b1fff0457af9043f9dc1a584a487ffc12521ec95752822bc10cac270d752d60a59d4b0b9b042d823ac13d61f6b0fc3820eccd1e563ee352ef2942c4a0b11239e82815354b0ab10658aca943c9216496da08dee3654b0b9b042d823ac13d61f6b0fc382beccd1ea140de52e8cc42cb616eb0575901951991cca597c8a7713194b1fff50828327b694b6c13213275296154a0b2313b3792963fae0911564271297e38a0c617ae2b22943d5e09af5082ab714175dc8a58400820cd414a16810ebba84155b8a1776d052c5e753e4a0b5d0e8fa84155b8a1e9ecf92c5e756e4a1d5d0b0fa84155b8a0a9edb92c7445350a93256592aac95f64adb250f777ec97420a9b250b8f76c96149a748acd92c23b4149a758ad592c2bd56649cb25840083205420a0b66d992f0c9417f2cbc4c992c20041502a105052b70c963bb2cd250f3382bbc12220c030a9b85ab4db15cd258bce87e75420a0b67052b824447f5a0b370fb5853ac15d615eb0412823ac39d616eb0ef5831ec130e08db0f9d8596c2f8e72af0523826342a62f0252e6f82ab49f7ec4250afc828542dca1de50b27a7dc43a5e15cf24dfbb0942cd61e6b0f19854cc2f561d6b04158250d578a702306218590c11ba093d0b91878f4dd7e0cd904949ee542df1ec25f8c0875ac16d61e330a9982dcc3ce6fa85060e87d956009c425ad9f9732cbb9608ab0f19859aca6aa9f710e97bd0142b9df0258bfe8dedc1856162b0f15824ac3c660b330b99822cc2ce60bf305858762c3ad61f7304b58742c3e662f914ee287c7d378a53550f87bed15b68a15cecde2c7795e30215ced5e2c2c8d0ae1cbc58bc69488cc5de37b70615858ac12561e330599822cc3b661f730f99952bb3b8b0aad3db987e235b8b164d36e18c8c4e55df5c585bba841496a5d5c5ae65af014131a69a51927822ac1956b4710f19854cc3fe61dab0bf982d2d9991f1c5d0e282ddd420a1f770b269cfbb438b08014f6285a043aeea1054fd885ddb3d8b08010bceaaa15350a1fd146628215418aa091f0577820cc1806ccc5041285ab5b98a15f9062782c3d8ff21eef0f6782e3418ea164b0aa5878cc2e66166b06359f01415c5dcc5afe182c3c171a47d70f777331793a21536c662c20cd420a0a9f05b38295c3d3e0baf54a294d5412f257d72fbbb6a14104a1dd904c687c3c2b9ed34504fe85ff46f6e4ad70615858ac3c5616eb0f1982ccc2e66167b0be382fcc16161d8b0eb587dcc12d61d0b17c8b6d15f68b09154538bea13b68b16e30bd287395ac2229ad1b538754c5a6245d8e9a2c7e74b9be5ccb2ee5b88149f7e08ab065585aac3c6615330b998262c2cd60b6b0fc5a65142f4ad611351f874bc2dd61f59256b9b9fcdf299945848a82a94b0d1a9458fce857e4142a16e50ef287f942c9e5f770f8795f5c2b9eda8544c29737c9f7e0aad6df4826353b0aba4576f887dac2bd608eb0ef582f6c148e468d045c6e917570ad0450b35879ac12d61e330a9982ccc161617ab0eb5820ac17561d3304a1820041802179d06218590c11ba093d0b9187d8c3f46e8450b7582bac3fb64f7f0b8c826642b0a1d4105389af1bd08b165b0ec396f5d0ae2702304949bafba08b16e30f71a3e142dd6167b04a187f8c13261e930fb285e54188609a52deb63e1615d61fdb0f838311c128616e30f7187f8c13261e930bce8310c2c86482b6c786ae163f3a1dc705e385f1c11d61ceb0b7585c6c17b61f3b05758311d79e238596578676162dc60c2b0b15878cc166617ab0eb5825ade30216eb057587f6c95ae09430ff18264c16461f63062185a8d1de189858b71827f46f6e4ad70615858ac3c5616eb0f1982ccc2e661d870be382fcc161617ab0eb5825ac3a16fa850ea997cfc3fc61f1f27df8fbdbf50b16e3376687b8bb50be885059b66a163f2aa1050b776aa16176af284e542c3005250a1f9cf942c30043f3a9fb14942c795412aa5d55166470a1617f2178d0e74bfac3790b0af556a47721613321d51264d7b21618e26f6ed642c5e75d10a1d5d05fb8587c3dbe78955082827f4153eabc9256b85bac2cb68b317fd87a2161002e0850b40830643aee080f3211a84142eede085dc82abc143f2a0b772beb9908c3dde0aef05c69308b5e0b0c010fceb2c142a321d1905ee8f8a43fb6083b0b75827ac10b61e490ab88b40498aa1f65608272c176a0a789504fe92b5c2dd6089b0b2d8536c2c7608bb0b3d87a1c3b0e0ac70be39ff75bba2ef0979fcbbfe36a0b0c010fce8795412aa1781508285bbcbaaa614edc82c7e743dc60c3d051e8288c2c461e2304918205c2a3e0add0aeeb0ac3420b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1da90ee882cc42b220a510ea082365de6af2b5167982ab414be16b50b048218410360c1b050d823ac39d616eb05ed8211c1176668f455afc01411f1f2b58bce87b8d416a3cf304c98310c2c8616f9046e85cec3e7608bb049e823ac39d616eb054d8221c2d8e084705e38791d116a177105f682a8ccd1e1e930f5a87bf410c69910c45ac7e743fb60c473347878f42b320b38d05ac5b8c1856162b0f1982ccc29e61f73539a7bcd62dc637b70615858ac3c660b330a7987dcc12d6a7359160831c43e520b6d133c6ecd6deb2b5d50b758226c2cb60b5b0e9d822ec2cf61f470be39435dec69a3358f71855943eb2e9350409b14d43ba21e2904d2abf54d2aa6d2d056982f6c11d60abb0f5d8b3d38a6b1ee3059885be4cc5e16d30adcb3a23d26b0c010fce87b8c3e861e93243a8569418a6afd52336878a43a821dd15bea828242df20bdb0ba1823ac29fa4fc8fb1ac5b8d086ae2350615858ac3c660b330eb587dcc4cf20c010f4182c8c10a61d6d05b688b043b521e2904d2b8863c46b179d5e1a878a5006afc35849e8eba3786b0c010f7185d943ba20b3105288750411b216f9047c856e42f2a16d3385f87a4b086b0c010bce825ac1666162b06218590c11ba093d401a878a42eca1dd10b7c82cc411b25f54c01ac7b8c3e8609a557ea9a55418a61782d7eac3004134a1e512336977336fab0c010bb28774416620a5136569679b0fab179d0fff832dc2c4a72130bf485bac2cb614db0fe7b5b55bdaa0a5f5aeabd754115e17a34aea859ac12d61e33059985eac2c56f8190fb17d7579d4ac994daeac57ad03928b30caeac5b8c2f46267904a487a0c1646eed50fb1878cc3f560b730b7982b2c2a660b6b04298253416da1ec904f887fb410d20a8d241477b56f852668f75aa7bb563ffe15cb0bd587d8c15c617a30f5675b56180209fd4598afec43c9216490ab8878a43ae217650b348b76355ab1fff796a72b563ffeb2d5796ac59343cddb2d58fffaa1542c9a14df0f738279c3eae1ef704b787fbc189a083305cfb1154906216e30fffab40522aa09fd1bdb830ac2c560a050f1982ccc3b1617ab0eb587dcd66aa0cb70bf4858944cf209490fff87a0c154a0b2304298750c16da1d4f0f6492b5c3b5216eb0b2d878a42ae21e4905cd8216c11d609eb0fb587e1c1076b4c8f5aadc84d7f628b310b758596cd935b3558b7187ffc5f221d430ea7af554122a0aa5133c6f5562dc61fff6b08822bc184aa0890fac87ce42dd60bdb0be3823ac15761ebb04829072c2d4626790f7187ffc13260b230f498238c14c60aad052f64556100209490bce85b8cd34a3e5f71029732cc9a608ab065585aac3c6615330b99832cc12161dab0b8582dac3f16945517c882ab5a8aa1ce56b088da9de8aa88550ff193e1416460b6d0fb185a143d921fa328e687a2413821fa90abe825f415421e80fa2ac5b8c13c64554ea2af2ba4122994558fffb9694196da4558501b571388ab166b04b5878cc166608ab0b158dedcb995a8558fff8593415bd88558b7185c2c3cd6787ee82aebe55ae2a089ef02ad9a3d6cca14f50b4a912bc3faa7ae4efcac79241736e5155fd86be571f2aa4950bd763e561066f1950f4685934d7a208197eca87c54152a09950eca828cc44021dc705e385f1c11d61ceb0b7582f6c12760b470f9d82bac3a86519efecae7654166e16256b4a676562e12d69506128573c3a5ed415052685c7d780a5ccb71029772c11560cab0b55878cc2a6617330b35be013932b1e496ed285923e32bc4950b84a9254104a96950b8f82064140a472361748feb49f7e705b2e6f88805a82a9da50612874bbad2b2729625265a5610320a05494a827f5a82a1d2f0612a769444021dc70be3823ac2dd60bdb05758311d37919295ae6f93efc5fc63fad213fb88145f224fbf564a880bca6a9ac95ced2bf5a4184a0cb10ae7874bd9f4abbf90b27692563a86cb14e24af62543d2a1fe96d8a82cdbb12bf665059b858953b4a09110502af9244a925212e84ac30043f3a1fff0f2a825543b5e17ef040fb7c561032694ecf8ac2dbd5229ef158a7abd694760208fac78ac78f43e7216fd047a75c563dc6166d0f36820642c9abc154a8a87a73762b1e956d8ac5654d55ec914f58ac53bc3ebea914e58af8c543b5e17ef2b17874441032ca84f18ae24543a229d14e18ac596c2dd6fd1585758311ccd1e72d6ce8ac7b8d8a2a166d0f36b46054a2a45ff5e0aa5456130ee515a38899a3b4a2b164d287171457ecca1e950aca8d3042cb616eb0b269770b522b08197b3272456172a6c12c48ac7b8c2c5217c905898213c2ff27f53040c859343a1eb615334787e1c148e08eb0ef585c6c2bd629a4db0afa8543ed614eb4598823ac39d6099504c385a1c3b3aca150a8e7a856534a3da15b32728563f3a1f6b0af5823ac3bd608fb05239788b442b668f2f1170857ac229564c10ac5514cf2a0944de0ac74442c9a0a0547248261c3b0e08eb0b7587dad6cc9d41584a4a8b94115a0a031bdb857f42ffa0aad0eb18558c18560a2b0b15878ac3c661533059985ccc2ce60b0b0ec5875ac10160a8b0fb9825ac3a162f9140f2a77943ee20af10a788322465d21ec95ef2979bc122a1d850b42b8f941032f3e504cf874451ec9f3e5c9f2a6a143a22d730c9f2fd9942b9de3e58fce87f742f3e169f47d8a15237bcb1ce5065289fa33bcb08014af2873942a8a0b45372a875643a420988caf2c2004129216e3048a8319410ca1fe30f64a279418e2098936d69bdbb13cb080104a485814e8221d590e90826241652b564c0f2c7e94140a37b70bfe8558c18560a2b0b15878ac3c661533059985ccc3b160a8b0fb98742c122a83310b028d48410320c2f0b17b4b943a22ca857b3274b96129214f1663887b2345cb080104a48dedc2ffa0c2b0515858ac3c56092b0f19854cc166617330459859cc29e61d8b04d585eac3ad60a8b0fb9825ac3a161f3317c8b2d9415e214f10f4087b25feca09154ab285a95fcc9ff658b718739418ca0a4510b987f8c3b26) (ReplayFast.packedGroup 6 0x9b6d316f68b416d21e950ff4b88b4136dda2dd1168217d245a09950ecaa41a4136e1ce90ec6b16c3245b08ed6248788b63b1ab7b0d116f0a1560d209b6c116c593410328610de16c7ffdedeab42d0f128299c3b2e1e6f5d8abd993685b1fff62168305c3baeeb15056f710b63ffe982d05f385b5d3e2a14decc16c20cc3ffe0a056526857e43bf20a150b72877943fcab7cd04f38235c12de168f0ea7aa7d42dd6089b0b2d9435ce8ce67f0dbe6c3005829a95cd054885a443d220c290ed38269c3e6247bf040c85c6c3e36089b064d823ac39d616eb04f585cec3f0e08c70a9d873ecdeb20b873347823d429ea1d15044aa5535f3ea1d9ccae6ee53410320c013bc785ac43b621d270e8b8215c179208970b8b8255dcdea47bf0f0bbab34deb216eb044d822ec2cf61e870ec382ac419621d9d0ac882344131a1ee376669ae642a3a179504e9856e4152e14f9516687d643d2deacd861282a5c3d2ebb4d0558832c42b2208d104c6a8b363f3af4cd0eabbb3342dd61cfb0623a8853d99b1ee30ec385f1cf51e26a0fa66c25243de20aad0bd1a83342dd61d871350876743ada17ed76a687cd4116a77c9059987dcc15e609f30434ab6943d91a0cd8e7d8311ccd1e14f5047a82d54126a271f0f19859cc3a960bcb0bd587624e3b208e306388270c164646fd0ffa6ed362e36089b064d823ac2dd609eb0fc3873ec170e668f047a87674126a17ed7eb48755c3de20aad0bd1bb5364e3e0c2d0f198272c2f56153305158a1db2a9b1f9d0a7c820e419b20c790ade878f3729b1ee305cb85f241626084f0e87aa7d4103216eb5b0a8226ccd1e766314d27053615eade4d0b3382e5d5a91de4d840cab934e496bc84d726c3004152216910f488769c134e6a510b8d87c6c113608eb0e7585bac2e761f870a9d87f6cac0dca4d860087ffd4f1a0a910b4887a44185209e70ac087e05af1a1e9504ca82255ff1a1f310fce85c6c3e36089b064d823ac39d616eb04f582dec3f0e16db0a9d87f6c39f60b87334782e7429ea08f56186857542c1a1db50b3c85bf50291ff8d8f9887c6c19361ceb04f5854ec2e8e0b8705ce94324134dd78d8f988226c2dd697f4d3c6c7ffda3eafb0d0fab8235c3dee096f0ff7aa7d42dd6089b0b2da1235e9921fff05cfbf634196ea3314d527f636104a50d74ac6bd63413fa1fff64c6aaa34115df58d8fffa572599820a5ecac6cbe4416e61f730479878cc166608b30455858ac2ad637b762fa726363ffea48d052f82ab4d99617fd1bdb830ac1456162b0f15824ac3c661533059985ccc116616730ec58212c3a9609ab0bd5875ac13961f7304b585b2c3e66cca504a6bf233551b1f9d7ad2bbc543ed615eb05ea823ac3bd60bdb047d8291d1e29fc8d840087bc42f46c2150ec4820b411c61fcd7f3287d043e1a16d50b869f10b491b1fff650aab323091b1fff0f6287a54184a1625577a87f3c115e0cb75386827f42ffa37b70615858ac3c660b330ec5875ac3ee6096b17c8b0855ac220aad052fa0cc5942a1d4f750a85a3b4e1b1fff76e4a572414bdfb0d8600b97d42d621db105d887f243a2e08570ec0821042b920bc94e86ad92412adc30d8fcea16242dd61cfb0623a35233a1b0af5040cb643444021dc705e3823ac39d6161b0b8d8746c15620cb10fa891efc2fa1d90da63eaa434131af00cd486c200412920a030afe85ff46f6e0c2b0515858ac3c561e330a9982ccc2e66167305f982c2c3b1617ab0eb58202c15161f7304b58742d041a162506128785c152e1e9717c8b58452aca09150ab18329506621ec9410a853c42a0a6354c106c5b8c3dc697f50b758246c1636089b0ec385f1c4d420ab106588767429da1f510be887a4dcdea1d53060e8785c3fc61d5705568fbdc152df00dad9fb0fd43c2e2f915e029f9bc195616ab0a9985ccc16d61f8b7bfa83094152ebac90f4b7dfd72fea16eb0be3bafd32feb1f9d0fed873ec188e668f047a853d43e720bd52b477afd63dc61d8713508767429da1e930ea9830743aae0aad1db770fd61892324905cd85e6c3f3608eb0e7585bac2a361e1b044d87d441962e6f50be8797d713eabb153bc7717d6131a49c2c2fac794c2f05f9f58fce87b8c3e8609d30a7e85d0b53eb0aeb4f7a727d66b761ee2c4fac565c3cee15af682a747d63ffe1d27063387b9d790abb1520c9b244413fa9664cf7ac73ec188ee054d77ac7ffda0aa096f7ee47dbd63ffe1e8d537a8593411ade6f58b12b7e534deb1fff656a827e42bf20a150b0a85b943bca1fe5542aaab542c9a14df0f738279c3eae1ef704b787fbc3a9e168f062682e7d0faa17090fe787ffd766a1e9504ca87454112a0c250457b49d43ed614eb0575857ac11d61ceb0b75877ac2e360a9b0aad82f6c1276090706138566c3e7617070b238331c3c4e165b0be38291ccd1ee57505988564414a21e517e02878a43b528b75455a85e743f3a0cd97e1a878f316eb1f9d0b7187b8c1856162b0f1982ccc29e61f7304b588b0418e21f290eb682db43fc61d530f499d4b4de521eb92f5f795d611a21dd10ae8824c43c5209090494b46d43f3a17190acc878f410face750f6185e743ffe3cf304b58b3cc16660aad0b158297c11ba172335df739d63dc61fff04c987a0c16461e93753a878cc16e66d55116085fb43fda7245052f7a9d616161d6b15538214c3f621d6d0ad4749d6180287b50b8d87c6c113608eb0e7585bac18b61f5b0b9d82dec3f0e1dc70bf5854ec2a0e0c870ba387f6c39f6668f783a877442ba21e290ea0b721413321579059c7c1d6fcc60c010fce87b8c10720cd9046c878f43a821fd50528919b42c421f7551d28560c3b6a1e9305b8878a417da1e1d4ec4823330f6b0c0146daa46d418b60a5b0b2d823ac39d616eb05ed824ec3e760c473347b76d416620a510ea0823651569ddb586008574412621d4104ccb46d31b6b0c010f2882cc42ba21d4104ccbe6d42faa0b710b107e6d617d617eb0ff5823ac39d616eb0fc385f6c3a76668f68dacf004167191b5860087ffc3c52)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f5b9698d8cec45de5d840c859343a22969d4308739761032865cc72ec22b5dd3a0c2b0495826b43c6608b3644e8eedb0cbba79d6636abe54115af61d774e827f5a82a0c2b0b15878ac12561e33059985ccc1166167305858762c2f561f7304b58742c3e662f916a2e82815c8b9d45d861287eb43a5de45df3ce874bc2b9ed79d73e4831856f3a164f256b87d642aca16eb0f9c85f1c17b62201047585e5415761ebb0452824148396373724e685a8c3ee208e30442876236f3bd99d0b7175e773b8a09ad0f8f79e763a22fb9cd3cec76bc2f5e1fad7d967ee762dc61fff6f4ebd875dd3a09fd0bfe830ac2c561e2b0495878cc166617330459859cc16161d8b0bd5875ac3ee6096b0e8587ccc5f22ebc90fe7b2fe5933a08af504485bad333a1d4f6ccef52944241999d8fffa2f2566aa0b9ee4cec2004129216e34ab28739418ca08651b9b87f8c3d9208c10591bb213bd3b1fff1c3b87fbbdd3b37b77b0e6ba761002179d062a859542bdeefb1049765a763ffe1fad0b6f69a763dc61fff05b4a6a743e26a21d0b6f66a763ffe929d057382d5c2cde0bef0eafb4a763f5ad054c94ec7ffdca5a08ad7e4e87eb412ddfc9d8fffa727410321f56ce4ec7ffd993a1fad0f37732763ffe08190f7387fbc196e0833544e822bc2b8a1fcf7b0ea55943f4a50d7618a8753b513bf8c95044722763b6616730f99b9d23613b1fff0b84a3c75fe3a150305afac47429bdff1d8fffa5c743cce17970f5787fbc143ead1cc78ec7ffc3ebe09df588e82b7b2e3b1ee30fffa2c75863a0c930ef382b5c3ade1cdf0536a04741066d61cc58ec7b8c3ffe1713040b8575c11dead1d0b6f70c77ba3a831d857382d5c2cde9e1cee8ec31b5ca599d1d8b8db945447ddad1dca8e829b5223a891d729682fbd8239951d845b874dd4439a51da509ad875a23ac91d4c8eba4759c39991d8588854dbd23b911d7080b4153923b0b110b5b6247614521f27588ec29b5ca59d11d8588826db223b1d67062b82c7dfc39c11d846fa7873023b8fb165e47f877a12a0a6d0e9b7787618da0cb6cf0ec7ffc2eaecfad0eaf738763ffecda4c70ec22b52b59f61d8412b68736c3b0b110f0b75876131ab7accb0ec7ffc193e16ef0b4f8227c2cae099f4076768761066a1053b979fbadf83ab21d04cfbc7b3643b1f9d610e830f5c43b1d11510ec7eb5ca59c21dc63687eb55f29fc1d8fff85b7c12de081f465287445883a972d0615878cc2f56a1010fff9c7643f9dc41d8502874452e5aa01d480e822ac15561e330599821ac15c61ce33739a8403203ba1014fa4b3fb3403b1fff0f4a9435c2cb616eb06238750ccd1e4ad70ea773fb63ffebbed0b35878cc2f563f59143b822bc6cd6a0890b75a17b377db08010fffa67b42f561e3305b98322d994afded0612822bc3de217a33d579e7644e3dfded8fffb17b42dd61fdb0623abec4cd1e08af0f9c92b5c3de217a30fcc99efc3a9dc5ed8fffa17b69aa21fff45e49732c173d99ed8b7182b8c39c63e731952627b62fceca6cf8f6ebdb42dde169f0bd78227c3eee0b674076827e42bf21df905fc828542c2a16e50ef287f942c9e1f0f040c9737d6eda0b1d054e829342e3e8eb90400a8bb4e21e0c2557448573c3a5e518f05788b3ccde1da2ed8bce903dc18c215cf20fb917dc2dd617c70493826b43e3e71d90bd587eac3c66153304858322c15961ecb0615859ac2e16094d0b2182374503617235af48979c3a5e3c0f0ab285a8c82a180edd7caaddb43d1a0a4d0b8fb881508d9af6db1d382fe43f1ac9113d3f6ddb6115ae76d4bb6e8414175de76de4b6827e42bf21df905fc828542c2a16e50ff2a4db5a6da75b70bd782a7dc6d9d36dbadb85bbb26db75b7052b78db6100208193adb87ddc16ce164f0f87a3ae5d2da09ad1ddbae5b4e21e0c2557448573c3a5e518f38ec87bc43a4279cedcb6c573cbfa60c611c677a5b6132a60f759f4725b754da0a570b7785ebc3eee0a9f05b3ba9b42e1208190412828149f5622010ee385f1c104e08eb0b75877ac2e360aeb04ad8feb448f2655f382d8593c4442846d0b8f7a9b610668eb8d536c7f44eb6dca6d860087ffc2c821e4104f3bb1b5c4dba1050fd685d9b84dbbc6d0b26a84142ecdbc6dd08285d9c3a22c42cf636e84152b5a1766e636c5bbd18db1fad684a7d1b7ca5aba490b268206580e25cdf05568555b08db08332c09b41b410521ed70b2bac1b43c2e886d853685445ca59b06dfad6a56b3a0dbbfad0bb385a7c133e089f682abd6b51d71bfadd9d6a6eb5ef5a175f046fb3eb6116e0a6d682a7deb7c202b7adfd96beeb42d6e1fe90a8885935da5aeb2cfdd6e3e55ca5a151104db66eb6145217e7050b87c9c14da15115e166ceb7bb92f5ad5ad687b8df65aadad682a8324c10321d11769682815f359adad8f7187c4c3a22822cfad6c22b5cb59b5ad851485f9d2b5b1d117296796b6104a1ce304d691244776df9ad8fce87b8d1e5a9f2d0b818220c19260a93508285a7c2c9aeb2d17c882094918e09791837ba2b43e2a5ccb522ab1154e36a08ab065585aac3c6615330b9987fcc12160b6b0fc5b4ab4195e55e30b9d87cec11d61ceb0b8d853ac7b5dd2ad84a485e7479e650530b02b52b412521ced0f64883b51c92086546d285fb42afa479536aa752b6a0aa16eb0575a62b42e3608eb062d85cecbf2a1e28cc56ca694131de8add8a482e743b3a55e30e76832bccb1e0aad0f2f828743c520c5b047585c6c4fc6098ecf96f3cb411bea105682a73cb7420ab72cc796e3294176a972cdb96f4155ca5a099ecb96c7ffc39be16df0eafaf0b4193dfb2d8fff825bc2ede1cef44fa7acb62d6ebe4905028263dba5a0b9b0fcd823ac2dd6089b0558832c459321e513c15774b63c9279e30b247b4b63d8a8d2d0b1285adb1a5b17090612830bc195ed4154432794b63f3a1ee30fffaf0b417860a230b118788c12460893040b8285c2bae0bd70407823bc2a3e1edf056e857742dbe822d05fc820cd4c5a1e8d04268217d445a0b690f4a87fa56f62) (ReplayFast.packedGroup 6 0xccb0e99857fc2d0a15850fb187a0413fe1f3d042287e143dfe098905ef85f7c15fe0b21059f853fc107e168d045f87dfc2d7e0b7f0adf855fc2f7e1e7f6a4c821fc3fbe0bbf0ea6826fc3bbe0abf049f87cfc2e7e1d3f065f878fc3d7e163f0edf8577c3f7e16f54e4c6780e3dc609290e76b15642fda0c1d1910b980bac0716f913ac82cc3cc070c01046885744c6da1d410578853c416823820f501c30043dc6b80304758316c3eb6173b0463ad00c3d26667f0a7685be42ba21dd10498875043c521e7905b8960ac1675b4038f718204c183ac5590e76878a4b456ee657f2c6e00e2e36155b049d8261d5faa94710498b800c14b61ceb0f9d9f98bc007f2190f14b27d5fcb21cdb04f5832ecfcc59ffd8fb5853ac15d608eb0e7585bac2e36093b05a387cec2cb649bf6dfea51c412627e62edfec5e743f3a1ee30fa1832f42f061db913d38204c13260b31043e9df0c11a21dd1046e85fb43c52172304949b55447c26ebefafeee7f43ed614eb0475873ac12761f3b043c824c411f1b9fddf7e831e41276153b059d823ac39d609eb062d85cec3e3615870badbc86411f21ced107c6fbf63f3a1f43065e89e9c3afa14f90b9d87cec11d61ceb0b8d8556c130e0b47052d85e0c29daf218ed7ec30043f3a1ee30fff87d0c123215190e8c85a9c162e15770b7b827dc17ee17f7050787b75237a15f90efc82fe42f6e1db7508287ddc96a6164d14c09073d629216eb047c87f6c3ba20b3904fe9a0bc155a1cf77eb482ac43ca21e29062d823ac1276098705a3831e50bea0b9cf7bec7ffd60fa09f90afcbedf42d4e0b170abb85bdc13ee17f70507aae93f6fb1f9d0f7187ffd54fa1fdd058185c0c11060c93054985f9c3dae1cdd04ee8737c2e9e098f36e6820642dd60aeb0fed8551d7ee23fad40be85a7c2c9a306f14d285c6c3e3608eb0e758316c2e76153b68be87c54152a14f9061c831e3a2fbbe7d1e3782be4134a20811330605f63e860bb504816f9f62a2a1765220ba19f411d6171b049dabf5418f21e29061c8296c44be1ceb0f9d619f618b6173b0f148897c3ca20c395d026a9f63ffec27d0b7385d5d64fb17ef0eafa49f611bed71550828227b84fb1fff563e8207d78fba1050fffa5cb43a220c9ed63ec30051d7aca6d060087e7570fa947d8f2a825543b5ec47d858fb7c54176a9a84dc3ee84152b5a17af743ec267c2c9e1f0f040cbc1f7bff2c4a4d83ee46f57f7a807d0a8182f9c2daee0bcc03ee54f413fadfbcdfdec5d7dad79dfbd8600abef42a82c1bcd7dec7e743dc61fff52de87f742e060883054985f9c39be08335082820942d3ed4150657b8ef42c9a81bd0e88828157b7a32311a4078ef63b2a0b950b26874456b7abdbd8600bd694113616eb0fed873ec3e72b16117006d6f629d61ceb0f9d9578c918da5bd8fffa66f413ce0833508282095e1b999bd8600820cd420a08250501ad5742ece1e414ad6646f617eeea64f0dec55041052c1bd8f6bbdaf3037b0c010acab24542dd60aeb0fed873ecec46a5c0c75ec5505ed7ba1054ad68595bad7b1fff0b7385d5c3abe08df435efcaf415ce0b57057b82fbc2fde0b5f0fafa841591b9f2bd8400b72f42d0209170ebb87fdd420a17774436a94f42faddcbd8bceb52f416ba1d1f7a5ea32f7420a1e9efa5ec2ed46b1eeb14ea5ec2005317a1f0106408259d420a0b670419b93753fb998bd8bcea82f43aba0cd70b0fb82f4156ea105443682a7bc17ba105529e682f7be7a0bb54992a84141806d53cef9ec20041292e33d054087ac413621f970f008740414ae953d5d9e8585c14daba4972966ecf6104a1dd9659e878cc185637b6e59ec2acc2ce68e1d2bb28762439d216e0f19ee0cf43f2a0833516e60cf71a7a0aef57cab84042e121dd904198209532b98d3dda9ea94f559b9b53def4ea56b3aa7b59c3629e654f70a7af93cf29ec2ed52b59a53d8419b93738a7b083375ee614f6145289ecfc9ec20cc3ffee13d0b5887e5c16ae1f57056ba841414ae886d2372a10f3c27b0c010fffb58f42a8208290e938745c11ae1ed750828595d10da1e170412baf73ac7b1ee3631e8324ca2e2843ce31ee68f415ee17ef5082b9375a9b99a3d8fffa10f5c47a1d770f7ba84142eee886d041285f5bc47b8c3d4e1e8259cc2660b674436820942e4d9c3dd61ea84152c39ac3d85dab937559b98c3d8fff85b7c103e8ca505dab90f7c9ba0cb70e88b0c73087b1fff681ebbf74122e1d770f7b877dd420a17774436b93742fadd03d840087ffc3e0209670f738779d420ae4dd6592a7f7710da1726f7eef3f743f2eebdce7eec7ffd2fba9bdd75ee87eb43ead97dd8fffbaf742b2e1f57056b8575d420af46d4deee4c95d7bb1fff48ee87e5410ae15af05f787fbc143e151f040cb2774176acddd0f4697f0c2a6e9c290b129488b9bbba9dd045685ab4c44a153760748bf8d385277553982bf5a42d2a1d4305878a694189da9dd8ac690c1393bb0aef0b26828143a2265c33bc7647763ffea105516ea1b743dae1cdf0b4fabb754a3ab09d0b5b6bb762c9ae6dd0f2f82eb59792098d1f2fbb373cdbb0aad0fd69b32d979186dd8fffbab742cae0c9f044fa7373d5bb1fff596e8235c3abee4dd666e6cb7725ba0829710e64b77c9bad4dd666e68b763ffe0c57040f8787c2ddee4dd488e67377c9bab528f66ef88156759acddd28eab47399bb1fff528eb94b55a3ade1cea6ec237d063a089ef26ec7ffc2e120825446e82b9c15ee17ef0eaf82d7c11bec8dde94e8227b11bb26d1786ec7ffd41ba1d770f7bb8377c43a1776d06ec7ffdeaba16df0f73825bc103e0c9f0eecab5742ffa37b70615858ac3c56092b0f1982ccc2e6608b30b3982c2c3b1617ab0fb9825ac3a161f3317c8a757418c2e52d045682815baba0c250fe7b2674115ddd5dd34ebee733abbad0166aeb2fe35abbf61d66aec22b43a22972cfaaec77656abb995d06338259c102e0b67040c85934140a1d110fd69de3b32bb1f9d0f71b3974187a0a230f118224c133ede5d0e74b0a151cba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1dd75611a84142caeb61d72967488e3ffecc23056f87fbc103eac23065bacd0c3ffe972d0a888327b5847170955617308e18021fd1040cae08c3c821567060bbe08d420a886d0bb37e08f2b861f26dc11c30043f3a1dd90502a51f41002179d729ea5f0c10aa0c550ad78247c2a3e0901052e82bbd0d7a15f90b0a87f94189e0b0f783e85895ed861536cbe1e9f0d420a17aed3e1ef70c3d8a09950e8a822542c4a83c3435e857e4142a16150b7287795197a82c3055b82cdc1806cad8c1e1c2f0d058609b6dee1e770d420a099ecee1e1af42bf2a105743e7370e194e096705738779dca7acb24cae1c20042f3a1fff556187e5410aa0c550ab38215c16ee15af05f787fbc143e151f048082975317a09f90afc877e42c2a1fe5062782c3c1032e53d0577bc1f5ed870995060185ab55d1216990bf9854cc3c96ff090b3a82e3418c257d70f776ab0e1802ef7d0f6285a543d2a09950e8a82255b5fae1bd4161c30043ffe8cc30f20828a413ce17e7050bb09b319871fd10fff83095898617ef0eaf85d7d24f9c4c3860087e743ffe88c30f2a825543b5e081f0f0fb11f31187bc7d7fa182dbc2ede1cef505ea84142bf289150bd77fd0e3f3a1ee369a18540c160617030441832bc1066a1050b4f874442c9a348158a485bac15d6ab430ba7857e5a82a843cd5a1c300415f215d11bac8750366870bb5465274d0f420a95ad054f8267c2b9e1d2f505e820cc2bf20a150b72877942c9e1f0f5ca18feb4147214eb0575873ac2dd61f3b5ffcad2937287179d0fce95f5cbeeec68304c6b910db7d29b194a2187dac29d60aeb0af5823ac39d616eb0ef585c6c17b60987046d87cec2cb649bf05238deddc4860b310f28a2ad43c521f99066c828743ad21e3d3be187dc4127a9c39046e82e8c1689e2438bce87b8c11a21dd14368878a42fda0c1d049487a4cdaaa09930f1985eadf0326ebeca21ed60d4885e443a7dfbe60b48870c010fce87b8d363293834dc182ce419b208d90ea0829441662171b0f8d8326c11d61ceb04f58316c3eb6173b0fc385fac2a760b870f1e821e528e216350ebc8560c2c421e9305b88307538721e2979e48cc4b37070bdb0fedb7a0c11d616eb050e87d6c1136fe58c9c1c20e5eb061eb90f28823e42e761f3b0475873ac2e36155b04c38296dc005f5838621b580b6b070c010ae88774412621d4104ccae60df3071ec33c676e60e9f7ede83059c855e410f2093b0a9d82cec11d61ceb04f58316c3e3615870bad878a439daf218ef41c2f6c2fb61fdb0475873ac2dd60c5b0ead8226c3b0e86d10e8ebc8638d070c010bce87e742dc61f4304fe858e412725cdf27dfb6fa4131a9b197afea7ff5d4060cbd0edc89e9c10fa0b7d0ebe85df5ac0608d10ae8877443a820b414f01878a418b60a5b0475873ac168e159b0b83a8e942f0609090b968264c29da1f2d0bf6b980c18e27641040085e742dc6172304a1828fc3fc617ff0b35879ac12d60bff0f19854cc16661dff0b3982c2c2f56) (ReplayFast.packedGroup 4 0x1ef150318dedc145666a30a998202c1516ce64d031c200483ee486f25379c7643b1217ab0538878cc3d020c8b35377de8e18021fff0419b5a8c2bf20a150ef287f952d461d4f0b47874456baafd154e8ea5c8c2dd66a510eba8596c3a7608bb0b3d87d1c158e17c705cf831b4196e85a324f387d942f2a09a50f148774416620a510adcb4f230b470801060087ffc152aa335045787f3d1b6a1e290ed4877456faa0b3105ed8564414a208eb0ea08206c3c4208d9779a8218483ee486f253787dc502c9d6a38fffb90f32d471fff0afc8753c3a22c315286b7ea8e1002179d53918799c2b5e0c1f0a8f8240414ba86bd04fc857e43bf216150ff28313c161e08196f4e82ed4ab8617090b718300d3e46dff94051b1fe43dde1ecf05c6826b5fe1215ef0b258792c2a961e330a9985ccc1216166b0bf985c2c18d62da71f7b8ca9301470c61324598f2c149a1eeecf91c2654184a28a70b4c82fcc3c661ecb04d6aba732e479d1d5aea8a6934e47086d5082b6c8d0d7aa53d04db76c8e3f5a0a9f04cf87b0de3d9cb238fff8287c39bea1050fd685a7b26471f9d0f7187ffd9b86b1230fee820f42a060c93054985f9c3dae0a1f04ef8737d584616b70ff4a84142d3e164d0a8885894140abe494b8e857e42e9e098f239e8a69362471fff409185b9c2eae16f705f7ac9f302471fff5d1185a9c162e157705bb827dc181e91bd5611827e42bf21fd70bdb820642c4a09114f44b929374470c0169118550410ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1fff6db185a0418321d77057b87bdc3beea105706e76d8e10021fff51b182a042a2e1f9705ab87d5c15aea105710e8295b46c71fff46b1825dc3d5e09af0b37879bc3ade976d05dab88731ac71fff4991822b54ac60b774dd2827db4ac71fff5cb18559dc4da09e6dcb1c7ffd12c60857046b87eb5420a1656c4b1c7ffd42c60bef0eafa84143f5a089ed0b1c7ffd6cc61daf040f8787c163e86bd04fc82065350a0bb50e88be8136cc7179d0b7187ffd9646d26305e185f0c3f860c23062e82b7d0d7a1df90b0a877943fca4dd704717498e3ffefaa30a6f85b7c3dce096f0ff787ffc3bb2b343064fa318cf946f7a2c631c7ffc3d8a16250612832dc115e1fcf0419a23742bf20a150b72a84042f46) (ReplayFast.packedGroup 0 0x1002))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 111, 113, 121, 145, 155, 169, 180, 193, 206, 213, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h79, h84, h90, h111, h113, h121, h145, h155, h169, h180, h193, h206, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R2.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b60 b72 b77 b84 b90 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8781f3a079d0dce05cec07381b3a199c099dc03383d3a069c1a9d83ef01ef43778177bc07783b7a0dbc1c9d8327016f41138013b87c703c740e38363b058e0cde80c707477c1a380a3a191d048e008ec3c381c3a061c1a1dc1438043a0c1c09bd806f010741038003bc3fd837da1dec19ed827b007b41dd83d7b83af01bb415d805db0e760676813b063b7e08ec00ed0fb683db01db606bc036d06b60cb6e096c016d0f360736c0cd8357a0a6c026de1c6c0c6d02360c36c10d800da1fac0fadc0f58375a0bac03ad82af076b41b580b5be19ac09ad00d60f56c1d580d5a1aac0aadc0558395a0cac04ad80af062b41158015bc3e581e5a072c0b2d80cb074b41a58325b824b004b43c580c5b0d160516808b070b7f06160e5e832f40858105b00160fe683f301f370de605e687730173619cc09cd0f660366f0d66056680b3073360ccc04cd025e0466e00cc1f4d07a603a6c3698169a034c1d4df06a602a68253005361e4c0e4d0d260526e1c4c0c4d02260c5ec11783f1a0f8c078de1b8c0b8d01c60ec6c0b18331a1e8c0e8dc0d18151a028c00bd8723032340918311bf0446004687c341e180e1b0d86058687430343702860c868243004360e0c1f3d079e0d06f05060106870303036040c080d07fa0dfae0bf403f50efa06fac0be833ea09f41ef5f037a0d7a82bd00bd60cf418f5047a007ae1f7407750dba05bac06e83aea05740975e01740e75033a053ac08e830ea00741fb5c1f680f6a1bb40bb580ed076d41b680e7bfc3368367a0b3d00da0f5ac1568396a1f340f35c0e68366a1d340535864d024d40268067bc3c681c6a06341a35828d008d43868186b810d000d43fa81fab03ea0dea82f500f57c1ba80baa19d500ea0f6ac1da815aa1cd40cd5c31a80eaa1b54035583550255402a83cabc0ca834aa0a54025587150315408a830ab8215001543f281f2b03ca0dca82e500e57e1d9419950f4a82a500a560c9404950c4a044ae00941f15078a038ac3628162a1d140d15e05141915048a008ac3c281c2a06141a15c1428042a0c140415820507f941fc80fcbe0be41de502f20cf2c13c803ca1ee406e5c35c809ca08e41f6586d902d9406c83acbc1ac80aca1964096580590399434c814cb80990719408c830cb04320fd283e901e97f0dd205d280e941b48334b04d200d287a902a970152065281290629608a400a50f920792f0392059280c9034960524192500920f12e0e241a2505120112c1848084a08240025f0fe207e281f106f160bc403c50ee206e2e05c419c504e200e2c3d881d8a06c41cc5e04c418c504620062c3e883a7a0f440345c0a88328a094401458791039140c88348bf052201228311410880f0b0dc205c280e10661704c200c287a103a1606841a8505420142f0642024286210221600841f050d820582e03041d0506820282c3208120a0d3c0e05f0d0205028081070160c041ff903fc0dfce0bf803f90efc02fcc33f013f21ef80ef9e06f81af9057c017cc39f019f204f818f9c11f001f21f780f7981de06de416f03af3fe0d7805790cbc825e005e61e780e79033c053ce02781c79063c023cc30f000f21fb807b9e1bb803b90edc029ec137003721eb80eb9c0d7035720ab802b9872e032e409703173e08b800b90f9c83ce02ce61d380d39049c009ce1e380e39031c0e1cc1870087208381fd9e0fd807d905ec01ecc3bb01bb219d809d9c03b01db206d80ad980b60736419b009b3f0c6c046c803643eb01eb303ac0dac80d60156704ac072c8196069660a5802590e2c0c9ef022c002c87e603e6603981d9906cc02cce1998099900cc0f4cc12781d3202981c99f004c0f8c83c601c660b1803190e8c068ce013c0519070c0e0cc3c781bd219e809e9e01e81ee903740d74c05d039d20ce804e9c01d01c7a07681b6982da075a41ad00ad3f805a039a40cd20a680269831a011a430d010d3801a018f43f50175301d40ed4816a006a787aa03aa40d50355305540154872a032a700540f9483ca068f60a3c032902940094f878a018a4345014530e140614810a020a70fe407e481f200f261dc80dc902e40ce4f04e400e487b203b2606c81ac901640e64e18c808c900640fa4c1e900e921b480b49f80d2035240a9201481e4983920192434901493809207124189008930c240424801203e2781e206e24171007130ec406c481620662704c400c487a203a2606881a8905440144f87220622411103e130784038486c202c2701840e848342014261908090900840f04f03040d048282008261c080c0902040404e00081ff103f80df8c17e007e20df005f1fe19f009f100f887bc03bc606f01af105780178e1cf00cf102780c78c11e001e21f700f71e07701b7105b80eb8c1ae00ae219700971c02e01ce21a700271871c031c408e030e3e087007b10dd80ed8c1b600b6219b009b1c03601d621cb004b1862c022c401600e63c3660166203301d31834c014c432601263804c078c41c600c630d180518808c030c7e04300831001887f401f461bd00dd102e80ce8e09d001d105680168c19a009a208d000d1e1b500b5101a80ea8c1aa00aa219500951c3ca01ca21a500c5181140614410a000a3e1f900f9103c80dc8c1720072205901991c03203d220e900c918124022441e203623c3a201a2205100111808f078441c203423808401044102000230ff007f081f803787f0cf004f0807843dc01dc30370017087380338702700c708238003861c3c0c3d05b001b0f06b002b08658025861e600e6103300d30e0a6002610e300630c08c030c200601ba1f05d001d081680668601a01ea107500e50e0ca004a104500050c3e401e4207201b21e0b201d2106900290c124002421e200e21c0c4034420a20022183080108410400043f0fe00de082f0407803b830ce004e0807007b070760036082b000b061cc00cc10c600460f00600fa081d002d0603401d4106a00ca0e014006410d200120c3880188204400841f00200fc083e001e060b80038106c002c0e1e800e8103400d40c0500390204801881e0f0003010e800680c0a00320209001e01c1c000c020a00020187000300410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b07758326c18b6085b04648354418e20e29067682e224a930839071c8a52617ba090298a4c21441a6121498600828b417120d890bf68370418120b4d06ba489261d820b589e24c29ac16d60e6b07b587fac1f360d310528823227f130f6305b58ab441ed6096d07cd82d1c4d8221b104644b62678e208009ac4c20041ac223089cc4c2de41d09298985b882e94150921898639839cc13a6083306f983b2c67e209589944c320c1539228985d58cdc27913081d051e8226269130dd31244c2f4c13e53889876983f4c146609d30419838cc10560bab06e58cdc45e41330995508256246130c6104c04f426100209810470894261da609d304994a42618e60e489884c29ac16d60e6b07b58326c1f3626c105c483f24119122098464825b443612c09840082b2c13960dcb05e9830cc1c660d0b0405828cc13020b79047882a1267e3081d063e8ddc27be30c55065d826ec1cd60ceb1ed88286c1a6121f185f98d5c419112ef1846e824f4153926f1845982acc13a60e3304d5838ac4ee12cf186008307416d20f6905ac4a3c6175a3f709878c8904175520f187c8838a27ee30f6d06f64bdc61c9a08cc9bb8c39f41539277199b882d0a76e30fd304c04adc643620e2899b8c2d8c16a624409eb8c29b41a512d7186b8826026ae30c3307d9495c61d3208b89cb8c3cd41301297187c1832e262e308c90768824c27ce308fd066c4b9c61a6222910706499c61eda0bec9d38c39441c192a719040835d41ed60d7a9e38c39841f4221d11a488260270e30cbb04dd836ec1cd60ceb07758366c1436088716804aec612da0e1299d8c2e24514220809ed8c300414d60d9b12d8c39041f2208c894d8c31541aca0e1290d8c2eb41c253eb1874d83dac18360d309358c28b4147d3ab187c483ea41b520e489158c371465813cb1864d839ac147534b187b58236c150e3f309458c392c1e960ead0ffa4fcc660c20d5c9798cc28416853731856c8c18476630f7d06ae4acc619d60f069998c36b47941233186008251c168e0e6b07b587fac16d60d311098c31441c813e3185be835725c630e6b04a34d8c61bf20d629318c2004103a0b63058083c0419fa081d054e8ab8419960acb06448274c17a60cf1047883cac165609831d484cf4616c60d630795822ac13a60bd304d5831ac11260ae290e8c2004103a0b6304c0833f451c13ad1847c8291255a30a6b05b5839ac1ed6090705a38f60249a3098319884e34616c60ae30651836ac17a60b2a97a8c358c15ba08ab05e982f2a56a31fff05d38313416cd3d5184ba882841685355185e98392a4aa30eb307958a7841ac531518fff821c4155a0d2504494d94616c609831c208a94642820ae29928c332c70812251879583aac13a60e330639821cc65c20a889828c207419ba08dd06b18de464d420b4293c8c3a2c17a93b91860089b041ed60b6b0720831441a621feb050d839ac19d6094707838ab025d23096b06b583c6a4d230b6b07204ea46194609629548c274c1b65329185e182b8a452331c1040d4f2461ed60b6a9648c2f5418e9349187698274c6121389184c0835c41c913091840e83cac1c7a09629788c207416c60e3d04418258c66230ae307958274c13552d11840e833f416c5251184c083dc41b620e489888c2d8c1da60fd304e9820cc1e560bab04b18c84617260ae29108c2d8c4fc209d30639826ac65c20ae306448804610e60e3307558df861726096293f0c2d8c1b660f2b06448258c65c20b9304b982b8c1c660faa94f0c3f0c10e131e186b183d7415393ee1933082d8a5dc309510ff5834c24dc30e5104644eb861b560ae29570c2a0c7ac132e187c482ea413520e489670c344c15c534e184008218412c209809470c207416c60ed307e9828cc13a60833071983cac17560dcb17304f586103a0b6306d9821cc13a60e330665826ac1d562e61854e8358c4cc309831d30c370c15c52a61862a8c1845f420de907524b186183a0ddd0bee8264a70c30a030ff4828e260c30c1d056c83af416b12fa187b1826b415260b0c9dd0c307453420d5d06cc82d6419b20de9045e83b64197129a1860e828d42fd2090d076e82b626d4309d3066549a864e420caa9d50c2c8c15392aa1861982fca654309d3079548a861c0609929e50c286c40420ceb04d68e2861e0e1fec9450c3dac1d3530a1873a882861456083304254bc86153a1ffd05a149c8610660a2a9d90c860411912b21852f82544109d232187b183e6c1d760b0705a389b04119217ed065482db418aa0e93070949886119e095104df4a88614a20e510527488866b820d310ff58286c1cd60ceb06cd83c1c5d81202187b187fac14360e6b06758366c128e0f0704648384c16da17ec9ae0c30041e4239409ce0c3d941c2529c187298315263830d6b067d487061ca60e129f60c2db41c252ec18464822a42fd926c1858382d1c558322010ff64cb0618020c1d05b48309c1c2e08f7050783f5c1af20811104082d641ed608da93a0c20041f1209810724834841b520fd096a0c3694168a098492a0c2b8472830be107204a50619aa0bf498a0c260c15c5214187658f90610660baa9720c39ac120d364184898384a4c830df11d20c239415512a4184008d0041f112241841983f4a7883080105d08c60268830d6b04ed491061ea60ae29c20c207416c60cfd054182a727f030c690734823226f030c9b074d839ac1ed6094705838f606440217ec96c0c3e2416c60a4905714e6061ea617fd05a14c60614c2098090c0c39ac1b353e81854e826041b960e3305194ea0613a60f2b04b14ca063ffa0df49140c3f243fd93c8185be8336259030e6b07b5829ac1d360e410bf88362241030b4711008cc025e030c0105b583a6c1c820bf106c44cc0618360f9b05838b4061a6209311280c5fb43fda08a9061482322420309d305254f8061cd60a6a9700c2b141afa09589300c34941a8a0d149500c232419a20e409100c90041ec53c018618834e41071340194008260248030cd305698384a50030fd30419839cc1c91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2355116aca35412c622d9079e82b2c49120f18946ac20041e560eab04e9838cc1de60873058c8ad561c420b21064448d56103a0d2304b1834f46d71255585b18302c141609d305e98332c135608ab18d24995610020f890798822c41962088905d983c5c17a60a0b0bfc4a15610020f89134a82a04196208d7174a83c5c138a0c971c6c8ee945b012d9585b1837cc17e609d306198332c13560aab18d24ba5667520f169b4acfaa41e2d2695840083e24514a0c81048883444162208e705008340410920c4914d282c9c103a0b630fff8ba947d4a3ba513d28238c67520bc306928358c1e5608ab065582aac1d5609d305e9820cc18660e3304858362c129608cb0665826cc1416098b072583d2c18d60cb30545828ac16660c4b0439828147aca09e51f728228c1e460e6d107282a727dcb081d0fff82e1415e20909073688394153a0e4318a882a34103a0bf5049e839d41ba920e5840e828742ffa2f5119e88c54419aa09f5045a822327acb31650bfe8e6045ea233d104fa8c54262cb081d054e83c8c5f4a0d1507028322468ca0b4318a8826341b1a08e09a32c207410060bd50521824f417a20c7504704be961bca0e0905c249e9643520b629dd2c207413560bab04e9820cc1e560ecb06b18aa6412c529a584e28229a634b22d90571486965c820d9a9f52c3ee414b12ea585b1837cc17e609d30619826ac15563ca586b18d7e412c534a59e7c82002494b081d06e188ca2514b081d05b183164138a21f916888e8941d5e0baf05bc85fcc3fe6080b04e9820cc18660f2b05d58272c1ac6096307918348c4ef13a2587c48a01465c22bc5057c833e4124a0d63072483cac1d5609d3071985fcc10e60f7905b882222578b0f891ba28d3141a46220507d28258c13a608ab04858332c17a60b85050582dc41c920bb1050283f0c1cbe35d9040e4d31619de0f790bf98202c13a60c3307958272c45b1374585b18e5141ef217f30ff98274c10660f2b05d58ca441ac53945840083e24103a0b6311028274c1da60f7304858332c13560ae3048982f0c1ac608ab065582aac1d560bd30419830cc1c6609b3050583d2c18d60a8b05998312c10e60a0505d883ec41c920ba505b889804170a0c89043c8288c11460f231f828395412aa0f010470831d4131a0d4318a84fc161002081d04c08d384153a0c210bfe834a467a20c6d045683c0c740a0e6b048382fb41bda26050626838fa4c0b082d051f4e8161ec6094705638b5a2440b0db307958358c12c609f9058282222500b0b630639839cc12e609d30419838cc1e561ff307d58358c12c60f791afcc2f0c5f5125f99fc4835b455a129f999808f2445ed121f9840e82d8c76720a1504f282f9419fa2a791dbc829ba79f30db104e482504151124f9840e82d8c1ce609730419838cc1d960fab13bcce98415393b7987c482d8c67520ae304d5836ac1f5609d305e9838cc18160d0b04b985fe417620e4914c483bba54f3080107c482d8c11c638d9067783abc49720f9307118dae445b20ccb056583b2c1b9609d305e9820cc1c660db30605823cc1ce60a330bfc82ec41f6226d907244dae6103a0f2b04558274c17a60ccb050582a741f861ff8925cc207412c60f2b04558274c17a60ccb05058b7643ff13b3987c482d8c5a2220d904718e36419de0eaf128c8274c1da60c7307b98332c65c222d90455832ac1d560bd30419838cc14160a8b04398df642ff20d1505d8831941c9137d987c48207415ca09250724897647d522dd987e18d76611060a9c92ecc200416c60fb104c0835c419120c210429834a24db3098106b88322418420d28916cc20741ac6096307e18388c153938d987d28348c75022868906cc207416c6285904e983b4c199609ab05718cea41d5e0baf1c8c82c946512080107c48370c2ffa0d6317a88cf441156305104fa82b2417a6225104c58d3841e8209d4942cc36cc19160f2b06b18258c773233a905374ee6616c60ae306d582eac1f560bd30419838cc1a160ecb04b98cb841b062298974cc207415ee097706bb8aa661f860f23054e48a661f12271907248bc647e320d1504428222417620a6e9f8cc986414dd2f199574824941d5d2719840e8a62419de0eaf07e18c24415392d1985d68264a6a330d2304b14946640320b629c8cc3e2418e6090b14c4839227c33254106004b8661876093b16f4498661f120ae504928a1a41c9209d305b8836cc1e56363104444a0662ff20bb10724480661e5637e09ff4c20cc195637e09bf4cefa416c527e99ab482d8a77d30c7304b98274c1c660f2b1af44b7a611f20c449af4c258c1f5632109cf4c300412620d310568884c27dd30f8907958894413a60bb114844aba616c60ae304d5836ac13a60bd306458222c14ca0d149874c307411b60a871b984bda61802093118a48eda615a20e4095b4c2d941da20c551e64824c25ad3095307094d5a610560f2b05a18344c1ac5316985a3885a6436226c09f34c37a41c812e69853582dac1cd60f6b065d89b0444d30a29062a4f1a616860d6304b182e4c59c13869852d838a250d30b630485826ac1d0a2fa9869182b8a6f532bb106f649ea61bd20b589dd4c306c1f36317099d4c2f0c5e5236a906b14b6a616c60d35063a82e2c535309d304d5886a61d060ae29f54c358c180a36a9845582f4c14153aa9860082a84114209b89154c300412620d31056883b444b6138a98600824c41a6208a10560839025e530cc505e1834943ff13b298662839da56530a1b159887fb246530e3d054e4f4a615c62141054e4d4a613d20a049294c20741da60a3304e9838cc1716082b06e5831d4168608dd054e4c8a615c6398119444f0a6198a0a6e9614c307413e20a450422836f41d45302987a28228c12c53fc984678c52410a2081b1a20838e257930c01049887fac1cd60a6b072d839041de20aa894e4c2bd41a1931c9919083dac1d360d89079482ca42fda0c55044383bac1b753cc984dd833ac143534c9860683f0249930c1d06ba82af419e930c991008251c1e8e) (ReplayFast.packedGroup 6 0x8050774824241302092106a64b48e15e20b849a91c3a0c7985252385b189d0c19960ecb04e58274c10660c3306798302c1756080b10d4820041a4a0bc306b18298c1afa0a7d045183de45e5237c384028230413d13bc387b18820470e22d4307b58384c16d60f6516de831543fda17ed051482db4404208c917b48ab0e1b360ea50735834ea79870b631421821fc15c609ab05d58274c10660f2b07658397c4e87081d1ea18358c12c60fc31d504f50e6886081c96a1c82041ed60b6b16de87fb45d7a0d9b0727839ac3fd629f89321c348c16e20a630444827e413093c43840e88b6468870a7d043e82a7270873f1d0bf34a10e4c0a0dbe9821c251c168e0f47073583dac1dd61feb05b58216c4551238387c482d8c1a2a2183057183e9418ca0f79140c4860e17862f290531824141ef1268387ad8b3c275070b6306c18b2f411c60913069282f0c1ac60f2b0455832ac1d5609d305e9820cc1c660ed3063983c2c19960a0b0545828ac10e6243d1f018200c151a0b429f01c3e245dfa0c370493828bc65c23bbd068a8d384134a0c2f0747825441a621feb050d839ac19d60d9b04a3826ec44020c550452823244042092904168392414ca092f05d882bc411112efd860082074183a0c83054e82d742ffa33d10456883f41aaa0f55052f8ac845ce120fd855f8caf41ed60b6b19be834c45f7a39e899bec3d8c10861feb040d8286c1cd60d6b06758366c16f60947059d833ec170e09bb078382bd444020e1305f683d9416da0c5504648def4114a0d0306864bef612a20c769bdec25441ca20ea49ddec200444a20c891f7483ec45ae12dbd848383c1c1cd60ceb06cd8286c455121bd977083a3a7d7b0fc31a5e4baf61ec60bad07498ada411912abd85528b462657b0c1b1dd4839441a612cbd929e8d2f6103a0b63159e82b8c13560bab04e9820cc1e560ecb1d9ec8ca412c52b3d840e82d8c11060b93054e8df7412c5253d85b183f0c1ac6313d94d483caa427b0f891970834541b4a086507bc8392417620804911ec2fa41ab93c3d85b18332c135631a4921ec20041f120f31065882012407b0a1b04984ff761f922b2906984df7665420cca93eec3e2416c60fc507bc4cf76103a08730719838f41d56096292eec804416c539dd84008207416c60f15142a8d274154e0997056f83c04163a3d5d1970831cc14e6097304e982f4c1c660f2b04f983eac1ac6096312b68348c15c60bc305d74f5766aba09c506774d576633a2e5d06b183cac13a60ef3062c8a4725cbb0c591e2e4d97673d2081b1e50835ac1b5a0e511c344f17616c60baf05e188e741b4a205d12688258a40bb0b6306918321415c609ab04e9836cc191630f491cec2d8c11322d7504f98258c17a60d231d704c67616c60bb907dc822645aea09f306b18258c17a60baf0691836ac6521349d9b0e8358c1e5609d3063983bcc76393f1d840083e241e6208b104444ec76103a311d069e831644a3a32e106c18b5d24a3b080106808a4761b060898988ec20041f120f3106588da526c3b080107c48fdd4649a21ed0798822c4196208d71bf683c5a703b0db304398274c1c663e4d07558d4626fdb0b6305e1895542ff217e50444836cc10e609d307198332c13560eab18d2487b64f5a2d1104008a9b4164e396d1c768cb841ce621890419838841cc23b709c76c20045eda0e210590887c412b12f6d84008d5b413a60df31700839845b1209811a4482a626adb0ef312b6c360c1531396d8400820741e7a3491048c8258c13020aab07308cc2254db0801040e82f0c1f862d951700838841a7a081d054e82b2c17a609f31b2882a624f5b0a19060c838645a2235ad05e183f0c6de935ad911683794175209a911568274c1be62e0107308a904104e0ea71f968249a455b17f304858f93416f20d2304b18261415560b0919844fcb61ec60df307958b80460520da105b08289c1cce0ba715a8820b453f21feb050d839ac19d60d9b04a383c1c2fda1fed06b688822445b080107c48207416c63ccd0500821244b9a096306428348c1e0a3e4d04e9836cc19160889068a895441e263d2892e6c2d8c1e5608ab06558274c17a608331f2682c2c151608e307d283c941a293ccd84008bd3412c60f2b05558274c18660ed305f98e9325e9b080105b1832141a460f051f268274c1b660c8b0644834541cc20f1304c08853661e20ae29f26c207416c60ccb04d589de2749b098107308b802649b3d0d05938c2d41e2e0d6f040e8ee3465c20c7304e983cac12c60f3d0691893e2771b081d1d4683cf4190a0d2306c18200416c62eb506e182b8c44220dab071082f4c13e608989d46c207412c60f2b0455832ac13a60bd30419826ac1a560a8b1b86836941a7a2d749b86c2d8c1a2a0f1305718f8d47dc208229e86c2f0c1f862d1112aa8dbd4781a2f11040082074153a0acb05e9827cc1e320c990710898c2781b0801040e85f947dea35f504e983cac12c60f3d054e82b2c1d960bd30419827cc1ce60c9906808cb826beb0801063983bcc65c20d01192882c627deb08011c7a83e226deb081d05b18ee9415c60d2304b183cac13a60ccb178882a7271eb0f31065885fe261eb0d1506fc822227eeb081d05b182ee41f720a1504f282f944caa0cfd173a4b5d610020f2b07558274c1c660ef304398ad5411312e75840083e24103a0b631c5a82f0c1b860b1305938c2d45d6a09630795822ac1d5609d305e9838cc1da60c730bf98242c19960b73043982de4153a0985068c82dc4130234a507244bad61002081d079e83214153a0ccb05658274c17a60db304f98c4d2716b3fd5105a8c2d6138a0eae905ac2004103a0b631f1a82b8c13560dab04e982f4c1b660f2b04f98258c1e7a0c85189ac22641c420c889f1ac20741a4609630795822ac13a60bd3077985fcc12160d2b05bc8261411e20899050e8208a7fab0b6314ea82b8c73aa0d2304b183aac1c660873156a8341413f208889ceac8b54103929d5840e836ac774a0bd3146a827cc12c60f3d078c4ab56103a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc9062a4f4ee18020f7d056c8336415d217e917948390417320eae971dc3dac16d638a8931dc3d8c1d760b0705a38315443820dec961dc38f41039343b85c48c0ec1b11383b86e4830c2507709f11c6d4c0ee180217f11a6d4ff6e71b60e4097edca7041bd937db85b183d8c1e060b9304a98d90415c53ddb8749821b25bb7081d05d5820cc1d96232894edc3134410131db86008251c168e0f47073583dac1dd60c9b05b58216c17120d891a6dc39041be238db86388232251b70f23106d4c36e5c660962906dcd56c16c53f5b85918248c4a55375b862683dac66013b5b87358321a56b70f8507728361246b709fb07358326a5ab70b4505424d56e4a5608e31a5e4e56e16c63a5b12958238c697a2e3306b183f0c1e2d3a5b840e82d8c143a34bd1dcd8200c1a260d63045582aac17a60c3304c58312c17aa093d063a4ee6e16860a2b0419832ac1ac60bc3078b4d66e103a0f631b0d82094184a0a2506538367c18aa08d3055d835ac13b62e1b1a4d828745e35349b85b1894ac11c634bd1f8d8a02c71153f1b9a79820725e372e1b1a5e8b46c17fa0803058f82e3c12a20e38968dc207416860a2b0419832ac12c60b3d14058bcc25c370cc506d74d86e10020f89040e8f0ac12220d11058883a9c11ce0ce704f3828041a0208d316758287455d60b430615828ac17a6083304c58392c10960cab13b58207416c634bd04b18358c16260b3d0bfa8b24255d70b6313b58d2f41a2624f29675c207476d63f6b054e8332c13a6276b1e954fdae5a163d51182889dae198a0b269db5cd9ac4de20b430515820cc1a660cab1f35820541d8a0ac505e883d827cd70b631bf0894aa6cd7081d05fe8aeac70d60a9d06658274c11660bd1040a8f4aa70d7081d046e85ff41eba2e3316d48358c1e8a0e831bd94aeae103a3f2b046e87ff42ffa0f5d04338289c109a0951069887fac10360e6b06b582dec19f62e3316d482bd41ac60e67068683b141b5a0bc706168f2827e57081d054e8332c13a609331e9583b14158a0f609e95c9fa469792d2b9ac58812a6a570cc507d7494ae5ae620f29c95c2eac15c5292b8741898ac103a2f31073a8b42c54e5262b869a8e22c44e6358b07a2883ca7857081d05b1833f4103a0b6304698ea2c6c963ccb04d582eac13a60833049583cac1d9636cb054e8b5cc11ba17fd07ae83d1410c60b9316d48deca6d97081d05b18287459960e3d1f598218a79970c831a654b32e198a280a9a65c2004103a354b054e8e52c1996252904e98d3846b123c4105c58a02c18ea0cc507a08f2ca6a970b630bfe886a27297081d054e8332c13a6092b07958a12a6c97081d16858d62c40960a9d06658274c1716092b0795839d45097310b069a8fa2a4097081d05b1824f41c7a0883073a82b8c18960d13061982aac10c5358b84d582eac13a6083305c583b2c72653e8b85b18238c4fd20f4511394ea2e71163c2914054ca2e1da60fd304e9820cc1056228905a14e22e1002081d046982d0c5e623d5104158274c1da60ccb059a82a747a170ed51cb84b42e103a17fd046e83d74676609749885c2d8c15c634bd05c983314104608629d05cca2410021ffd066a831d41e1a092105fa825041301280b84008207411a626f3050e8d2f4127a0e3d04b1822ac19560aab05e9820cc1866098b05158312c16860c75040183d0417a926f385b18b5cc41e608e31a5e8207471e634f387ae893ce5c660d629c79c2d8c16863fe90515483ce103a0b63057189fa413a60ccb1f2682a741ac626a11cc04b5ce103a09ab05d58274c1066082b079583b2c63c20b429b39c3a0c7c99267399808a2841b112a73854e8da8417152273840e82d8c6f660a9d056583b2c17a60833059582eac194621b29bd9c20742ffa0f5d1c688218a67670b6305c58312c13a60c3304d582aac15c60b930431486ce59c208629f59c344c10452eb385c5898cc109526b3864183a0c4a652ab384e98cace199632889159c34a41c913cb384008207416c609330745820ac12560f2b07b082d0c12420c75046e82f5410060823043182e4c1c7a25339c1982b8a7267081d04ba8bbc41ce92133854e8220c15c52e338795832ac4c6709d304198332c13560a2b1de94f0ce183a0f63077e837f415713833840e826ac175609d30419820ac1d962f2093e9c206460c13bd3840e82d8c1d06322891e9c8a0417113dd387b183b8c175a267092e9c37247fb939d387b18c10c7382345290e9c39ac3fd638a89769ccec41b120bc91c548ab4e1ec60a1b1010833ac1d2638a09a69c29ac1b362a009c69c3004183a1feb060d839ac1ed60a6b06438236c19b20ad905f4837a41aba085907204954e16d608db066c8c54e15b209991f344f94e1f9a0dcd055b4d94e1caa0955063a4e94e103a0b6304618330c1cc608d31bc84d14e56d20c551ef8826ec15a20ceb101e4fe4e120e3e0116de4de4e140e2b9306b5825aa57270c070503839ac1ad61feb05cd88aa24b2720811c3889d8c1ed60b6b046d83d8c7dc63b13070983d9418aa3f13068383c1c1ad60ceb059d8286c1d4a082906984fc4e3fda17ed051482db443c53b13860083d8c64262cf116de87fb41d262ebd05d6831541b360e6b05f587fac12620d31079c889241ea1321384d687fb4120e0f070735833ac1b360a1b0498834c41da226e097f1c3004183a0843044a8334c44020d471821835ac1ed208e9062e85f6c108e297090f1cab0c11913ee391718b3c46dc72dbd17b487fb43fd62181175e48b8e1ec60e1307b283154114a202116788bda261c70bb505ba4838e18ce17f71ab14bd8e1ed608db167849d8e128e0f47073583bac3fd60907042d8b4026ac7304311008ef0c4d62087f14218397c196e0a7f04698948c1e5608ab07558274c17a60e330769831cc1ee617f304858352c16960ccb0505821cc65c20a4d1ea18ea0c1f7209e505f2820041f12081d1dde8d48c17860c83054e8b5d47e4608a307bc8bca4100a0ee905d88242413020e4906108f5c27e470801169183de45e52) (ReplayFast.packedGroup 6 0xca10618492be18020843052883b64581e09b50650826841f060ab90672823e471f5232f860083d8c3ffe17f10ff88390463b60a6b04b582dac1c260e6b06b583dac12261feb064d8356c1eb60bbb04bd8241c188e08c7045d82e2419ca09b107e4837247b9e0fbe99e7c3664790123cf865a835727b9f0ded136082d34191a28cf05c68cb3a639f081d05b18230c19860c629b67c2d8c103e0adf05ef886a2659f2ccf163083df41ee92ccf860e83574126a0b7d07ba4a33e10fe0f1f053f8397c17ee264f050a82f943fca0a3f072b8319c14de0e4f04268819c7ece0abf057483f0c3ffa0cd515d34993e183a344f06ae8308c589e22a113e94b13e5b4e0abe9a27c2d74509e0f3906184a13e183a2b8f04e9820ac16860bfd155e87f7416b12b8f840e82d8c199609ab10994b63e1ec60c5318c74963e18020cbb164083aea631f0f6312478362419360e9b073583dac15f609fb075d83154591f0e53072682b32491f0c010fff85fc41c820a6b07358f43c1936090705a682e241f920ded07df4f43e18020f631607839ac19360cbb06c4831542fe20e530720825ac11d60d6b0675837ec1df62f709607c300414d60afb04fd839041c9a17f107664ffde190e0a870743839ac1ed60eeb064d83e6c15d6343a96fbce224103935f784e8830c24bef0e4106f68b90414d531f78600839045d220c08977bc7ffc412e0b89064d82a6c1d36099b0735835ac1ed60ceb056d8321c128e0a5b04ed82e1c198e0c1b075d8336c18aa2a770ff28331412de2ea7064683314135e0f6f1d9482ebc1e2e359b14ed821ba54ef0bf71fdb8d25c3ffe2076963bc30741ec60843071c820e419262948903bcb55c12dd3fb7975383234566e0bb91bab8a35c69ae0ef51cdb838a46d6e0a5106c74e6de1ec60bad070983d9413b22bd707474dade183a08430714898ec12263b3706b18270c13262f37074782c0c7b620bdd04cc82d625e6f0c1d07ec8300c7e613b37989e82d8a566f0e5f12eb83c7c5a6d3d379c9982d0a5a6f32d7040e83d8c6c6e0bad07098364c4a560a1d1a734d8de1c52263b07488244c697a30511feb8a0dc101a099304e1893ca506f0a571acd8a76c187d3fd78fff87ff416860c2b05e98a2c257af0c1d042182eb418523ed714a4820e24baf3a5305fe8333c7dae0a5107144fb5e1ec60bad06148384c1c720f6504ec4cb5e11ae359b14ed82cfa59af329712794d35e1ec60caf1fab8333a51af0f6307a783cbc7eaf0f6505288adc26eaf3b571510838a276af0f6305d6836b41c260f6505174b55e1ec61fff04ff82ffc1eae0e9f046f8915c17720b2f05a783d9414a20c310709838a416720c93071c4915e103a0f630fff88a5c1e560cab04e9820cc19960a2b05a18fa5c143a1ffd129583afc169e0d9305a88384c1f5a0e289f4bc3d8c3ffe34bd1c208244c73820b2e994bc2f0c7d79229786b18258c1f862f269a4bc32345d4e1fff05a7829441a6120978fff826c418e20fc906e48cc5c1f7d2b1787b58819a662f0bf7043f829fc1cbe20e712e9831344c2e1fe50662826bc1e2e359b04374985e1e3e25e71a7382ee4142a09e506008b79c1cae0c670727838bc7ece0f6b05b583a6c5e020e4106c483bbc2fe2302906df4b79e103a2ab307954979e16ba38e705f2829bc183a0fc306b1822ac17a60a0b050282ba4597a09131a58898ea69cf0e5717938c36a71cf0a6f07e1893ca61cf359b051f4839e191a25d29fb3c30041f12081d060e8306c160e20670618837b417d208d10568831b41c820a6b0575839ac1dd60c9b0743836241aba0971061e82a7415960ecb05e9820cc11e60e7311594819e18360ddb075d830c410720b39062a4ae9e15ba0a0507e5830cc1c152da7931d8d69e122625a7935982d8a734f0f7d1f184a69e1ec60b0705a38fb041bd92ea787b18326c1d363781073583dac1ca6094710b44b29e1d760dbb07b583bac1d36088711e94829e128e222706a34bc9e183a0f630fff8288c1b8a2ddb18e38297412ba081306ff8909c51760bee9893c362419360e6b06cd82bec13f608c90726835b4159922278735835ac120e0a071fb84909e4b8e2bc71acd83cfc5b8e0b2305bf87fc41b12375b074d4af1e112a2dc705918f91c16fd2dc7906d8331416dd25c7861682dfc6bf60b6e98e3cd41c112a0a9516438eb1a6d8f0b89192383622758f0f6313a3834b4165a2207145d827bc5e8e0b2304bf87fc41b12235b05664bd1e41b637478662839ba4e8f0c01060e87ffc448e0f6906748243c44020d47145d835ac1aee0e3b06224f91e3fe20d89064d839ac10760a3b1d684c91e50762f009123c207451760e3d040e82d8c3ffe0a9d106d82b2c198a0bd3059582e4c1946094d04b78334c44020d4705a3835ac1ed60e3b072382dac18760eaf0600823e4131e2e19161482e6461920e409643c30741ec61fff076185ffc51761fef1d83830b411fe35fb04774ec1e720e0b23047f87fc41b123cb105224d41e620e2c3b1c83c836c198a08ee9883cd01c440e36071703c7ffc1f7d36078516830b46b360e3f1afd821ba440f1fff067f830b47bf5340787b187ffc4bf6092d0696833fc1bda0b0707b583a6c1b1228bb04f787fc47bf7097f07378d7ee198a3f5a92fdc3004183a30fb07b4833a475f628bb06bb4dbee1c920ba513004ebee71f61ff11a7d8203a45f70e1304a3839ac4d0534fb9fad8331412ed38fb86c48f2c41c8930fb93bd8b0ec3ffe20db0662825ba4ef7081d05b18b0ec153a0ccb04e58274c18660c0b040582e4c54f6359b106d8b9ee198a086e9b3dc3dac1d760b4714d84a9ee58f62ebb06c4489ee1ec60ee314784b1ee7d7628bb05b183de415c620db04898331453762dbb06cd83e6c1cd60f6b07ad82a1c4d752dbb860083abc13e20bf11fed4a6ee16d60f6b105d83aba7d770b89175dc3a6c1ed629da935dc307416c60ae3106d8f4ec198a0d5d05be833641f320eae945dc3d1451b530bb8bf48390241770f6307cd83aec168e0e1304f8835941192)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4261995982072f8c30801040e825d41cea0cd5056a97682c8c3328b040182d8c1fa62df704198220c72555061840e82d8c1716084b2fd0c274c10660ccb04d5828ac16861ffd0401884cab7430b8b06258274c18660aab04b18b0ecd0417da1a920836fabb430f35059a8fa029b4329a704645d68612a20e31076882bd411920dad06868383414060e34a8d0c207419060e83215096a8413a60ccb1f2682a741ac629411aa8822aab5430b63052583cac52820d6305898d2f2854333d10bfa884047c996ca19dff94b02994353c13c505d286183a602107be820f419e978a1906d8b76cbe4168a18459832cc4de209d304198332c10963932af90c20744096093d17985dc8677fe5a00ab90c3004168e304307b585f841dc22690a590c7fb4e64363c10bf654c8618020ce106f083902fa4359210464574864bf23e18b690c360c185d4d2186268217aea4309c1072055486ed820cd8b290c29441c71452184cc83664f581592198b483d8ad2430cf905bc524861d1a09f7064682a341bee0dad07288aca473fd4e2192e98cec2ec430bb9053b831dc59e208a505288ac5c11b54a2184218236c130e3e70b110c3e6c3fb608c905b283b441d714c21943788802e8430c1d046d82a1c447a0b58bc10c3994108958219dff96b02d0430b6304b18358c17263e4cb010c3004183a0b6b046d835ec150e0d5d126482df411ea0eb505de83904178208d8b9e0c3054cb8153c187629f702c78369c107b150f061d6a0e40bee0cc1445a163d50b6e0c32d4156a0d5d061a83902cb83091519b8826ac55223842b4e0c36b4135a3ec10464547061dc217e107205070610020fa1073082602dd830cb705e6836faed830c01060e83e6417327ac1985d83572b5835a01296083234d2022320a960c234cb68162c184008207416c60e5504aa8207c15be0f9f063a82e2c10960c4b04e9820cc186609ab051582aac78d17f4185e18db3abe830ae3040182f0c67a1774184008d66c1c0229fea3a0c3dbcf6834e01040056d061cae0a7f2e4082fdcbf020bb9072f83c7c147e7a411437830041c9e0e2f33c098a041cd61feb070d8326c1eb60edb0ffd8241c17124001073883294158209c11e0082d62f4832aff043f99e041b7e0abf2920c29bcf8820d3532205f10616c60d6304b189d0c17860923152859106103a0f2b05558274c18660ccb0625831d419aa3288a020c28841c420b84afc0c3c7c97022aff072f8c39aaf033f5b186d59e06109a232113398cec479422e3aa5c0c30041ec6286f2b4088c844bf20f6b074d82e241b1217f1181d839041b360ac104e0839ac1db609070ff685fb412da0e1307498324c12720e4eab40d8a041cd61ffb04838397c10fe084d055f8d69c8001628186cd8396c810208c8ae40c7f94198a0f451d94826bc175e6d0107b583e6c12b608c920408abfc6c36086ea040c3004183a0df106b683624624e0c9b0735831ec15f609fb052383934199a09bd3e80832841b697d018554899046ffd6d01874d836248a022aff0ff883aba8a03361b173d5e406189a29db3480ccec44ce60f6b05b583a6c71522ed30ff58c72476414e019be187fe2ec030c1d046d82a1c61d233cf111e56806189a232107b582dac1a36089b074d839ec1af60b8906c4839c418020d8106e0893241aea0bb506f887fc4607621a510a4500061ec6086d1bd44bffe100608929bffc2594134527ff9eed83d8a77ff094906648234c6bfd23ff860e83b7417ba0ad89affcbbfc114a0e4e9cffc3e341a6129ff846b8215c1e2e0cc51cad4bbfe5dee2b1f170388bfc55ff0dbf06e6828fa45ff087f1e5f87fdc1abe0c9f07bf883fc617e3f7e907fc2ee473bd3f7f96bf83f2417120c9b074d839ac1ed60947075d8b77a5aff0c1d07b18210c6d7e0b8d1cdf8eb7c18aa0cbb055d83aec1b760e6b06b583dac1dd60b1b06cd82b6c17b60c0704ed82e1c1d3608871b6382e241b120ded0604837241eda0a5307718eaa4633d39bf87b18251c414e0e6b065d8241c5fb536bf965387fb418aa090707358251c75bd3cbf85fb83c7c1cbe0a7f12ef89cfc617f0c8d1653831545d4e25d305c449cfe6fbe313f07e482e2419360e9b073583dac128e0ebb1f4f83152627f0c01131d83dac16d60e9b05c48362418e20e411780829bc1d420eef06a28228c5fbe35df05e18b8cc18c52fdf94af8837a6fbf0f6307718244c175a20a71aef8b29c5bbf3adf062a4d77e171a246e92efc2ee45dbd39df84978253c189a39d318848db8a5dbf0e2f06268b50c73a53adf86008fa7c17120d89063883f241b92087f1e2f8c7dc1d423f5e906fccd7c18393f5f87b18c57c1eca0e1304898a57c48dd335f936083dac10f60d7b047a835d413ba093494afcf97c1839315f860e8817c7cbf0b8d136083dac1af60a87047a835d413ba3e309e2fc3d8c5e020d6507b58384c1c0e0b07113d4817e5f3e091312374be7e183a0f6304218384c1ca60ded04838341c1cd60d6b056d8276c170e319f84ec895241c9d3e9f87b18326c15360e9b1753839ac1ad60f6b05c682b6c180e09db05c382c1c44f60e13131d83d94185209d9163b8393a563f1fff1ffb8a1bc79de17f1140f83154134a0fbf1e0f831c417120a9b06b58296c1ec637ef11778314c1c253c1f87b18b63c7b5e0e1305d68deba503f0ebb12c783dac18e20e9b05c44dfbe53de0f6516c7831c417120c9b074d839ac1ed617eb060d8e1ba53df0f630fff8384c7b5e0c7105c482a6c1ad60a5b07df88bbe175a20f09e77c3d8c1b120c9b054d83a6c13360e6b06b583dac19d60afb04fd8291c14b60ebb066d83154134a2e0717378f9bc1c263daf05d6899ba7cdf2c8f07b14b9be1ec60c531d37499be18e220f09d37c3074575e0c1d074e8268c1cca0d830717491be4b4e0abe9c37c3e446bed286f84a38c76c1cd617f1064d836226f5f0c010bf883d344bed2baf86ae832f41b7a0cd89ed7c3004465e0d89064d83a6c1cd60f6b053582b6c17b6083b079d83e1c18360e410600892bc581e) (ReplayFast.packedGroup 6 0x5689051f5f62618020f6305358366c1cb609473b448390411920e1304048e90293130bfb0bfd839ac1ed60c1b3f44c24c41a626e89862883944ed1334d3060055a26e512086104b08395cc51208012e4482602e51362890469923c2c51308d3074693742f913098d2168572261da60fd305198274c10660e33041582eac1b9657f0b444c3a6491130e6506225c226a3e20dbea844c3e5444025be107185fc26151a5780af84c38d41bba0d0ca784c3004183a0f63050893824657a0e1307b5826b416d608db05438390473d20ad104cc87fac10360e6b06b582b6c17b60b7b067d978241db208b9078a83364679e3b30af04c25441c0629c8a704c3d9418020c1d05088caf41ed60b6b05438390473d20ad104cc87fac10360e6b06b582b6c17b609db045c826e41db20b833b00825441aba0c95050182fa412717ff19302897e47c325730a7f8ccaf41ed64a20abf8c3a3477a567f184c695b428fe31fed1dc88241c1e0e0e6b06758366c143643f18498834c419a226e0b6f8c2d1c1ed669e0baf8c251c60860e6b10de517c6ffa23e18bcf8d21c4d3e159f1a8b8823bad3e340f13f7883b14196d51f18746834d45d660e74bf78c29fc17ee0e5f065b839bc18fe46f0b378d1784191146f1840e82d8c19fa52710637923c4177209771f0c829ac16d60e6b07b587fac177608fb07cd83dec1c9e75a10717523c6c1e20963074693282c1e30e8d1719503c6198a7c71072f82fdc103a0b63067e949c488e20bb9050a82afc1cae63710633945c2c6e30bb7075b83f5c106e0c371f0c829ac16d60e6b07b587fac177608fb07cd83deceb41517185b19bec4a4620d63116c82f0c15c63c3d05d583eac13a608330719836cc1fa6097321f0549c61dea098d063390b42f8e3081d044e832741dce0ed718e79bec41f6d447185fb8b4441d1a62c1166b521c6139a0fcd1f2982edc10ee0eb707eb97482df630f2b07558fba413a60e3304d483b4c10e63bbcb5d8c284413ed4bb185b18ee94794a0f8905b183cac11560cab07558274c17a608330719831cc2fe6090b063582a2c10e632e12d5882b8c1f4a0d23068a824941c920b7104449a48413095ab187c482f0c1a4a08030449832b46df542b18600830741ed222b0b658c35e4fe614cb1aa589f742e9630e1107e3552c61b2a220119d88362443a60946b458c3d8c1f360b071fc0824b41a5a0eecbf98c3714b2615f31840e82d8c1e565fa1065555cc6a6622dbd1cf49e4c455a55b3186008307419ea6dc1047a54cc673d2365d12e98f282fa63087328e8574c61ca20c511500534c610aa0995349883bb2ca63096906e283622f2630dad0ff6564c688627720b498d9744160d493186ba825ec1af60e6b07b58251c440273d0b718c3d8c11ee0a0f054788beacc630bdb0bed839ac1ad6090705cd8351c96415231866583b2c1b9609d30419838cc1b660e73051990f82c8630e79063b510c61f2a220104a382d1c1cd60f6b04bd96742c063096d06b69f482ffa30b6b156883dac1f360b4731e089b02cfa343c106ae51f46d3a20c00bde8c31cc6fd209d313f452f461f364da0b9e8c3e6c160e0b47399089b02fba30c4d27109e402dba30fcd26e8c3b1412fa62c0aae8c8204cba30f6b22e8c35ecb3a179d1a8e083002b3a374a118745a74613c21fe107205c746b2422320a8e8d07041cb2095904008322415120b21046082602ada30e5f05fb92b428da30c01060e97244eb220e40a568c7ffc85a20f57074f99f8285a30c59078f9e342b9a3081d05c58312c13a60c33066582aac767978d1872b92784cfc20da1044f835e41ad209572fa85fd46198a0896afa8d4d441c2a33713230826ac175609d3041982e2c14960ecb1d0582072a6a3619104a283714138a0801040e82d8c86224d911405838dc146e0be51dd283a0c15c60bc306b183cac115609d305e98332c1e660e4b064182a7419aa0c75360883504c8a17251afa082d8aa4a30d2707139d1441aba0d99055c822f419b1745185f488ffc1471645184008207410ea0921059a9604412820b4137c882a743ffa0fc315d35be4616c60ccb07658272c13a6083306198302c12560f2b05d58202ca322096306b187ff410065990a6c8c3b14e021759184cc82b44e8420cd9045e826e2b3230ae304118348c4fba17f8a8c8c3c34a3416191b1088257c14ce551105df839fc18fe4c912e8882a5415a6220104a3839ac1eb60edb06c3980441c9e5c9186f48214412714c918600974444402094705a383d1c1cd60f6b077587fac1c360c9b05b58216c1c827b11057682e241b1208a11c1d839c2f6230c010698824c419a208a104648372413114311a83087f94b7415d119acd9b2843fca0c2d3ed05544618020c1d05b483da411d20a0f078782a3c173a0c5d251083dac1f361fdb05a3888046b360bb93b10829dc11920b650768822e2e4230d412908c2d0414096211865b8d384c8c21fe538085b04618ea081d059a82a741e1a74e0a208c30048a420c1cac08c20041ec2250904c05c04669c2596127b058046108623ff04815ff86108608b9075c836641f0577e186f482144107167e1a670838543fca6be0adf0cb8c43fd56be1add09f18297c33b6906185cf861bb6622104529948287c30c8926f082a22bbc30e993c105b78610225820a6f0c20041f120bb107d88e2428bc3080107c4833c44a2169e185b58f86293c30801043c99184788266e128309638412ea0e75056a83484130166e1848a8cdc413560fab04e9838cc11660b8b04b9820c41cea0d9104c889d0299c32eb33e305d3861f121ffd19408a5041d920b90ac70dbd8475620c7307398274c10660b8b041583b2c7a6d6f61b45083f429ec3081d0769828cc13a60e3307958372c76796b61840e9658484c209d306d982e2caac25d619a70828cc1c660dcb19445558610020a8904ba833044f215961840e82d8c143a666104e982e2c1e560d6306e18337412ea0e8310a68d382ccc30ed31a709c98418960c3305559a082e4c3080104ba8f42c1ce9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e1928bc9b4828af30c8d0426830fcbe62497986b18ca5c10dd517985b583dace3a2232107b28b9a2dcf37679273cc3134877176798762835e4ccf36de1045b519e6103a0b6304618330c15860ce30fef838741a3a08bf062690ee4128a4bb906e283edc11a608630795822ac13a60bd30769831cc12160af305059070465c209c50bf783dbc1b067b4116ba82b941d094bb984698218c9b726fb107b750ee61af20a112ae8576e61f6a0a7f28dc536e61b8a0fb6badcc2134ffa25730b2dcc213412a270c8bcdcc2134657959b9845582f4c15e60a0b23a0546e65a2262b91703506e616d67eb9846d82a1cf5716eb98534821a4119176b9860082b441e7227a907205eae619b24411056c5aae616d63c4907b582524775162b986b4952e4191a084d063390b44157d74b9b00891b42a97348b906339f224157d78b98732895c2b173082104c05a2e69fd20b62a45cc3bd49fb209450ff28305418ce7f51170d830741ec66d39040982b9c133a0f9d3e9c83d1417de0d792f1c8360c115d7d39876282044176d6d39860e83d8cdc7217e305f38367410ba0ec507a2821dc3fde081106bc978e41b060aaeaf1cc3a649fe16e39b21c83e5419a60ad31a95830041ec63747070982d1c1ed60b6b2e1c83c4411225088ae1cd50e410223e193a1cc3b141fad5439ace49b722c8730bbf201c9a0e4198a0f26b41cc331410220e8d06bc826bcee814039876285f9c126e0e8d1e1553f6618ce0c013b6c96d6416620ab1075883a5c11a659d906d0835e4ff120a15068b825441a620c1b07b583a6cddb243590ff3567661af26e49050a90d641a2e1fe704a8820447d626ed986e282044131176d986008210418820f1104488324415220b4907a482b9c17ce0d79071887fac10360e6b06b582f6c190e094704ed833ec1c4e0c1d07b195d641c26475906ae8360c1a4e0f6506cc822e2aeb309ad0701834328eb30a0305f4828e2b6b357c906dc82ee4142a0e1504af9f56286b30e8d35b05f56618020c1d30ac82da41ed20f77047b8283c173a0c5d053b945641b4274c8a8acd932465796159860e83d8cbe527859057e83bf413fa0dfd060982674115e262104679cf841ed60b6b043d8f8641a62081b06b58276c19f60a390486837a41c697859a70c9f664ff320bc5054b820441a6e517106d75fe667c32081105f0829ac16d60e6b07b587fac177608fb07cd83dec873275a106e799d2287330d8f33a45f666183a0f632d4c9d7c4f93209d705cf8367410ba09e306f182abc159e32bd07b582dac11b6098706008210cb3e208fd34e48371462a64a20ad4cc30041ec6082506128289417c64e6905e75f266931275f13fa488804c9326269074759266183a0f6304a8834c4e1921feb040d8306c14360e6b06b583dac19d60d9b072d82b6c17b60b7b0643827ac12360a5b04ed82cec19f608db04dd82bd4e3527ba904d6836b4c78209d907098232411ca496906f48e184efc20a3906ae83254181a2a60a70cc368497d20bc505cf8373c1b1e49893af89fd24440232bd04a883dac1a6270c906f58346c11b60a870ff58206c1cd60d6b06cd8396c15b60bdb05bd8296c13b60cfb057a9eea29fd30ed305198274c1c660f2b06e58358c78863290a5f4c3004183a0f630421933a43fc609d706ce8217413c60de3055782b3cebe20e8d195e825441ed60d3105b58236c130e1feb047e839ac17b60f8707c194ba41c820ad104cc928841e2a09b8a974c20741bd20ad906e29a724b2c25d60a674c30741ec67aa938b483a3c179e095124c49d7c4fe9270c9069887fac10360c1b0735835ac1ed60d9b056d82dec190e0a5b04ed833ec11b609d9057a9c6a4135a0dad31e08384c119208e524b49df841bd23861064a8fcc292d3768934d45c5a618020f63313482094184a0a2505f1939a6171e0951069887fac10360e6b06b5829ac17b60f8704ed902a2c4d33f9324c48c10c657a0f6b05b5837ac1a3608db05438e7a4ae621feb040d839ac1ad60d9b072d82b6c17b60b7b052d8276c19f60af507279eea61ec6095138d4826b41b5a63c10709823241eca0ed105549a6a477420de9064a83a2412720a711a645a6a6fb122bc907165c6a618020f63070682fb41a1a0e03070982db4119208a5071483704d8917aa9844a82a5419a662a904a89f2a41a6162a9874782e3c5fc57ca9860083d8c3fd6081b0735835ac14d60bdb07c38251c13b62201051282f3c171e40a9bff09df8476d15f298600830741ec6092d069683cb414260a9f057f83bfc1a5e0d4f04a883a3484520da1069887fac10360c1b050d839ac1ad60f6b0675829ac15b60bdb0643833ec11b60f07068682fb41406089506ca83574774238d31830836641c8208bd06ec82b4415714229ba64830741a622e710ff58206c11aa0e6b06b5825d4190e0cfb05c58312c1a1a09d306198280c15560d5d06b1830f46ce557c9b5e48355c153e08d32fc49b922d7930f1f2a648354c1b2a0f95066982b4cbf1251c8b6e4c251c1e8e2331073583bac3fd6085b21f8567261e1e6e30b4e4c3d8c10ee0bb70709547261ec67249060b82a5c1b2e0cd704eb8384c128e0b4707a3839ac1ed60eeb0ff58326c16d6085b2e6494c8499915cc991989ec44999348f10bf35d32610226748aa64d7e24c19164c987b58236c130e084306bc823f41eb170c986988ccc48fe160c9846991d24ae917f49848383c1c1cd60ceb050d9fa22ae9348f1065b59d2617c279f0a3a4c2824113e0c7f06bc9692412be5649040883004183a0843198083dac16d60e9b046d8261ccc920d9d042e823f41b8a6531066c82b6417120aa13a905b9261d1a60f125c48a4aaac930a8f2158599268fe20dc506d699e02b4935c4905e385f9ce4930e8d30788bacc1cea0b35149557126185a7088b624c39441a621feb040d839ac1ad60b7b07dd833ec15ea0c1d06d683944be123a70bfc4c3c7cbf130e8d14055be261da60a3304e9838cc1e560dcb04b18358c494a3110a5c4c2074143a0b352e68839d28713) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb907e783e3cab2a0c5f05d78263418ea0b8b06258274c186609ab05559fd041ac55455b6e883e3c131a65b9062f56156b4ca0b36b42ac29548f2a085eb82ac3ed480a9505586009be5418394055860083074e2ca6f9586aa82d549a422a70abcac2ec4b8496795851f91e561f6a5194bdcac819cfaca0f6b04ed8236c1ad60b59040d82aec18620f39062a5365644026df13d4a55656109a49893af88fe4cc931599586988eea410527614b8cac231487c1519584be82fdc14fe087f30b282efc3ffe0fbf2b4ac28fc1ad2089f384a5ea56112a0a95056988804128e0d4705a3901941cd60d6b07b583d6c1db60d870bed82dace9717895845182004e04a721104c05c2569e2a087707e382edc1fae1fe7079b918529e2b571504ab94452ae2b0c010420831041e220891064882b9c17ce0c1d06bc8371410220c310ff58206c18360e6b06b583dac17b60c8704ed8236c1b065250a88ac319c1cfe0c7f0bfb8257cd6ca09cd315c5d85673a62b691ee9823228c2b097d315c827348ec96a15865d83aec1cd60f6b05358321c11b63e193ed25b056189a71650508824c419a20d3105f6820b44ffe5ae531728283412d60aeb0735835ac1dd60f5b04bd829ec1d0e5c8505ba833641f320bb4a5f2c3e34657973e5bf7290f92a7cb0f6b07cd9bae287cb0bcd39e299714df120d6304b19474412460b2306f98274c7c9969e5860e9721419ea08f5066c83f54f9097ee5997082f3418e609d307958358c12c609230591893e2b5cb0c1b07cd8300412625d311cff58b9612626e891cff5f39619ea08f507ea88f3a99cb0fbd28b25d39617b617db0735835ac17367c64ac72c20641eb168e584f6821541dd970e587b182c1c168e506513605fd961b2a39dcafb2c3d8c6cf64f6585b591f44bb49576584008d94c1039476586339ad92f6cb0b6b1f0c91992d6cb097d32d283f34196e08112eb250d96124a086ebeb2c25e412715d65ad329c194cb494d65864382a1c1d0e0e6b07b583bac3fd60f9b057588aa2e2cb0d69273c54596ff4a65a4b0b2c25f484c941658600830741aaa0b5507af8377c14be7c25042f519964aa60c00bd32c98046ca15a6586e2835e4b0414a6585b1837941f4a5ab10571509961f9a51b8be32c7fac120e2d00b632c31e41a5d4c658fff825bae8cb26b1065b551961ec61fff0496834b419fe093f0626827b2e0cb55a5157f541962fda09ad15d850196109a2fe2bfd2c31349f4a0dc521dc53e96974a0f6b07cd82c1c168e22010bf6980c4dd814ba585b5835ec150e5c852d989bb02fb4b5521056c5769611b60a87187497214aa4155a586ca93082cb4b41c506a982254152a0d9507ca8880419a60ad304a38351c168e0e6b06b583dac19360f5b076d8361c2fb60b6b3a5283234c64a79251f0c910c4bb726dc90546830fae94b58a5064787f7cbb724e79045f562961cae60a505878277cbb727378b052df494177263253592946e4185e09f706278f864608646d1042698042d64b0fb529929aec459e15325a3e892892c64b0c013a9283072fa4b0c01060e9c8948a4a752586aa82d54bb727384a292da494f24b5db92c92daec4dc6169259f0c90494bb720a3f0626932c2824b6e252edc92894116d6e2587629be24b44a34e129e08e22c5a5620daad12d28945c664978a512c31348861722587bb8307cbb727b78a112cbd8cef897c2585c6924c2b84b0cf306058d4a2984b09b107e05d0961f120b63068a82e941f4a0e490571832b45ffd7025a02082002a04b0873071983aac12c655c506b15bf161ed60b6b3ae25df161d760b07136085fb41ec671d111908394c44d173c5879582aac1d5609d30619838cc1da60bf33e985d7168fa245d0aae2c3c8c703965c586d9821cc67ba09d3071983aac1ac625dd1f265871618f2082ea0e2c3004183a0dd12edc9a9141ed208e9060b83ddc161e0c8f04fb83134858a7439050490ac2858b0c5904009aec41af208d314ed89d8c1ed608db167883c541b8a09c507eb835dc12ee39dd06c18ee9414ee5545050a82794a2e27a85071082884e20a634506b18ba6412c56345879583aac13a60e330485821cc920a2d5aaaa2c2d8c1ec64bb106fb998c4642608b9065c8384c1da20d93052982b8c2fda0bc304838358c1cd62e3306cd9248411916a4587c499e1414920d97046b83b5c10ae0c4d2a2285f9c18226cb0aa22c2824e782584504a290ee2b08b0d79050890ee453b60f6b05b58236c1af60a871cee9721415d27685047a59e1618020c1d233c9f6141aaa0b5539c2d348410be0d7905088a9c2fb0b4c0504a283a54d90a0c4d05089961618020c1d14ed83dac16d608db06bd82a1cb90a4185867a823d4ed0a0bc1041e99f42ed0b0c01354283d6413420e40bd42c200416823d08b542c3074b90a0cf5047a83d64186a7c8585de83572b90b39a7060e5b216123e0b3f04699b81410020dc504e2822dc15de086f237c8e774774a0d83061796de4ec0a4bb105a08285413ca0be504c0823c4d60b0e2138828207419060a9d07e18358c1d062cbd079583aace4a209d30719832b410e639192482c3be411117105866582b2c13a60bd311028342c5ab56e0586d09b484ec0b0dc504e2822dc15de086f28b89bec4142a32e13e2092ec4f7a20e3f061f83234ffe14c05b73c94de41b720bb9050a8385417ca4e79048f82cfc185e0c4f333c83d8ccef25b790437945c48df241f907b58306c1f361fdb075d82d1cfbf20e1304898b2f2fbf30f6306c983b8c1eca0c5504528232497a20ed10456830c4e4a20bd91dd29e2e415dd41f985b58236c1876093b04c39fae4b5f208f9257c51be61fa63e41345c56be6103a58f9194452be616c60ccb07658274c10660f2b05d58358c12c60bc3051182b8cd1120d230577563e610020c01042182d743ffa0fc3047e8c18415d20de917a8839041e8258b8b3bcc36848ef3517104375ede69cf2091eadbcc30bc187e0a793adc5cde69cf20b3ea9bcd39e4123e0b3f0469835e48af2557912c99b482aaf3) (ReplayFast.packedGroup 6 0xd6907ab515b61e3e1fff06b482d9c11be09b70469919b41bde0b4504b79ceb4fc6a0da5375c997d4165d466da9f293d92f4db4f65350a83dac18360f9b3c1a549b612ce47acb136c32dc145a5fad28369113416be77acba36dd2c4975a7fad38369a1b490da6bacb436c3844166d486dba3296032e0db0e1105db541b61e920fc7051691132ff5b0e11043b57eb61b4e0f97041f95eb2ef5b0eff23d655eb6901a0a2d079b51eb63ffe0b5721a6833fad75b1fff276a52eb61c221fe6b9d6d1e545c0e7dad065f952b2fb5b0e7f04af960341ba20d6906268227c11a60ec53a568a10c1af20a113f729fab4fe120abebf56db72444020a6f04008360c7506517107178e774138a79b9278482ba416820eef07b583144106a630d06f593092e95b73e51421552b6c572085f079f8347c127e09f705d39c0b41b720bb907dc821e4142a0e1504f282f943fca0c2f0627835a4cb4a7fcd047682bb4109a0c3f2b4a82004d25a760504e29fd9410de0aef3d42823c4774a6b04b496c20748ef20da1043791be483f20f6b05a383b1c4c0a0e3f3e2083cac115609d305e985fcc12160d4b05a58332c13560a0b05268320c153a2d7507e19e254597a0aef1f9183994144637dab816d6034ff9a0c8d042697332ff9b09cd27e691e54123d4fcdb966836e417720fb9043c828541c2a09e50ff29b734bb9a5db9068f82cfc9b995dcdaedc8217adb9b5db9042b5373610020d692edc827dc174e0c2f062795a54d59a284323669d814138a7f65043782bbcf50a7c41057883884c68946cd8437945c41b4220e2b566c3654cef27a94b966d76e4167e0ba72b4a83b1487115ccdbc66830fad99b54cd062691e541f4d54cda3ca83e9c1422584cbc66c234cbe624f4d06a482b5c18ae6f4d0ff39fd36145a0c1122265bd36829a6e4ca7a6dad341f4e0f3f065f824fcb01a414d2b4a5ad36e29a654d2ea682bfc1dfe434d875b828b4b0195d4dba32831fcb01a444d0608821daca9b0f49057382f9c1f8e0a2d06089e132e29b414d3f2682844cc99414d84e693932fc9b0f4905739b9361422444ca726c3b1412c63f5b142159936e49a0c7f252683bfc8f2a580ca526d1e54c499724dbb6a83ed4f899624dac0691134197d7c4d8fff837fc2ffe0cff3c26834faa89b0c1b07cd88aa2889b0e7f3c26d9434b09b0d79060087ffcf11a0f1104488324416920f6705c083e04c51a099506ca83254ed1a0a31060e87fac10360c1b050d839ac1ad60f6b0675831ec190e0b5b04ed8236c1af60f072e4287fb419ea08f5244683f54181a0bb5071c82ef4b1c9768d85188206c14360d6b06758276c170e0f070ff68b1dc1c4d628db6469fc341ed60c1b05185b23614621feb060d839ac1ed60c8727865e23618ce2e0704ab9ac32911b0c1d387283dac1af60a873e725fc3611b60d7b05439a7929e1b5c85060e821ec1af630e9067a820f412696b0db98692fd4cb09730d85bb8287cb019630da8b8940947a1208f104445b436180208a505289724497c1650d86268b81a8a1b0b630fff8cb841b060b2f2086834541a4a21a8a086c2d8c3ffe4a6506f7827149eca0e99066c83dac1eb60b470735820ec147608f924448288c43520f630fff8244c17860e13053182a8c179a0d7eac06c28fc1b0663f4a406c3004183a1fff06aa82d541c3e0f5f066f93fd61ad27384bbfac3d8c125a0d2d06b483134c5ea4ef504f652fd6132a0b9537e294bd2c7eb75f5070f83d7cc38a0a1106b494152ebeb089f0508927d2cbeb0f9b07b582dac150e5c853f5c527d61ec666f50496834b4d8ca56f52a3298bd49deb09071dad97212adeb0c4d269859bd6a7aa099505ca8fe041f360f6b062691742a5eb0855345858bd614220c4d06bc9a394120e0b07073583dac14d65dd4a27ac3e24bd6a09cd06be8f50c10fa0a7d07d182e8c19960acb07658272c13a60bd30419830cc1b660c0b0645821ac13e60d0b073982eac101632e127da919d411e20b7106848f2241c9256753a12834541c0a0805063f835a41cfe7675342a8284482c97675a9ea821baaceb0ae504928e6228ceb0801213a82b94130a0b853490822641c420f08a13ac20041f120b63068a83e94174a0ae30724921d417620f0929089709290eb080107c482de456b60899071083c2415926134a7dac36941af23d43053e82e8c19960acb07658272c13a60bd30419830cc19160d0b07398202c1a2a7a6505bc8b5041ad20b6f0477986d41422505529ea586d61f120b7121b283922bd6b080107c48f50c14fa0ccb056583b2c13960dcb04e982f4c10660c330719836cc1ae60c8b049583cac10d60d0b073982eac10160a33197092cd411e20b7104c083924ee6a0d153f1a82c94e869773585b182b941f4a08851a5282b8c16260a62a59ac20041f120b630644822241a8209810710904d415ca0fa505d282b8c1c920bb1056482de456b60da3309ac310c1125413596049f8d61f120b631ea18332c15960ecb04e982f4c10660db3064583cac1a160e7305d5834544c02092505718990c1c91743585b182b8c10460d2305315e0d6100e0e07058382d1c12620d31110095f54129208291ee997d929fab70251e448b48aafab08c904b2822a4d82a0c54adead06e41ed60c1b07cd96652a7ab0c4d06bc8284499ca4dd4aeeac3004b3aa0c1ca6eac3004183a0a11104083dac16d659d5846d835ec150e4184b8ead7b541f2a0ad3066991e54b2495ed586b4990c4f5a94ed58708826daedab1fff23ca834facdab0d2505e1884f2f5ab6d5506d09f554103a5cd5044e87f7c8f2a5355045f57356103a44d5078e8277c8f2a5355059f5135614226855286a99e5418be084d22f8543561dea7754b06ac20041902479505d357d5610020a8123ca8215aeeab6795055383e7c1022097d059b83f34cfe14b5585e699bc41511535586269e744792277c4beaac2bdc8f2a6bb0b6aad155415ee479504fb8313484494555840082074e0aa685533ca8395412aa0bdf07cf8234c12fa5855076283f34a8aa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6d3d06138385c11ee0a0f048783c3c151e71d4b69ec30741ec61fff22ee8397415fa0efd06fe8204c18260ae7056b826741f3a0dff04578233ce7c20d6907b582dac11b609873db28f864bfba0f3f06268fe4c5ed21feb040d839ac1ad60d9b05ed8276ce07a0895054a832e41ab20c38b81ed3f7468a60eb904528940444415fdd842183ed411f94fdd858a82d94ed725ddd073587fac1db66d0d061c823241ab20b9b1e19835ac2fb55ddd86cd82f6c11923c33052883564f72945dd8fff9fb741ace0b5724eec3d7c19fe51dd877f9dfd48f2a093ebf6ec7ffc8dba0cdf276ed1e543ffe7c4d0508834fa8dbb0c01206e8299c18020c1d266e94b761aaa0b55070f9f376107e4ff507da9a15299bb479537268347cc9bb0cbf06178313c1ad268dda6ca9eb5291bb17f7362e5c37614820d49056b9fd7281bb0a413faed1e54dc9a0c56b7aec2efc1002535d07408205c19ee088f23ca83bdcfe9a745d05eb54d7614fe435cb1aed1e54117d435d84009e57411020c81075391e54174e08d3334e9e672f2bb081d372e83c7411ae09df2f2e836dc8f2a7f4d059f579768f2a745cb72ed59741f6a5f552a2e5597610027a5d05409b172f4bb7c5d07cf96034e8ca0a09062c8234c1d8a791cbe2ec397ce8ba7e9cb62ec299cc8b94c5d87da9b932e8bb08d3334e5517611a6699cb22ec234cd0ba0b3106ab9de72d0bb505d04e38285cd339505d87b19fe741026779cbfcedde74181e4795334e9da72ef3b1fff21ce96674102e0cf707078343c8f2a0ef73fa699a7417ad439d840087ffc11020ea705b38339c8f2a669d306a9e676fe9a0bc6accec395cd33b0e5f23ca831fc147e0957334e97a72fd3b746d313657a763ffe746d313683efaed3b0eff2936824facd3b0a09076282efc5a220bf70fff994742ffe0b6704cf8337c1a7e0c59268e829f47a860ccb07658272c1b9609d30419830cc1c660db306058322c1e560e7305d58202c146632e12e8e83684889a09cd06bc9f474138a096f2876837bafa3b636d22f65747698ca751d38ca53476e75a751d84e682844f899651d862c8319cf23b0e7f06b48227c12be580d04e69ceb4a6da0fbd227a8332c1d9609cb06e58274c10660c330719836cc18160c8b0795839cc1756080b05198cb84a83a0d79320e55076138a0eeeb20ed97b415de086f3af69a8541b424ded0617906e41d320e6507b583364168e0f5b1100839ac18aa083b051d8389411f2488911c19778414460971053182fe411114dedac7682d8aebdb4b551302838facbdb0a1122f6c2d8c3ffe0e5f39d694db41f7a0a7d066583b2c13960dcb04e9820cc18660e3306d98302c19160f2b0435839cc1756080b05198cb84b6da096f38ca943b41bde4f6507b59a3b4165e58edb36a8c502d1db1fff25f2914341d7d50ed840083e2416c67e35057283e94174a238305718392416820bc32bca56db6105a0c4d227a9e9b41ddd536d9ea19ceb2c6db0ea9073f82efc889a09cd044f87ffc8ada) (ReplayFast.packedGroup 4 0xeb5043d835ec126a0b74affec3b3c139e092f38fe948c2affb39dd05748393c1c5e4d652e4292ff618020c1d355c951341ed608db073d835ec1eb20d9904cc835741c820c351871567f6167e0cbf04a1952b2e3fb08a327ea547f68f2a26b0b0fed85f418fe1fff337e8359c16ae0a0f05af92772cdfb17f7357e82e5c1bae53bcb57ec7ffcc5fa0bff046f94ef2c5fb0c0106b49e3f4188209a706f3913f48f2a7f4d07d3513f69cfa0fc6bc7ec3004183a0c5906bc94b741002081d262e9b5f41caa0955050f82f7c2fbe0901048e83e7cdeba0bb9070a87f941f9e0f8f346e83714ff7a0b36b6bedd5f48f2a0d1ebabed65f41b2a0f15064a98d74cb79597da4be91e54197d497db7ae82ee48f2a64dcb0bec209c1d4e0967067393174c1a94e7d8400820743ffe53bd052a8395412aa09a705cb82bdc143e0b5f046f83b7c2fbe0901048e9e5741b720bb907dc838543fca0fcf07c7835a498ba0f9f346e9fef61b2a097d07e69fd9413d20af305e983e2caeca0a7504c683684eb720c5ea9dec3004ce7a0e9504ca836541e2a0c950bfb9c374cb7b0c010fff986f418820f4907b382b9c17ce6cccb0dec7ffc9d7a0f5f067f82bfca3b94ebd8600830743ffe72bd06aa82d541c3e0cdf06ef9f372e57b4edd044f830741ec6773d057e83bf41bfa08d323ca83cfc14220c4d19809d3941ed60b6b3f9e822bc1772779cbf9ec30041d720ad11fe483902ee7b47953726828face7b1fff246e836e41772)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x80107c487ffc9d060a810598829241b8e0c17054b8365c1aae0f57066b8275cdeba0db905dc82c5c122e479506b48215cdc9a0c4d04169d40a9d070f1f30fe827342fee0a6704ab82efc12be081d05b187ffc18fe708307a18230c19860ac3070e82ffcdeba0fb9070a82f943fca59b905315c20e5c0e0e5f06338227ca3fa47952b819bd74e8ba0876ab81c36e417720fb9050a8385413ca1fe52cfe820b4f2060d69043b830dc106e0c4d3a81c2844ae424d652e429b00af2070d6906268284410fe0e7f2b01838bcae423f931bc99359444025c852dea5580e1b2a09c52bfe83ef47a860acb05e9827cc1a165ffd2b90935941c9e6c0386008307497fa6ab906f482fa4a89a4f090720835741ed6) (ReplayFast.packedGroup 0 0x17ee)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 111, 113, 121, 145, 155, 169, 180, 193, 206, 212, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h79, h84, h90, h111, h113, h121, h145, h155, h169, h180, h193, h206, h212, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b60 b72 b77 b84 b90 b96 b103 b106 b124


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xfde).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b77


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8783ffa0ffd03fe0dfe82ff603fc1dfd06fe83ef06ef4177b80ef076f40bfa1c9c05bd0cfec13f803fa1d1d048e050e81077800707bf41dfa0ebc06fd0fb6c35f80cda1c6d057e07d680eb7055e02d6826b405f8155a1cad80af002b41e5a032c1cfdf067e0e96824b41458397a07cd827307b3409fa0ccc074d06a6e18fc08fd0ca6839303134317b045e0e4682234011801fbc3ef83e1a0b0d04860efa817d609f41cf5067a813d063d411eb87dd03dd40eea1b740b750ebac1ae80aea197504ba00bafc1ce80cea0a75013a023a861d6087400750fda83ed01ed4376b82ed00ed43b6a0db4073d02dac3368367a0b3d07be04da806d787ad03ad40d6a1ab40ab50e5ac09683e6a0f35039a0d9a80cd70e9a029a864d40268067a1e35838d018d4346a0a340235f0e1a061a810d41068006a1fd586f500f543baa0dd405d50ceae01d41ed5076a86b502b5439ab066a0c6a803540ea816abc06a83aaa0d550caa04aa805561e5406550d2a82950095438ab83150115430aa085400550fcac3728172a03950eca0ccafe077c0695054a80a507254192b024a0c4a8225401283e2a0f15c0e28362a0b15018a0e8a8345605141915048a804500854082bc1028002a1fe507f203f280f961de40de502f28279007943dcb83b906b9415ca1ce407650db2c16c806ca1d6506b202b2f80590799434ca0a640c650232c30c800ca1fa507d202d28669705520152832940948314a08a587c901c94364a0b240325e1d241925009287890189436fb05be0612810941048004a1fc5c1f880f8a1bc505e201e28771605c419c504e2807107b17e0ec406c50462803107d141e8b03a201a2835143288028a1e45c0c88188a1b8505c204c2806160884037d0382875f02414020bc3c081afa057d030201fc817e619f80ef9037c82be00be439f3833e013e431f208f81f7907bcc0ef036f21d7906bc02bcf865e025e402f21e780e79033cc14f004f21c79043c07dc86ee701dc0edc814f41b700b7209b9806e07ae41d7202b804b9e18b800b90f9c83ce06ce41673019c0e9c834e4327002720e39c0c7038720c39041c001c83f6607d81bd901ec877603767f87360336409b218d808d9006cc3eb01eb20b590cac04ac80567072c032c8696414b032fa1c59864f0616400b21f980f9903ccf0dcc05cc80e641b300b32019987a6024f41d321a980a99014ce1898097d00be81c606c641633018c0e8c8346402780a33e09181c19060c800607fa41fd303f405f4877a43c780bd219e9c13d03dd21ae901740e74833a600e807690db482da035a7825a005a40cd20a680c690234c30d010d200690fd405d480ea70ed406d4816a43cf81cfa067d87aa03aa40d521aa80aa9f80aa069f4115200a81f290794c0e50347a0a3d0d94059480ca70e940294864a412503c520629870a030a40852082800290fe4f07e403e48172413903d920ec981b206b2405921cc804c90c64e08c800c90fa483d201d24369301a402a4825243c903493e0a4802490e248312011243093042403c486e2407103b120d89c0b1033121e890744034486a260a880289044487c202c278742034240a1219080e090d04c041014fa03f107780178813c70fb807b881dc436e016e20371875c035c40ae219700971fc02e01ce20a7101380e38831c618701fb103d882ec076c41b63816c066c4136201b01eb10758c04f8056200b10f98039880cc7874c034c412621c300c310218c106000621fd10de806e88674704e800e882b4436a016a2035187540154432a209501e51f072803288694404a038fa0c5181140614410a21f900f9103c8e1b900c7d05c8876401644332300c80f4883a4419200923c3f783a220d1102880088808f61e100e1101088704011f4102383f801f843bc20de019e104f0c03c03dc20ee103700d70fc19c031c208e100700e1e830f60f6007610db082d8035840ac38658025843cc20e601c610630c08c000c20fa103d00dd0f05d002d08668403403d420ea181a80728401421f200f210390e1b200b210e90861f034840a4304900090878841c400c43e042000210de082f000f04338304e000e080b04198011821f41c0e8036820b4101a00ea08350605401941043e8690009078210001043f020f8007810dc0c17000702007d02c000c083a070d40054080a04090031020881874003404080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10a5023d83e6408b20e8305338183c2e9110658d12850141dfa06070d2086f123b4b0a8f07c782eec09f6060707db83d1c2e0112a585698184c31d114a5852e815fa314b0e4507a244296151e058f07c782eec1cf604fb0303829ec1e8e1bb88f12c2c9c27911625823d8113a344b0fb7073b82eec16f60e47078386ee23f8b0fb7077e45f163a62061e8de2c3f241566053d057985fe4095111c5823287a123d8b0b070b3c83944156112c585ac83e0a398b0f070258453161cd210b90558443160c2610908fa2c2ff416a60f8307b182ddc17760ef68ca2c2f2415d210b08f22c64140a0e1051023d838f41ca21b788c22c5f041c8d10458ef482ef42be117858c40852c428091385878387f8416f60fdd09c8446160b2604028f42c14f41de5168587b482cc41ee21ff88e42c48840c01148585598185c0b1e15f902ea45c1608e60fe502ea44c16160a040507518154a320b0601025882ac415a218088d02c2ff41e4e04f70844450160c0204b10f8c87fe615a205808bfcc17941da205d508cc812c22bf30fa50239467e615b60ad288fcc163c3df31d890bd045be60ab205808d7cc3f240b760a7b05dd839ec1fce17a10bbcc2da40ba91b79856383da226f30fc9055982da408ca1179892483df23cf30ed1058c459e61f920b0705a386d2238f3058b071d861e608a60eb2883cc180415420b21078246ee60c020fc9025882ac415a20ed10dc447ae61d9205c90d5cc180409620ab1059082d040b0110b98783874241df91739828c86ce61f920ab307f483f941d920b87022382eec1cf60a8f053b850e608e60fdd07be440e61d6613410c7445f6617fa0ab305a983b8c17c6050302418137c17b20605023382eec3a9114d987e483bc417d204c5076c83c1236b31da1030344d660c0204b1030382eec0b7605c702c08182416311259826682cb238b30fc90b88839ec088e0ec9020c83fa415fa05d50accc15dc09f60b1688ccc145c16f60f068b4cc10b417811a9985fe839341e460f4c8a4cc3de415f2109982e18124a3e330f91055845c660b921d910bd044c660c02055d02e483b2415fa0ec105c4810741c99121987e4816ec14f60bbb073d8181c168e0ab10528812a23bd30fc90559829ec2be20e7b02de82d1c0b1e17a10ec4812a231d30b930201443a616020ff102a445da614961b69859d8532226d30e8b02258152c0b160a4b05a582b6c1676055b0a6484a4228d30e330262461a61f9205bb053d82eec1cf60b8705a385e840b920e69025447aa61d16044b02c58292c085604ab0c58462a61f1605aa8854c100c288210308b94c17541fce051705dd82dec30920f070558478a6148606230201468a60bfa0e6305318100a28530ecb05e58162c16960e3b07ed873222793060105fe82e641f3204b888e4c14f435911ec98db883caa2d930b9107b446b2614fa0f7c8964c39b40a391cc985698532609660b0b08e04432617760b268fa4c3bd41601174982a981812369304a90768812c23a930b27077b865261ec60bb888a4c39440c591e4988c0839341cf60f968924c16f408e51c4982e48764423011849830083f240b760e470dc4c1604172204a88ec4c14f408e51589852582a6a33130bc9074c812640851168982928568235130b8705dd83d9a391312d107c145226087a04a88c44c7a4415a5108987dc84b4416c60f828d84c29740b6a0e4c8e84c2dec1ced1509871e841423213060105478163c17760e7b0303829ec156218098228816022013056307c147fc60952047307a3813ec1f1d1df185dd82a3a2be305bb053d82eec1cf60fb702c786d0225e30f8b051d473c6149a16910569463c609660a530f60840841d651b7182c582b6a26e30bdd07ce855c60c0217a1073d829ec0b02045105588181c1e0e0bbb05bd82a3c1cee13a08dd8c3eec08f60e868ed8c29ec0b0115b18200817f417ea0521020182d2408b61cb182c5810aa29630e7b053d462c638620b488858c3ba417291f318580817c408511b3182fe8138c09651d3182a88181c156119318728812a22263040107d882c04096a052107c6470c617920a99078c810a22063040105308158416011bd182558292c1cb51dd185fe83b0c23a119d1872582c6a23a30bc3077947b4609b20a648b68c2c4c09b204f88968c2ff41f7204a3025c4634617fa115107c1810e409720bb902ac8148c08f2060488a8c2ff408ea0f59029682d0c1f711c5182018162c08b5185182c583daa20a30f070ff082dec147a1391873b83bf23b230e7b02234564617fa0b2302918182a3d23044d0b48c176c1496051a8948c100c0c260ad28a48c10fc0aa20b1e8848c16fc0aa20e9e8b88c3f2415660b47030b829dc0b1e17a1025482bf40a320fbd02ea82bcc08e51811854f815441d7d1fe187e482acc0c0e0f0705dd82dec1c8e0a8f073b812a408e60fbd057e4738617ca04728a70c102c0ba918e1830082ff417aa0435021f838f41dfa18210316465860816047288b0c3f2415660fbd028c811cc0baa0a8f05dd83f9a20c30e7b053b47e861f7a04728bd0c29dc0b1e13a18a0083bf23b430bbb0233456860c020bfd05cc83d3c165e04ef0777811bc088a0be108c0812e41cf60f268d90c2f24172a0ee902a44548608020bc90580810a40c42049907e8448861ec20ee102c0450860a6a05cc8c10c670416ad1021872d8292c167517c185dd83eda37830b0909e0c3f9416311dc18200811842c8119c1823d811da23830f0b075947b060bfa04b3027183e4c08051cc185c38111c17760e7b0547829dc36831401057e44d061e1604130569455061d9205c902448790616e205808b20c398416011a4185dd8391a248304030580851060ab60b4b02a5441060c260ecc8fc0c39a41df9178185dd839ec0b76044702c0812241d91118182c785004310116818300829ec088e0581078483b2231030b0705a3829dc2e030ab1025883f2415fa0efd030c815a409511e0185dd816ea2c0305a505e282e52240304a902688160228030ab3024582a2c08e5) (ReplayFast.packedGroup 6 0xf870523811ec16f605d702278129c3d571a8b0b55c3e0c16460ba305dc472ae0c020ab30e4583b24170e0f8702238291c1776047b073d82dec0b760aa7023382d9c0bce0fd7075b8103c151e0ac703138175c089e0b0702538160408e60bfd07ff84d2c1f7e0571059e86a2c1f06060d023e82a7226970601029e8692c1ed205710f198128416611a4b830083f2416a604690528811e42d161e330306812840b420553028281054148a1a228b45c43d435171dd107e9817b2391706010244816042e06057e8f85c2ff43ba2054d07a182d0c2389150b855982fcc3415110b830083f9c2f0206168d05c180415661173076482e1c088e0bbb073d816ec09ae0fd705838185c1eae0a7702c08175408160f1d054e839b409420ff509b9810f41ef9137385a982cc409620e510536445ce0c020fc907ff812240b0205bb0b8182eec33660b8707db810740b920e6907be83efa336706010559878cc17760b8707f383b240baa04890205816041f76057b0b81811ec16f60437056b84b223c67060102dd8135c1fae05810736812240939103385bb813dc15ee0bbb073d813ec170e0b4707bd87b0a3da7136902fe45b4e0ba20b308d69c16041efa17c102dd4534e0c0205810dd882e223ea7060102bd8129c0b020a3905dc4554e14d60aeb0ffa4454e09661cdd02254594e17fa0ab305a982be41ef204f3084c4414e321a0ad28fc9c39ec160e0fa7030b82cc41ef20bf902ea4464e14e61e938a26812ca2d270b63080446a4e15660b8702238730417760e7b020582a3c3df11b1387e48185c162e0e7b027d8111c0aee11b48b09c3f2414d20b690b8c4704e0b7a0f7c8a09c3f2433c60e7b022383b241fd2041902ea856641ef919e387e48185c14ee05d5028c83df225c70fc908b08498c1cf604470fda83b241fd205d5020b82c5c08f604fb025b815dc1e7a0f7c8931c2acc0c2e058f0b824618e151e14a3074747e8e0c020aa105c446e8e1f920ec905c382eec1c8e04d707eb812a41cda0bbd078e4728e17ba0a7e8a51c2eec08f60fb702db86b222e4705c907648548c1f911d2387ff813fa2a471ac30b404648e1cba057e8891c11cc151e0bbb0f124688e1d921a8907624708e156605b308e44608e0ae2057e8811c3d640b011fc3873d829ec35711bc385598185c14ee058f02ea865841ef91ec382e484b0c1d911ac382848720a2587060107e481224350518c38205829f2218714e107be47d0e1f920ab302e483b2416e20e71025483fa4083205d507be82bcc1e791c438236846022887060107e482a3c0b1e0f8f05dd839ec09f60b87053d83d1c0b920ec90d41c160416121c838738812a2290705fd0201838cc25e20a5a8b81c3f240b760a7b05dd839ec170e0b4702e483b240ae20b0902544700e17760b868a01c41841ef9180385ef83f3c1e7e1bfc8bfec2cec1d651bfd82fe812cc09c615fd8e7e815fa33fb0e8b02258162c14960adb0db482b4a39fb05fd09ce87f74083e0eff05ff86ef42cfa14c905698622415b60af50e28459f60bfa0e3b059d8162c1496041b072d811342f7b0af5020146ef608021f3d0a64838ec1676058b05258106c08960a4d0226814d41e6a1a3d02df47cf608020ad30c44873c415b60535079a8162c0b7e0e8b0d1ec3eb416020fc102fa84dc416fd103d879a87d223fbb0fe309ae83bfc31ba1edd0309843142eba05be8f6ec17f409660403072d8737614960b3b0c3c463760a2605bf084885d761f5a0bdd0b3644d760bfa04b302c98188c089a041b02c5838ec1d660513074f816fc1dfe0fad05ee815442cd9139d82fe8107c1dfe0bff0ff6853241c760b3b02c58292c08360f1b02258396c2062056f072e84f341f5a05bf0c74810040c26053502c683cb4084205cd07c082c023fdb04b30fd6857b415a61c79056d457b61fc60b93025986bb4309a05be8d76c17f41f5a0bdd0b3684314080618f102ad8397c169619e502a583bf420620e5d02b7459b615620607028382eec08f60a5705ab849623f5b05fd05c9856b4082610a90d66456b6080205fd025982b4c15b60edb02ed8162c1f160a4b07458116c09360f5b028d840c40806056f072e84f341f5a05bf029a8163408420b0107c081104179a0e7302a144f3631021c49073d815c414f6044709c2848d2359b05130c6687ad2399b18810ec883b22319b0fad02df443360836120d028d45d3620620e8b02258152c0b160a4b05a582b6c1676055b0a3a44936096605130a26c2e4c309b04530e864413615b6058b0bc6c116c31d11b8d830082ff40b920b8707c38111c1776047b073d816ec16ee0efb05738185c0b020f8302ea87b4417811d0d8bfa83aca2a1b042507af464360bfa0a4d0f14811322c1b040302c983aca241b058b05258116c1c7605db0a3a47fd60bb204c48bfac17f41c760b3b02c58292c15b60e5b094847bd61f920bfd05a983ef40c321485023c84c1221eb0bfd07c182b6425a11b75830082ff41dda0aed05e1849d41ed204c107e6839d224eb0ab307b9810ca28eb05fd02598114c20711fb58300829ec088e0ec902e4818243c8119b58c2a83aca236b1f8102e447ad6356a16b58292815ba356b0eff05ff847541e7e1c350a00815bc0afe0a8f02c78397417760e7b0e248181c170e0a7b091ac6ae41d911c3582b783a7c0afe0e5d08c0871241cf614d5053d8111c20aa1b5488eac180417fa0f990577811bc1cba15a08a6ac3f2408d214c4886ac2acc214a1ce10ff246d561f9211810e24871641cf604a9090c8111c1c8e0ec905dd8181c35711855828982b4a20ab0fc90e2483b2414d21ab90ecac2acc1e0e1fe105bd82bcc2721169582dd8391c24011295830082ff40c0e0b0705dd839ec0b760b77079382ee41f720b5902ac83e0c147205808d0ac29ec1e4e0bb907dc83f642df110158e2882b6a3fcb17f902ea85ca40a2e0ad105bd8731233cb0fb70f00868923dcb05b70972811ec1f7512e5875b816dc1776047b03038151c37711765830082ff416a60e550245850041d1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9307934d08616a60f2702fb8652250430fc905a38399c095205e5076882c124f830bfd0793813dc258a04b891e0c3cac6382058b0309867e24b830fc90fda815c4095131c182fe812ac14960e5b08c24db063f5e39409360c180417fa0a7b079383e5c09ee0f830d4c8158c169a040d07d1816040b8205b897a0c3f2466820ab293a0c12a40c12058095a0c10340b013341871e828f43f4204a896a0c454c0a2619fc92a0c408c1f0539418a2f818041f923c810a0d875fc550204a907238151c168e0bbb023d839ec0c0e0b87059383f9c1e6e0fb705f3829ec0b920ec90544812240b020b4105608ba0453020b3107fc812e253030ab3020a85f7c0b66101e9740c17541d3e0fa50bef8407a55030b090764840fc170d3c8182bf818041f9215ff1d00812a41c8e054705a382eec08f60e7b030382e1c164e0fe70743829ec0b920ec902ea82dc42d0205810fd182c84166214bf0af74e8063f6a0e7b058383a9c1cce0ee7030b829dc0a1e05d509bf87bd41da20f7d059883f74387e0a648affc3f242e720fc902548391c0a8e0f4705dd811ec09f60fb702db83e3c37de137f87298397a3aff060107e482acc2066141b0b81848fc170e044705dd839ec1c8e05c707eb8293c14ee1711025482c24177a1b3907be82c641fba18bf0239452fe16f204b88c5fc4cfc09a2063102c082dc4227d133f85fe814cc0c160aa3054e444fe17fa0f83053a86e32347f124d0569448fe2a8206008e1fc15e41d260b048c1fc15e40ba9103f85dd8677a3fbf05350c7445f7e1f5a17110e668712420a21fc28cefc3f241c8e05c702548180417fa0b0905de83b2437460b8705dd83a5c09ae0fd70247839b4163a05a3092f812840a19125f858c86f0428dd145f823685c441cf60a7b02438161c088e059707cb817241d921d1f030083f2416e21fb502c0812a41d420e47072682eec1eda1fc48e8fc2bc40c020f01076086a641c9a0b0d058482a2425861845098c4407e15660f3d08bc45fbe0a260b728df7c2acc17ca1c6f0a1c457be15661cef0fda855bc1cf60af307738299239df0fc902548391c0a8e0bbb023d8139c1f6e05b70f37455be1f9204190a0187ed23cdf0ab30532816cc1fba1ac88e37c630c1565146f857283cca30df12e307ee8504a3f5f0fc90259818a4211e0b0b078583a54251e1d2305d78177c0bfe0aff07f783f3c167e0eb3071d8162c1d36174f025f850bc088e0e7b030b811b42c261a9302ea450be0c020fc905fe817241d920e710734815c408da18690bd0816041cf60ea107cb813dc23ce0b4d072682ad42011174f8786857f42c9e16130d89817543526182302e44593e1ffe104f05f682e72389f0bfd05a18170c1f71104f82bf815c4087a167702e444e3e0b920f870223811ec1cf60ac7053b84de41ed1128f87ff812b409fe16130acb4423e1f921777053482da4174a046502e482e1c1f0e044705dd811ec1cf604d7054782b1c092e05d70787829dc2dee1ef709bc815b4218e0f1e8f7bc3ffc093d16f787ff873dc26f2049e8e7bc3ffc0ada049f0b098416c1e3d177789a38748c276e057f02b8810f40b9217190b3bc2e1c1f0e0bbb023d8135c158e049702eb83c3c0ada1b7489dbc4a5c0bbe05ff07f782cfc2b2e12b707428545a256f0fc90a9b839a40b920b87022382eec1cf60a8f030b86a5a2a6f0fc905fe82acc16a6105705d68595c342e05d507f38105c0c2e0b1705dd811ec1cf604fb05438391c154e0467075b82e9c1fee044702bb85c8c0b920ec907be82e2408d20a7d07f9816cc20f219268b2bc2acc151e186305dd83f9c1f6e10c2882bc6c4c1dfa05d507db82eec151e1a168acbc12b4362605d50d49853540b911a978d0b81752252f0571021e81724170e044705dd839ec1d6e0a770e1186f0a2a2f0e5f074f811b421aa186908324685e0c020fc90f13817241d920e710734815c408d2047f0fd38534c1d421ee688f3c639c17f91ee785598659c17ca047305398559c30b518e78bd0839ec152e0f9705a68393409860b748ab3c799c17f9196785fe8469c3ccf0bad0bd0839ec1f2e04f705a683934098610088fd3c2acc2d020ee5073d811cc176e0a770e114469e2d4e0a730c2d45a9e17fa0ab305a9811cc08160f7d07db811dc1776047b055382e9c1fee1927853c852641e3d1e2787e482acc170e0f87022386a4c1776047b073d82eb4154e0eb705d383fdc14ee1c23023986f0c17ca0569021e829e42ca60f1e8863c2bb41dda0eb5021946d1e2326047289a3c18041ffe10330a0d87aec09120a8908fd817543f0e108702c085c0c1f7d1f878d43839c40b920f87023d82b1c15661cfb08dd82fcc08e51a8785598542c39560473029e87baa210f0ab3073881724170e0f87052382eec08f60b7b02f38123c158e04a708038105417e61cfa8803c2acc1ffe0be50239845ec3c360f69059e83efa23f706170885839ec1ce2044702e4473ee22f60be50a85839c40b920b87022382eec1cf6040705838626a22f70ab307ff811cc39560e7102e483e1c148e047b05bd82b1c0bae044f0253846ec21360fbe88ddc14f42d911ebb855983b24170e0f8702238291c1776047b073d82dec080e04d707eb8123c158e049702eb83c3c089e0b07030b829dc094e05d50fcd86a4c29b611db0239872ac0a7a1d5a88edc2acc0b66040b0de183c74087a0e6c8a6dc2acc17e60473029e83df41fda155b0eadc39c42d91155b8df582ff420b616ab05fe8180c1e6604e5072983e7a30b71e93055f4416e0ae21b748fcdc2ff415660fff07df815c42d360bf3023982cf43d55169b83008426c17ca150b07808626e172216d2884dc180417fa0ab30239872ac167a0f690d4583d0439111e1b830083d0425a204b9056283cca28370a8f0a2182eec09120b87076446fae0a7a186b0f7583b241f0e1625097547bae0c020489030e86b4a25d7060105fe82e1c1f0e0a470d4982eec08f60b7b05d6816ec092e045702c083fd43e160f8305ba82c8c0a99186b85fe815c40b92) (ReplayFast.packedGroup 6 0xfb7073b82eec16f60f07114c4836617de25a89facc7d141f712f59872882ac40c0e050705dd811ec14ae049705ab8133452b1255985fe8c3a40c59295985fe838f41ca230e908a44b9661f423059152c8c8440c5d2a599e2c814bc1cba04ae9e2cc3dfc0ade0445029283ab430052859829284b4260b30a6f072e83b7a7f3305df07f786cc41f9e05ff120c812fa6733060107e482acc0b760e4702e382a3c493205810254811cc1d1213c09b4cc14dc166e0bbb073d82c1c453304b10558811441ca22499830085a541f912899830083f24156619e5085287b1409fa0e7b05de816f414f60a970239864140c0e050705dd811ec1c8e0a57056382d5c089e04a902668e9a41ca211490760811941ed124199bf4829840ac20baf059f810046bd20b009bf4c2cfc4fd3057f07ce8afa640d20b7e99f4c165438621ec916744b7a60b5a20c89af4c3a2c0896054b02c58292c16960adb059d8156c5ed126e98c5483ea275d30aa702338dea265d30ed50a008b2c41e612ce98556868fa69d319e5056883bf46a9204b09874c15d41d860b2c9fb4c394431c12f698756851d26ed30fc9077e855c41f6e0e7705dd82dec1c8e0f0712b4c12c4156204d10c984c5a60b1e0e7b14c84f9a6151e10a505dd85f124cd30ed11ae44e9a61f920ab3027e82ef40b7a04cd0254811cc229204650ee8815d240d30ead027a84334089937a9823c810124f530fc9055983d7409ba0aaf077782efc0a4a2f8892d4c180417fa0f990b444c6a66d521a250c828aaa43b2936a98c828791429aa10509554c38f41df932a98e5183bf245530e9307824f2a60b1e140111144d2a6156604ef077782fbc224530a982828295409093f29822d8396c0ab6058b052582d2c085604ab02a58c5425a530ed50a0082a3c0b1e0bbb073d82e5c5b913e29853d857c41cf60b4702c78bd042f41322995a083e0a44530b47053b8163c414217a09214c3f241ffe04bd075e83df409d2148897e4c2acc14ee058f0a1c4ef260b9a05a902ee4cf2623020e7b07cb8b72673421a049ae4c2e94095125c99b1085c4273930fb7053b82eec1cf60e4702238e1c26d9304b30289839cc1d992ac98c28810aa6593060105fe8afc4631205809a64c2e1c1e8e38709c64c17f415ea10150d1f483260bbe0baf18c8885c41f420bdf0222816641f5e254902928a6226a93043d09c2495260afe0bff10244a5260c0e0b0705dd839ec1c8e04471150499261dae05d705eb82eec08f60e7b02dd8391c1f0e0417023b82adc7ca12049821783dfc73112f89872e82df41f6e0a77073b82eec1cf60b7b02dd8111c1e0e1eb89cc4c82245313268902b74c6261fb20ad113e082ee40a460f049344c17f42062056107458152c0b160b4b05658106c1e36055b0fef8fdc241130f89072e83bfc0c020fc905fe8ffc41516140111f88d8c4151e0e8f02c783e3c0bf20bbb023d839ec09f60b87029383d1c0b920ec902b88970409520481058182a0c0a120e391a104ffc61e7e3bf097f8c2cec14960e5b0c744efc647e236c095f8c15641f220ef891f8c18041f920bfd05cc83e6408b20eef02f782fbc1e060e831a10839ec168e0e6702c78500430060e85131083dbc095205e507688101241e306130bde4fdc60b1a2f7182fe82bd408060f2d11884adc60c023e2105fe48dc616a61c4f02494b5c616a604050582810e40aa5297182ac83e441ef12171998882a141d0a0a95078a8166443a20e55056a8122c15160bdf1b688a1c270e30e5d11504a1c60c020fc90559896c41d6205b1029483abc0b5e052f023982f84151e1c030564496c60afe0f7f030083f240ade0e5d05f08d2c40822061102e782f3c166214011658c77c40c0d34b185fe82acc17fe363102c182e0c15c60ee305f18140c09060a5f054f85f644aa20b45073d829ec0b0e04470fda8d0841d92123f0fd14d8c60c020fc905fe85004151e058f07c782eec1cf604fb030382e1c164e0ed7058783d1c0b9213c902b88970409520bd5051a82c0c173e0ed10219812c40afa04ec90e8cfd440a4a056f1b68c3d7c71a238e1020d82c6c0b160e4b074583cac165621509c68c2d243d520b2b0ce88a9827ea338e1020d82c6c0b160e4b074583cac16560f7f05ff83bfc54a1255187d38a084174a392098a8c2d2442a3279107a44f9460c020fc90764817243e8627209528c2f7c085e0f3f020f83ebc7f22056f0c918c14250a30f1107d44c1460ade0be11b604fe4616920f4907af89e4608020bc90238829c43e612391821482cc416a205e89ac8c17943de925918239829cc30f12991853d872126323040105c28dd843b822c9116b08e444149a044d059a8188416012c9182ca853241c760f3b02c582d2c1d96041b0555810c4089a0a91024885482662310cd1c7048c46179206130820850840b5205909c88ca84433120f2b02558162c1496041b056d8396c20a52a119f5083f4264230e5d079748846179205fd02598eb8449c2058b0215817ac1fd60adb056982e4c08a60403072d8156c14960b4b025582cec0a961c310759840c41e920b4902b986514226204289d70c8b8422a604130cfe48b8620623ce1820082934207a044c9270c5e340bf938e18200817f4149a044d029a82cd470c137618cfe8144c0966044b0f698292c0b2617fc96b0c17f40966041b028d8162c1496045b071d8176c15a6061302898583254c30401081882934089a0535059a856c416013861877a82bd42481306187e4815441e620ed10266812a4174a0e3d07b483bf4165a062d058982db40ae939a185fe89b0416c60fc307a64fa861d9605cb0a148162c1496045b028d86432454325c102e44f2860c02058f0852839ec0bc204e10ed84c2861f2205809050cbd0415f93f21830082d8415c205809390c15c44e813b21879082ee25643046d07ef4cc8617920f2b05d5810a417e205e89290c6f4434513921852882be252430b4b02a5840c242430a7105804f8861fb2043912a04d88623f20ab29310c3a141ede0b6f09e482e9414a2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab305f882b7c16661e93054e829cc2491342d856884dfa485b040114e6817f2505b040102fe83c2c29920e3b059d8162c1496042b078d8166c1cb62f4d02a483bc47d9a29cd858083bd41726378c9f66c18040bfa0bfd05c082cd40b020b8d07ba82bd40806044307c187d4c094630cd872982e8415a20e5e97a6c10040bfa0fff05d88a53416020a4107d882cd40bba0b8d107882f32529b060102fe82ff41f820ef502c082e341c6a053502018108c1f060f5905e083e441d3d384d85f883da4176205489026c3f241df2266905984de3659ea040293c6c68540c013b8d85ef83bfc17c223b5030083f240a4a04451dfa8a524739213cd023183eb44c923e0d1e8683b240b92057105b8887d417760b2705dc83ee415420581053d839ec168e04a90c3782fa42bde0b7905984f436170e0a4705dd82dec0b760b77025388436772a137e9f06c506c206631f50ebf83e1c088e0a47021e815c4271e1379023d839ec16f60b91052886f0c0c4e044f025385a2a77eb052502228db0267eb0fc905a3829dc53e92df587ee839f424c60f95058c4a7d629120f7c98fac5c0c247d21f5830083f240b760e4713a049bd625a23f589d7ac3eb446e20e53072f8cb241d3d2cf5829a82e3269eb04bf02ce82dfa71eb0fad0bb24a3d641ea0e5e987ac81d47ee920f5932a816fa7eeb137f07c2811b438863ca1073d829ec0b2e0f971e1a815fa6aeb0625056f495d609660eb31214814ec1f160f9a9f3acfad409652e7587e482d1c0c2e0a7702c78175426f20aa5025482e5409d20bbd07b2817cc5f912075856a886d27f6b05bd0da34bed61d16054b02c582d2c15b6055b115a48ed615aa140105478163c1f1e0bbb073d813ec699121b582368b4a27d6b0f2b055588f040b160b4b056d83cec336922b58952817f2796b0bc9025982e540aca0b65021483acc1dba17ee9f9ac185c14ee17a1057e83f24156625c90b888102c2ef12d359caa8107c0c020bfd1d1a82f541faa2b2107ef811141fc21e489d1acf5541eaa04bf02368af52786b060105598679469d20efd057e816041fba05b50d84811cc353205bd05864af561fc2060105fe8710c1cf60a7b079383e5c09ee20d507a682d3475aa05c107e18c8a275ab06011e6a83ae40b4205809e6ac2ff441aa0f4d05a683ae4176a0fa307c1483562d260bfc9faac3bf415fa0fdd092449d5614f60e7b12e485c4417ca1af89eaac12fc08da044507f08cf2272ab0f0d02ff8815262ab0fc902ea84de409520bbd058c499561f5a3e2918d44a9561f920b0705a38185c504204a9076881794307e0b30982ac3eb43d8920558d988ce543a452f95853d83c9c09ee3b9585dc8adc41f71339582cc8a654095a0fad07e7883240b7d399591b88cb22532b3e9507e78b7a40b7d3e9585668db940b8a0f1507e783ebc17be0eff05ff8e4541daa048b054583cfc0c020fc9055983dfc08e6058f073d829ec5a2a041103088cba25a2b2515020f872124a2b2479133c4e4561f920ab3140a83d7409ba0ecf0777828fc09fa0fb705dd816ec482a0e6f021282d7a482b3f21022289ea2502b37e507c4810bc088a0be10d5a4df960ade042502228c794085e3e2902af83ab4083e05df05d787214300531e582ef82ebc1d5a174d13f44db961f9e2ae507d78919255cb060107e482a041d02041103088144416220b2907948173c179e044507988181c0a0e0bbb023d8119c16ee0a8f05d382d5c099e0bfd05598899408e62c6507c18394c159e0be5021c8101244cb0a3d078982cb258cb0b1305ac813e248cb3179054283a141e7e041f05fe82acc1efe38a5057183b8c0bc60be307d98140c14be1811054f895441cf60a7b054b8721415620507023d82e9c16ae04f90596814b40ab20bdd02ba4e2967c4a0bdf0e4283b840b760a7b05dd839ec0c0e04c7078b8155c1f6e0b47072b8163c17fe1401074f8c1841cbd3e2585ff83f2417fa0ab31d7c8e3140c3e059f02a88da647cd234d9156c82ac40c0e0507058382eec08f60e7b072382a9c14ae0b77056382e9c16ae0f27053c8133467f20a3d071e82f745e820473025483f94498a297102ac85b440aaa1c889262c926477f138c5830083f2415662145059283c94094a0bb3028f8154415620607028382eec08f605bb02338103c174e397890a2c18041f9219e51b4c842943dca1ec5073d829ec0bf60487079382a5c09ee190518d48181c0a0e0bbb023d8391c0b8e0aa702338295c158e0ba705ab83fdc099a3e051082813f4790a04510728816040952249907ec8179475d13c85830082ff415660b53031682cb41d860f830549810e40b66350502c08956415a20f9d1d748179414f93505830083ed40b822899142c82d72420b0bdd078f4f8161f920ab302a88cfe4147a0e3d05ee8bd0408e604a905f283b4416323bf90c68815640aaa04c9077c813c42d313bf999cc84d6416b933f9830083f241566062d027e82cb41e26047307de812a4174a0f69076082db45eb13af9872a82d54091634f902a88e3e4156134f9830f8147c2ec938f9830083f2415660607028382eec08f605bb02338103c151e0ba70a00812940b3e051f1cbccb5c452e21ff898bcc3dfc0bbe2bb9028583b5470f1267987e482a3c1f1e190905dd813ec0c0e0f4712b4491e60bde34a89c3cc2ebc17be0f3f17dc82f8445b12fb9877f8394c1cbe0bff0bb24aee652720fa11c9c82f7c7d720e3f029f8fda420a204450a4882ac27d730bfd155c82e0c088a34d919544aae60c020bfd1d9c82e641f320bef078183a0c79520e7b0793817dc16a6044507b183ae276732d3902228d3641dfa0bdd073f4b4e6088a376905ee815fa72733f99172c4a4e6175e3dd907c482f7c47b20f3f151c817bc41b12a3990348394c088a0eff05f087694310234d9073d82bf41dfa0a7b051e82ffc156631a90239816f408bd23d9822e8afa27bb305fd116c853241c760b3b02c58292c0836044b072d83ab4089a3ce10bde4ab66156215091bb448b661d5a10cd1108815ba69b3) (ReplayFast.packedGroup 6 0x4ab02c58292c15b60e5b0d1482b4c7cea0e9f07f1842441df12ef3854a8dbce45660e9d1a7a841140a6222a89179c3ffc175e0fcf02ff82bfc09fe05990756892cc152a0f15074f8cdcc2802316916c94cdce6ce60be10e42815bc14f60e7b07af88acc1d3a059d1a7a8ec4c7e69367387af8bacc0ade3f130231868a45f2a1295072d839ec14960b4707e383a9c1cce061702878163c167630b307e481754174a04a907688cb4c16620f9105bc887d421920fb89759c8acc1d3a059d1a7a8ec4c7b26057e9159ce5543452055b14908fca249672f3302b78eb4c0afd30b3825982acc17ca25909799cf8cc72aa1a29022d8396c0ab6058b052582d2c085604ab02a5870c420622ad307af4f8ce1d3a059d1a7a815fc6ba60e5505aa8500415160a8f07478163c1f1e0bbb023d839ec09f6060705938169c17ee0a67053d83d1c390a3af50ddc4d74e5e06275516498721409621a25076882bf41dfa05bd11694eb4e1cba3b8c9569c109462a132d39ac8879e245a70fc9055983f74087a1ff09269cf94c0c0138d3830083f24151e0e8f02c783e3c1776047b073d813ec0c0e04c707db82f1c14f60f471329810f41cfa04a91f29c3b441632211305984994e0c020fc907be82ef409520a510b424b14e080205fd05c98100c0a6a0b8d077a83cb416020e5902a28150c148204db0ac4850827b272c930bc24b64e1caa0b55054585004151e0e8f02c78e3d41776047b073d82c9c0b4e0bf70533829ec73292c9385598181c1e0e0bbb05bd82a3c1cee3f549f89cc1441d3a33949b89c10ac241a052a9d89c3f3c79060a85074281614170a0a95074a81854162a0f1517094844e1f220e8902c04b84e17fa0baf02ef82bfc0bfe0e5f074f83eb40b7e04d31828815fc6ec60a8f07478163c1f1e0bbb023d839ec09f6060705938169c14ce0a7b1f4183d1c390a2ee30fa282d0c49c52ee3830082ff425a204390291815640b020ad11854839e4166124e3830082ff43e8a27c1056183f646142204c9bb1cf08c1cf60a7b0793828dc09ee3e830e42812cc15660e9305c98114c1ea624631631811cc14e60eb3059d8828c1496044b08184b18e0b7a0be51b514918e0802060102fe82ff40c06044313e08100c29060ed907ec82f6414b6055b02c082b7c1f160b4b05c0813ac0a960b0107f8813126d47060105fe83e0c4dea0f230591856440ab20a9d05a78160416f60567083c4828e0bfa04b307ff838ec1676058b052582b2c08360f1b02cd82d6c1cb604030221814d44dea0b8d052c8bdc41e5a05430766817341ce634ac9e11c2f240bfa0b4707e38399c0c2e0a7702a78da0c15be2f43071d814ec16760f3b02c583e2c14960b4b05658106c1e360a3b02258396c1556103105c98114c1ea604030719814d4171a0ef517b883cb42aa605cd05f883a4408512f43992183cac0956058b05258106c1e3604bb02258396c2062394382fe812cc17260453020183acc0a6a248305c68a90e1e5a36c89921c2f2409660ab307498114c1d660a730239816f417ca0f7d19fa8182c087a04e90768828cc54aa042918aa83d7c1f420471077885364559205489f41c29ec390a278c9b41c3f2409ca05d509bc812a41da2347c9e41c15fc5e063b8d02b74920e15660a730289811cc16e60add0e094bc0e67ba0463073182ebc0bbe0aff07e7817fc3452045b052d8396c0ab6058b07c58292c16960f4b0215817ac087604bb07d583bac09560b3b02a5870c429921031020083eb4088a05bf1c3e82c042a1a39fd073d829ec1e4e04f70e428843273fb0bc905a38185c14ee058f1dbe82b7c1fe20549127e813a408520471075482f4c796924fd85e483f2467ea04a9025e82aa408520f5102b2817a276fb0bc907e482d146cfa3c7d19fa812a4097a0aa909bc810a40baa0f510732817a26cfb0bc907e4817c408520aa902548f1f615ca0e53173a4d1f6177a05891c1e4e1f617020b35119e816ec1f760a7b05dd811ec1cf60b2707f383edc178e0b4702c78af74417a0fb9055c814c4757a0fc5056f82f6426fd3abd85e483f240a920ef1141e8c55408520f950554812a45bea19e2905ec2f2414b2054107af83a44084a0429141e81522467b06010e428160457ba3bdd073d82d1c1f8e0617053b8543417920fc902a483bc4507a04290554812a4177a04d11c1ecb7d41ef9283d8d9082fc4154a0adf02ea8394c09ca0e5e9deecbe5426fd2bdd853883d7a67bb0fcf169a8177c175e0aff02ff810040c0205fd07d6816fc6ec233e90866840c4088a2b9d054783a3c0b1e0b8f05dd811ec1cf60b7b057d8181c164e0bfb053d813dc390a3b9d167482b6c1db6058b07c58116c0996049b05cd83d6c5f3a040302218184c0a6a26f505c6829641dea0b0105c0891b40b02054107888d0b416612f9d857a82e34166a242c9dcec125450592b9d8a86810040c0205fd150e82ddc1eee0af705dd811ec09f606070593810dc1ef632ed0e4283ff408860613029a89bd4171a0a5907ba83bd416020b8119d68160459d20edb02ed83e2c149604cb024d82e6c1eb6052b1236815240a820ef10788892b416621f451d904a876080205fd10f683eec08f60437197683ff40c26053505c683dd41dea0b011dd68ceb459d20edb02ed83e2c1496049b05cd83d6c0a56246d02a4487b608021c85127682c041dea0b8d029a8cbb60bfa2ced17f88532259db05fd08268b3a249db0401030082ff40a020b81059a81604171a0f75057a88eb40886061307c1828e4675a2ce9076d8176c1f160a4b024d82e6c1eb6052b1236815241de225ad071b82dec1ff630cc9236c100409660fff052083ec41c820bcd02a1839cc0bb93bad8778811244b5933ad87ff8bab2475b05fd02018e3242ed20e5a92d6c2ff41ffe0443030983e0c495a2ead8785853241c76058b078d8166c1e5a104102e68d2b61d2205dc9256c2f240bfa3e75167485fd415b60edb05ed8162c1f160e4b07e58132c09360abb05f5898b408520409074881504179a0e4305d48f2d24c5b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x16011e5a815941ce6042905e6811c41d2210e892ddc1004179204b307598174c16ca3cb50752810a417e20abd1c854caee59d20adb076d82f6c0b160f8b07258116c15760beb02fe82e4c3d26040302d283b4c7969333b8200817f417fa04b3055981854162a0e9f1ec98e34c42b60e4702a382eec08f60fb705338393c09a60e9305c98114c49b60eb30539811cc0b7a060b0519814cc1f06044302018116c14b6055b02c583e2c1696042b020d83c6c097604eb02a58920c69b60b8d059a82c041fe218a502a44d36e091a2a42926dc18040bfa0bfd071d82cec0b160a4b05658106c1e360e5b02018110c0a6a0f8305c6810e45ee20f0505c087fe242b704d305e4817f41ffe239b071d82cec0b160a4b07358106c1e36059b02258396c17260f5302018b14c0a6a0ed305c683cb477920ecc91cdc9c6c08b60a5b02c583e2c085604eb051d8ebac40360fc9025982acc1d260b93022983acc1c660a730239816f41efa043d025483b4449a60b190dac853624e3705fd0259887ac0b160e8b1f0d8ebac0c560b2b07c58392c0ad60b1b1e354f86e0bfa04b305c98114c1ea60403075983b4c49060abb075d83e2c1496061b05b58b14a4037060107e48171c084e0bbb05bd8181c098e056717b5812a41da20b3107c8816041fb222a890f5c10ac08360f1b025d8e50c75d70fb7117582eec0b8d22eb87e4811dc1cee047b05bd82b1c1e0e2f6b025482ef449a52f6b85e482aa4087a0a511c26810a266d705fd025983cac09560aab02c58292c16960e6b020d82b6c08960e5b079d840c434522ce9058a8f1ae1726045307a98100c1d660ed316294c1ae152a1c310795812ac1556058b052582d2c15b60e5b079d868a45ed135ab858382d1c1d8e0fc7053b8163c60aa05bf12c588aac152a1c3112908cfa2455722b3074e8d3d40afe3b4b030a82c541d3e3dcb14a5868a44a560f2b05558162c1696041b078d812ec1e7639429295c2f241f92382b02548cfd41552043d0528812f408520b3107b482fc416a20bb102a4872c46641382b85e4813a4177a0ed1021483df442160b31023882b740c560f1113744f72e179210310524839241d160b8b02258162c1f160a4b075583eac095628cb027482ef41da2042907be82cc415ba28509465c2f241f9204a919fa82aa414a204bd11c84ed2e46960e8d16a0840c246970ab314a5868a46e263e751fda8842a5297040105e483f2408b60a5b072d8156c0b160f8b052582d2c08560fab02558152c421604bd05de812a41552042905f88159472153b8b871d82cec0b160a4b056d8396c345222b492c5c100417920fc9058583c2c0a2a05950a6488acc1c76053b059d83cec1d3a059d1a7a8162c1f160a4b05a5815fc4aea042b07d58112c15561031108582ef409520aa9021482fc4721705e907a8884840a91210b85e48cfd409d20ed1021482c6408e20ef102a44882e390a0f39059c816ec1f760bbb023d8169c14ce2ef313f9816546de527f39b79870c41e56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfaf077f8748c17fe0f7f07f782f7c650e0f0d059f83cfc610d328785ef8166417fe0f3f077f812fc294a0fe1187a4c21e0a72044507298397c1ffe22f302e28135415aa045502aa8d5d42d6a0baf07e7817fc15fe04ff07af82f441d5a040102fe8882c6b560e7b053d817ec09ee306b115983a740b3a34f5147a815fc69f60f0b0a64838ec1676058b0525810ac08360f1b02cd8112c1cb610310d148bd340a920ff1058082e4c166a040305c68184c675934fb99b58d5ec1d1a103105308292417162fb507c58185408d604eb051d82e4c08a605d90a344d5ee08020bc902598ccec771632bb0731868a4151a045b052d8156c0b160f8b05a5810ac0bd60f1b021d812ec1f56054b12dd816940a26) (ReplayFast.packedGroup 0 0x2ef8107c085e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 111, 113, 120, 145, 169, 180, 193, 206, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h79, h84, h90, h111, h113, h120, h145, h169, h180, h193, h206, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b60 b72 b84 b90 b96 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof)
