import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(44,true,true),(14,false,true),(0,true,true),(1,true,false),(5,false,true),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(44,true,false),(14,false,true),(0,true,true),(1,true,false),(5,false,true),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (44 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 1275158531)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 1122313) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 23641312026627) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 79724190736521)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 46732801155093))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 122109330011298504329281668) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 87421443301511)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 6107144219) (leaf 6107160603)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 86322065875085))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 1302559)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454609)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460010125) (.fork (leaf 129363770408741611182047396) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 132504104607889) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 131781917195878797998850196) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132386453901670706190794902) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 139101174472885)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356211759) (leaf 4362592317))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 12953559225)) (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 1679437)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59928551661581)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939107644646129676) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 44535523156041) (leaf 132506252353681))) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 139103322218709))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 140202833862815) (leaf 145080544100153216969867424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15772475619) (.fork (leaf 15504007331) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 132506789159081) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 151125025727869210456785076) (leaf 66528440279127))) (.fork (leaf 66528440148023) (.fork (leaf 66528440295513) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615707)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 8255135803) (.fork (leaf 17114833147) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 1252872095844639916863203786938))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 140204578824415) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4325657) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4227413) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211055) (leaf 4227445))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407719)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4407731)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4473273)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4440533) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4424161) (leaf 4456929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565))) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 9663807499)))) (.fork (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 1138723))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12214255627)) (.fork (leaf 13422362635) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 942091) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 1204259) (.fork (leaf 13422362643) (leaf 13825064979))) (.fork (leaf 745491) (.fork (leaf 1204315) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 92369177608216))) (.fork (leaf 10201030680) (.fork (leaf 10201292824) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 14227767331))) (.fork (leaf 745507) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 109962437656616) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 16308830248) (leaf 11543207980))) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 11677687854) (leaf 123156980039726))) (.fork (leaf 11677884462) (.fork (leaf 12080341044) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 131953610063926)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13825065019) (leaf 14227767355))) (.fork (leaf 15033917536) (.fork (leaf 16107659376) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13825065027) (.fork (leaf 745539) (leaf 1597531))) (.fork (leaf 15033172035) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 13825171534)) (.fork (leaf 13825302606) (.fork (leaf 14227824724) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 16108052592) (leaf 16309420144))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113) (leaf 97)) (.fork (leaf 17) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 13087334531) (.fork (leaf 13087432835) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 91819355463811) (leaf 22541666164743))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 42334217805837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662))) (.fork (leaf 114908697059469) (.fork (leaf 114910844559503) (leaf 1204243)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46732801187861) (.fork (leaf 83418980840614172431630340) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47832447049751))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 48930482233367))) (.fork (leaf 18143619751945) (.fork (leaf 48930482233365) (leaf 48929945329673)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123318403422882320981606548))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 698225385127853240133640929290))) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698373275)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506572230805) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 55528894308389) (leaf 55528894341157)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 26940786663461)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 128104447402121) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238057828838834188) (leaf 130303739125901)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943849737030778894))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702322458773)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (leaf 105015642742935) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117023) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953559217) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 117111478853765))) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 137221566992414602499211398)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 57729259970569) (.fork (leaf 57729796874249) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 58829174317131))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 51132727140365) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232238784587) (leaf 44535523139599))) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)) (.fork (leaf 1712209) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327672045589)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 65427317907539) (leaf 65426781003799)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397276985583665217688) (leaf 1810525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 123709890961617)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435))) (.fork (leaf 6644326435) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15235309731) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 128108474212521) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567723)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 69826438291535) (leaf 61029808201775))))) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 1990771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (.fork (leaf 70926621139049) (leaf 66528306077753))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 136905641107641)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599027) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 2072701))) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245757) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4210951))) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4342025) (leaf 4243725))) (.fork (leaf 4260119) (.fork (leaf 4260121) (leaf 4276505)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4358437))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4309291))) (.fork (leaf 4358445) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4358451) (.fork (leaf 4227381) (leaf 4276533))) (.fork (leaf 4358453) (.fork (leaf 4276535) (leaf 4358455))))) (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4292929) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4292941) (leaf 4342093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4342099) (.fork (leaf 4243797) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4342103))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4309347))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4309353) (.fork (leaf 4358505) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4243829) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4505987) (leaf 4596271))) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4440469) (leaf 4538777)))) (.fork (.fork (leaf 4571545) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4571561))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440499))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4424121) (leaf 4424125))) (.fork (leaf 4555201) (.fork (leaf 4473287) (leaf 4506055)))))) (.fork (.fork (.fork (.fork (leaf 4538823) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4407763)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4424149) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4587993))))) (.fork (.fork (.fork (leaf 4522461) (.fork (leaf 4538849) (leaf 4506083))) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (.fork (leaf 4424173) (leaf 4489709))) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4473333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4440571))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1335435) (.fork (leaf 12080021515) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 15033524320)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107266160) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 109960827043856))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 9664552976) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422977096)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11275624488) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 15771959336)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543273516) (leaf 13087637548)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13423304776) (.fork (leaf 13825957966) (leaf 14228611156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 1794115) (leaf 1794243)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 116562057658446) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 15772270670) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14698578004))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 1794155)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16107044971))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 44] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩, ⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨extraU0, extraU1⟩, ⟨extraU3, ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 15, 3] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [22, 2, 50] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 0 [24, 9, 57] (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 38, 50] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [46, 58, 10] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 16] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 57, 51] (by decide)), ⟨(m.upC 59 0 [58, 63, 51] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 2 0 2 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 0 3 (by decide)), ⟨(m.bitC 3 0 4 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 2 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 18 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 0 4 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 4 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩, ⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 30 0 0 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩, ⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩, ⟨(m.bitC 36 0 3 (by decide)), ⟨(m.bitC 37 0 2 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 38 0 2 (by decide)), (m.bitC 38 0 4 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 1 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 40 0 4 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 2 (by decide)), ⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 46 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 51 0 4 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 3 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 61 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 1 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 5 1 3 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 5 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 24 1 1 (by decide))⟩⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 3 (by decide)), ⟨(m.bitC 27 1 0 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 1 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 43 1 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 5 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩, ⟨(m.bitC 54 1 2 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 52 1 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4180819000c87fa03fa607e81be905f401f4e1de80de902f4867a027a601e81ee907740374f0d74057480ba439d019d302740474803a07da707b403b486da02da603681d6906b402b4f865a025a402d21e680e69819a069a414d004d3871a031a408d20868006987ea03ea40f503753c175007521da906d402d4c3350135201a81ea9c1d500d521aa80aa980aa072a419500953f0454005487ca41e500e530d94059480ca074a706940294864a4125002530f140714818a068a7828a008a438520c280429820a000a43f901f9381f206f24179007930ee406e4817206727c139003921ec907640364c3590159202c81cc9c1990099208c800c987d203d240e903693c169006921d4906a402a4c3290129201481e49c1c900c921a480a4980920712418900893f8212001243f120f88078986e202e2407103b1383620162433120988018987a203a240d103513c151005121c8906440244c111001121f080f09c0e1036120b0803098742034240a103213e090801090f048382018261a080a0901040e04e0c08040904040004c3fe01fe207f01bf1e0bf003f10ef8837c017c619f009f100f80f78e0ef006f10d780578c05e039e20cf004f1f823c003c43ee20f70077186dc02dc406e03ae3835c015c432e209700171879c039c40ce034e3c14e004e21c7106380238c10e000e21fb00fb1c0f6037620bb003b1876c036c40b603363e09b001b10f5883ac01ac61ab00ab101580e58e0cb004b104580058c3e601e6207301b31e0b3003310e98834c014c61930093100980f18e0e3006310d180518c046038620c300431fe083000310fe883f401f461bd00bd101e80ee8e0dd005d10ce88274007461ed00ed103680d68f056801688734419a009a30468006887d403d4703a80da882d400d461d500d5102a80ca8f8254005443ca20e50065186940294404a038a383140114410a200501f9183e401e4437201723c07203b220d9102c80cc8c132003221e900e91c0d2035220a90029187240324409201123f00480f8883c440e2036230588018887440344702880c888244402203c2307080308868402847808407044182204100811800407f841fc00fc386f802f8407c03bc306f002f0867802787c03c03dc20ee103700d70c15c005c21ce00ce1c09c011c200e01f6183d801d8436c016c3c06c03ac20d6102b00cb0c12c002c21e600e61c0cc034c20a60026187180318408c010c3f801807e841f4207a01ba182e800e843b401b43816806684134201a01ea183a801a8435401543c054039420ca102500450c01403e420f200721c3640164203201d2183480148432401243e01201e2107108188068860a2002210e100610e0420082100100fe0c1f800f821bc00bc1e03c01dc106e081700670609c001c10f600760e06c01ac105600160c3980198204c008c1f803007d041e8207401b4182d000d043a801a83815006504128201401e4183900190434801483c048038820c4102200420c00803f020f800781c3700170203801d8183600160433001303e01801e81074081a006a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d01068081400240601001e0107000300e1a000a0101000e00c1800080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b58b5a817240b5916b5837d82fec0d56066b02558186c27821c31026482fc2366b153505e8855023a6b1a250240454d60e9215d48c9ac10041f5a17d50360817d40f3a049d03a1450d61f5a040303a1816740e7117d58200813541f861de102fa457560f4605ff05ff8135422aa04ff02f1811fc2442044702a3814a40f56056b027d83fec0d5a1ba10256445560bfe0bff07ff872540cce05d702078187c0cfe0517032783ebc095e14950206819340b1a045f05ef816f40aca1f388e4ac2efc3129149587e487892312b10150aa0442561f5a0671021481ab40df60bfb07fd81aac0cd6056b035d8101c098e047b02a387f92302b052102a0440561f9213e48ff2c15540a8618290ac244f9617fe19a50206878941f7e057f03d38155c17ee041f03c782ebc0e5e1b6502918651236cb0bff038681a7c304a06ab0255818340dbe040103c88194409a20541025882fc40c36066b0323814440d221ca88cd2c2eb417fe1c2503d4811a40cd20bf7025b83edc264a05bd0f128193408ed132583c8813440b6e05b90212878423c4b05290a7c45896308205548d12c1a84244b0fe503ca4709617fe198507ef4609608020fad03d181e1c0f2206510268814443952069102a0811ac0ed6066b027581b1c0e0e184102a181d0c368b060302018104c0d06041c8ca2c2eb417fe04bd031e819b40d960bcb02e9818cc081604330268810bc1fd204250b7c456160dba05148cc2c6be41fba18390355812ac26721f050227816f42872059e8f82c6c140b7a068e8d82c14a4175a13d903578169c0d2e06ef032f8123c09a20623025e818f4179e066d07f4810940d960bcb02e9818cc081604330b7cc4c440df11af98bdc85de431f2071e8a7cc194432f118f9832686104382204068bbcc7ee40ca205290cbc8163409bd1979820081ab40df60bfb0355819ac0956061b02a081d0417e11fb987da869622f7318390355812ac267217d9026f815940f2204d10e5c8170c0a5d1cb98bac81e5c17de12e9034747ce631d2062302e181c8a2673040102c6814a40d5a065105fd815040cd604b1030d82fc22873052909ec460e60f0e07430294869822fb30529038f84f660c9a06ad02fd82fec1ff607ab0335815ac0976047b02a3843840ea910d9828a81b740a8517598304810440c4e06a702538188c084a05b907f48772234b30bad07ff844640f52046902b481ddc0a1e07670934812dc38d2040502de82edc3d9205c3038283edc0c4607230315814ac09a605d307f982fcc09f2062502bc4446630321a188f0cc3f6c2262063a8d0cc1a3c177e0fff093482f9a303305bd020283ffc17ce1c6902978137c0da21ec90382818240b1214e9083444ba631d207230a74c188c0b5d18e9831581cac09a60fd303a981c2c34d11d6987d9815cc09a6063303a98122c34d319c90240449a60b0a13088e34c1a143d91146982b9818cc0915106982b28170c0e46062b03958134c1fa60753038584b243392059702f78120239530bff0367810bc175e074505dc81ba4084a0fe9034c83ecc08e604d302e9817cc0de606b90960818e230530fad03d181d0c0a86058303c1857823b9307230c60812e2339306a1030a816523d93078907e485d22359305650964c16d40bca06948a64c3eb40f4607430e448150a2e9305ff025f81e8c09aa128102a9856c43062058d0355812ac34e20529020081b440ca205410ec481d040be11d89820d8186c0f56066b027d82fec0c8e10a10256472260e26041307e281a0c0806041c8b84c2f2c0cd91b09820c81e62261305ff05ff81e2431e2047f033f83f240ca21ff10355812ac080e17e10d4847fc608020feb0b68817c42fc2074103838150409d6076a8b78c131c0d8e06ab0335848c42da118f187e481e8c09aa15b103558101c098e1c810c188163435021db10d38c178c2442044702a3814a40f56056b027d83fec2763052d0256476c62fc21a508ad8c100409aa06eb05f583fac1fb605f107f8819440c52074102c6816440a8205b10235817140cd61d108898c1aac0cd6040702cd87742246305070bf0470c6080204210fe8460c61fe21011030d47f46092205408be8c19440a811bd18269818ac0e451dd18bf0815643702075888e8c1284176204f08b68c100409aa06eb024d83f6c0ab20759031485e040982046b02c8819ac0a721d1088a8c15642f0207588b28c128409011a518200813542d2206ab037582fac1fd6049b07f8817c40eb2074102c88163417d205b08b48c12ac352304010328815040e8204c102f881d640a36056b03cd44c4608e204808e88c1b1c390206648c88c1c8c1fa6072a8f08c12e40d3205f3026983eca382306ab037d865023023047b0808c19ac17f619408bf0c3eb41f7a067d020e477860d8204e48af0c104c1ffa041c88f0c134c0ea604808b70c134c0a951ae1821e81cf40cd91ce1832a853860dba0521028a4438608020fad026a81b040dca1d61822e81a740e85196183aa8155408ba06dd020e469860f4604d503bd81bec095a06ad02e48144c3743058d029644e860d4204808ed0c190c0a86071d0281446863082078d03aa45a860f461641081044a860f4604d5037181e240a5910a187d681e8c09aa052d03718144c0e860643026e858823c4305190240458860d0e04d10221448861f5a07a3037e817f40c851021826a81dec0b92052c8de0c18b4268113c1820081e840ac205408ce0c16b40e860543028981a4c082512c1838187502398306cb02e98112a3183062b0269817ca3e830bcb0240818cc0865134183968104a3a830bfd0321455061ffe0be68ca0c14a40d59114183b282f942481164183558131c0825124185d6818fc0b7e066c8c20c3eb408fa0bbd020e45e063b0204008dc0c100409561d818cc0813040a8119818310810022303076b027581c1a2d03069102a046a060bfe04be8940c2ffc1fbd1c8183d1817fc17fe1101023f819fc0efe076f021f8164c08a604128880c1e8c0bfe079303298154c0dfe04ef035f813fc0825) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x187b8326848b40b0a064d084a83fc227770fad026a81cec17760787032a815540e86045d034681b92297713ab0387462ee0956046b03b581aac0cd604eb03c3869aa2a771f4108f08636c0ba20fce8b1dc2eb43a2606150b8981d2c09a605d302d98182c0c5606cb08e8816540d4a07650c8e8128a2db70611020046b6e175a053d035e819b229b7112b02674636e0a660fb3034582eb41ffe1eed02dc819b408b2051d030e858722cb7068f0b35814da24b7068f038f814bc090a105b83148426a3f37068f0282816ba373707a302238151c0f56056b027d814ec1ff606650294812b4254204930b504426e17c21e19033281b242de205290314849aa323707a3034684fac0c5a16eb0e76812ac08d606ab033581bec0d8e1341035644fae0b5a06fb0355812ac080e1ced097545bae2b3a19410975c10041f5a06fb05fd83fec0da206ab0335815ac0d76047b02a38589429c205428b35c1b8424d11a6b836386f0a24d71dfd0332471ae2356060902d181d34099a05cd0cee8157a275705bd0895476ae335605b502af466ae3e56055e88d5c6b8417591eab83a181e1c0c8e06ab0335812ac0b3610ed08a847cae0902172b85d6810cc343a0633021e81cf42e11112b85dc8612a3c57040107d681e8c1ffe04d5032b81cfc0c920be307f38127c293a06fb02fd82fec1ff606ab03d5819ac0ad604ab035d8101c0bd60487023d8151c39da1841099181d0c0b220503034081b040ada1c4b832a81ad40a29184b83048542c09120bef08c5813dc3b1705a30271818fc33a5118b85d68168c1ffe046d026181b0c0e2e1bd103a9812043a1615ed02e8818ba3a17191103394542e0b46056305d6862cc17de157307d9811cc0ce6057302698174c1fa6063303a981acc0de60bb302458157c0b6a13a3022a81ea40cd205650db983f6417aa0bd88db9c14940e8a04c50ae9455ce175a0799023482eb40b46055f02da8418c22ba077d027e846cc1f82048103a98134c0c161141022a446ce0f2a060b026981d4c0f16048105e081cd23167060905d6814040e020fd102188135c0b2e077102da816cc176604d307e98132c0ce6070b03cc844740f2a075d033644f4e0c1205890ce94574e0e6206f08ce9c558c2f2604cb02e587d0409a60bd3035083ecc09e6042b031581dcc33da111d03cc857b41f8204d902ca81e540aca06d502ea810e40e4a06c50bce45e4e0c1205a307ff81d34099a06cd037b83fbc0a12046305f384f8c0a6e05a10c898134c2e27075302a584c4e09021d1385d88185417e9191385d683ecc0856062b0cf6844740f32066d03ae815740b2a072302b282f0a27c7057109ba8163409be05650bb184e840ea604d302598192c08ea067502e1814c22ec70bad02ca875a4082a13fc8ab1c2eb40c16048b0269818cc0ea604cb02b984e843f45186389ba814da20c719a305d647e8e223a07990f10819b227471aed02404768e179207890ae14668e0b6a1a1d024086bb40c16048b0269818cc09960573088e81e640a32066c8991c48841f5a04d50ed04648e0bfe0fff0e408154c0d8e0517039b819ac08d613c08811c1c140d0a05850d9a46f0e0e0e182889e1c43b4230217e08ae1c7ff417f207a502328630c358705ff07ff812fc176a0be68c61c18240b461803026681b340b9a066302af816d42b0605850282814dc0b5e05e507d882fd40a96074b02698174c0c1606d309ce4560e0d1e1e830801814da3d0705ff07ff81684343a1d35030581c2c091604d307e9818cc0e66078b07e582ecc0ae61ebd0e1e811440a6a04b505f28120a300706d10aa04400e0d0a1b6c8ffec3ffc337a1b9d05f344ff6223a066c8efec5bf42afa06ab037d861f4095916fd826a82f142f7a06ab0203877440d36059b03d5819ac09f60bfb09d8455f6080e1dd10bf081a6c0b3607ab033582f6c0c8e14c88c3ec1e8c1fb6170d081045ef61fb606fb0332812b4178a10208cdec16d42d7a1a808f5ec57b4090116bd83048168c1ffe074d02668173417ce0bb507dc87b240a6e19dd03058142c09a605d303c58132c0b161bdc8e1ec3f940a6a0bc102e081e64094a04f08deec1e440a22053508a083f5233bb139d03a981b4c343a04d302e981a2c089607910288814d4092a0fd48daec10040f0e06ab0255819442d01115d826582f2c09a606330305810cc09021a2507f287274086d179d85e181a8a373b06d102af44e762ca21225024045676080e05070355819ac0df606c70e4086502393b165103ca452760f460bcd07e6812b23e3b05ff05ff811fc2fc2067e8e8ec1004098217d08c8ec108c0cd9111d85dc817a408b1161d8388810d2343b0bad03a9810cc09a60633030582f2c2fdb045503ca81d9417ca066c8af6c16e4361119ed85dc81ba408b11eed82dc818640f311aed82da8689225db196107d6473b60802066102708150221db0401023081d840a811b6d8382854d226db07a30b1682f341f9a042d032b81cfc0c920be302d685f340df605fb05fd83fec3c9a06ab03d5819ac0ad605a502c281e140956065b0203817ac0ab604bb02bd81d1c08f6054702c7816f42782049f0f0684f622c5b05490be6870b2245b12f503d1470b617a2142d8934846d43f1a07050aea45f360f4604d50342879340d5a05ad07e687e3408920fe30d8683f6c0876063b035581eac0cd604ab027d8186c2782052d0358810223c9b0401037d82fec0d56066b02558186c2782150c8fc6c4ed40d5a05ad0ac684f043d91158d83d1812ac08d606ab033583f6c0f0e06c7091081cb40e5204130b86c124c0cc91b0d83d1819140a8a06648a86c10241fe207410d7a478360802180d0c20846840aaa06c10c0a46036080204d50b7a81d040a821d7502c8815440eea06d90a1a83f0a2deb193508ba46bd608420540897ac3fac0c3606ab03358131c17f606470ce081ab226eb04570bda475d61f5a04d50eb08139222eb0fad026a816b40bf607ab025d815ec0dea04f5032e813922f6b0529035684ed60df606ab025584f042929) (ReplayFast.packedGroup 5 0x1c8f0af78103430c6048d038f457be175a05a30ad781e5c080a071f029b87fdc0da21daf03be813f40ebe05cf09ba816d41772058d02ef816f40aca05e509648182c091604d3031981d4c0ae613a108d981e623b5f102f0ba7456be0c120bad02b883fe40e3e05a10368868bc1fa20431026b8165c0ee205b502d982ecc09a60fd3026581c2c35b617ec8d17c168c0ec6174f0ffb852ec0e9d102f831b87fdc0e9e0bb90368819bc3d9e046f02f08503a3d9f14cf09b685f3420c607210a164533e0b1a05bd02b78558c3591174f8d27814dc26ea064d020681c7c0b7a1ff708878133a349f104f024681c7c3236050d026f4413e3fee168e8fc7c16d43d061adb036582f2c0ba6063303a5810cc2625168f826782ee42a1e1c8f8a078646c39da04ab035581dec0df607870d0781d0a2a1f071f02de8762a221f0bb90ce94783e0f1217f68b07c16f427a51a0f83d1813540f121b568a07c10043d2e06810dfb47fde0d2219568bfbc408c3d911bf787d6860dc3aee074302a181b740e92191b03c481e8c09aa06b50294814540d7606ab03bd81bec26ad1d77820083eb40f4604d503c38111c0c8e0547035581eac0cd6056b03ad81b6c0d7604db027d8176c08f60ffb024881b040e8204c103aa81934089a068d03a481b440a521967031483f24095a0bdd02ee86e6c0a5a191702d28184c3a2d1837820086f5c0e8613d7032346f5e3aae19d689ebc19ac08f606c1032a4675e080207a3026a812440d82065507dd811ec0f56066b027d82fec36af052909abc4a1c09591d578346860440aa919578dae81d0c0a8606510200813540a8204ab023581dac0d56066b027581bac0d8e070708fd81e240b211e97820083eb40ca205410255816ac317606ab03d581e1c277605bb086c4745e0c0a067903bc4645e088a047902fc4785e08020fad05ff813540dae076d0276811fc244205a903c38111c0c8e0547036881aac0f56066b02b5812ac0d7604bb023d83fec3282068d0cb3815040dca0521032a4659e0802068103608471a2ccf040107d681e8c1ffe049902be8749c0bda06fd036b813b40c2e122105f081e1c0c8e1eab0355819ac0a0a04ab038d8166c3a3a06590310813440e311d278c9381d24338d1927820082ffc1ffe065702fb810fc1fce05a905f0852743c5606fb0355812ac2df607510b404671e3d8e128088e3c14540ca91ec7820083eb41ffe158703b4813a40b0206ed0273816a417c20659024d81a6c0b36045b035581eac0cd604eb035d8131c09760bfb0323819ec210e054308708712a2b0f0549035483ffc30061c8705f082f9a250f051302964721e2df6187b098385502210f07a30346816b4378206ac8983c51ec323605370ca08103409be060902d181d34099a06cd092d87e6c0c6205c307d88188c0aea0ff50b708192a23f70fad0da281e8a2df7040107d681bec0bf60bfb07fd81aac0f56066b02b581aec080e04bb023d8151c0e860543097681a3421c21ce08a3dc646c20b5))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16669920c3ffc0dce3c4190c08e102588305ff03278a10470832041029b4a1060bfe21810327481062db605ff07ff8b60408ca055305eb81afc0a2e19230f644b6060a9a0fff05f381524080a0bd10f074860617fe0fff02b883fe4650206a91540c12a4082d32818b6d818240b120bff07ef815341fde0749037b8115c1ffe0be70d61817fc66022b0182a9812fa6603117f05df8b8040a7e05ff148086bfc097d2901838f856740bfe1841025f4b8060a7e07a302ff812fc0e3e0fb90d7f81a3432fe0407030381b44177a06ab03d581bec0f0e0587029481344095a102103718144c088606428d7fc3ee4227e079f0f0b873b40956076b0355813ac0f0e07070910865fe3082113e88bfc17fc0b42127f07dc812fa24ff04f70d4082fbc0b46056302d181d8c0c1204890f5f83f740a7e0bbf0a0f47afe0c1205a303a6813340d9a05cd028481c240cc6048d0a6d817643f1e055f0b1d854ea227f0bad07ff82fbc273e07a902348109c092e076702d48723c08ee040508ef81034091a1e5e88efc457c35be165f07eb46b7e3fee06d102c681adc0aee077705dc816d40bca05bd02b281a6428d2069488afc597c3cbf137507eb4597e0b4206d102bb816d40b7a059902b9818cc0bca048b03ca44e7e0c120fff0d0f818041fc2068902e382f1c08ce056702d48723c0b4e151f02028747c091a111e8e8fc4dd41f8d151f820681014223f1ff7039382ee42c1d1a1f82df83ffc17ce141f82d485b6c0a92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfad05f683fb4748132a187f785b6c1ffe3f21094082f9c177e1a811520898840e3d3f2185ff83ffc08ca1c811da08131c0d8e06ab03358126c08d605071f1081d5c1fee3d41020b4f8860bfe2b009710c17fc0a3e2c409310c2fbc0c120489037b818240b122641024c813dc0e1a054d03048168c099a05cd022b818fc0b7e165b03688157c0b6a274112a0876ac79820fe503818150c0f0e06ab0255843b40f221da3029a8730423553cc18b95876ac1fca063503c58112c09a605d3030581b2c2356139c93a0c3f746a813b4182ff82ffc0dfe055303bf4f50621da1f1d08a84d50627861da292a0c59440ea604330269818cc0c160bcb0e354d9060dee26419e2081a3a74833c4102a74a9060e2a) (ReplayFast.packedGroup 2 0x4a042a821a8107dc82ed40a7e0bff07ff8e98455020fff02d482f9a74c332a1094089a84434225a102a983ffc60c23fa117d08179a60c30fff17d08139a7f43324117d0c10045b422ba103208d90257430fef131084dd40c9a2ea096d0c14dc4302068e92d0c10040f0204411e208149a434305ff03078b8825d4306771e208123a4d43))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b45 : f 45 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 91, 121, 141, 143, 155, 159, 193, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 91 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h65, h77, h87, h91, h121, h141, h143, h155, h159, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : assign p 45 = true := by
    rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L0Data.block (assign p) result b1 b2 b32 b38 b43 b45 b60 b70 b71 b77 b79 b96 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4180819000c87fa07ff41ffb03fe07f486ff40fd037d20be9c07d03bd20bfd01fe0cf4807a61dfc06e906fe817f02ba780ba073a433fa09fc01fd0f7ec1df809d206fd0d7e057ee02fc00e90fb483da01da436d305b40e7e833f409f811fbe00fc1f7d0eb4835a03df40efb0dbe05be80df40ad03afa0d7dc0af832fa097d00b400be879a61e7c0e7d033e869f039a7829f009f438fa0c7c047d0334c10f800fa1fbd0d3407dee0a6807bd013486ef02ef4077b0ede06de816f438d0337bf063404de806f43d7810d20ebd81af06af4157a02bc1cbd0034e0cbc04bd0fd4822f002f43e7b079e039e86cf41678067bc3a780f520d3d029e0c9e86ea6093c013d01d4878f038f7031e0d1e828f40478387a0c3d876a036a4087a083c003df0fee07ee866a40fb837ba0bdd826a00f7403521ddc1ea9c1d500d520ddd02ee05548677609dc01dd015487b703b7781b706b7415ba02dc1ca90e6ec195009520cdd026e046ee00dc08a9005487ca07d741ebb0d9403ae82ca406503a53f86d702d7406ba1d5c0d5d02aec32b81a52095d029400ae864a70f2e04948397402500cba1a5d878a0297404ba1c5c0c5de045c085d002e87e703e740f3b03140dce82e7407383b3b868a036741452059c199d04cec033804521c2906140f4ef83a7010a4105200281fc9034ec3538153a029d0de40e4e82f27064e024e8227401383e3a0f1d81c706c74163a031c1d1de0d1c051d0c8e8247004743c3b070e030e80f243438143b808707074183a1dc80dc902e4c0838339209c9040e000efc3fd83d920fed03f60df682fb603ec1ded06f683b201b243593817b067b413da01ec1eed0776c15900dda02c90d760576f01760e64873b4199019da04ed823b003b409921f6c0f6dc0ed836da0b6d01b60eb6823260d6c00c90fa483d201d27c0ad83692196d04b600b682d2603481e6d0ea4839b019b706a40d368152414d804da1c6d831b011b410da006c1fade19480fad04a48052079241c9303d60324869243758149382eb00eb43b5a0dac05ad0124c335838920c49022404d6ff0424002487e241f10035a078986e207ab41d5a06ac1aad05c4e0aac02ad0e56832b012b4071304560ec4836240b10015bc3e581e5a198904c400c487a26072c0e89034486a202a2701440d96872241658065a1d2d8322012241a5a052c192df04440044824b402583e121e2d83c201c2436120b0803090716e062c1d090d16828b008b4385b06840284864241210185bc0210085a082d00160f04838261fcc0fcd03e686f3018270d04050482f34041038120c09810202024001203cc1dcdf837301734339a09cc01cd0f66c1d980d9a1acd0ff807f881fc705660df882fc40598399a0ccd813302334019a1f4c0f4de074c03f10da6877c037c40be305a601a6875341a980a9b865302534029a19f009f10f26c1c9803e2064d0d260526f809307134189a044c084d0026c3de01de21f8d07c60378e1af0078d0dc682e302bc405e301c60e78833c43b181b1bc0b18331a098d00c60f4683a3604f008f1034686a3003c705460146872341918091a088d802307c341e1a1f70070dfc1ee00ee21b0d0db8058682dc60370030d0eb8835c074341a1b814306434121a010c1e0d0706c0c18341a0a0d01060e06f060602068203400180ae21ff583fd065c40fea09700171c3ce037ea0e7105fa01fa877d60df405f50cfa819c069c7c14e013ea027100fa0e38831c604700871003887bd07ec707d803d886ec41de80dea1af582bd02ec405ea1cf40cf5e04f408f5007a87dd03dd407630ed806d881dd40b6036eb82dd00dd43aea0d7405750cbac336012ea01750f3a073afc136003621eb1033a0758869d60a7402750e3a831d011d410eb801d07ed41f6a07b40cb10258c3768176a03b50eda0458f00580f98836d40b68336a0f31826d006d43d6a0eb406b5c3568156a02b50e5a065a81cc604b41b31045a802d07cd7c1e680e6a1b350598059a80cd61d340d35029a864d024d70198009a874c43c681c6a0635868d028d4046a1c340c35e04340835001a834c014c43fab0c980498804c41fa80fab86f502f5407aa1dd41e3106eac0ba81c6219d503180d18ff8275007543daa0ed402310e18c186008620831036a0d6a82b57016a001887f441fa039aa07d186f40335409aa08d400d5e0bd01f5507aa80f4077440eab0daa06e88174416a806ab86740274403a21ed00ed10368c35a015a202d10eaa0e68f8355033440aaa1954095500aac09a03caa08d10068072a819570d2a052a8095438a818aa0455821507d4400aa0f500751e1b500b5101a8875407e541f2b02a803ca86e541728072b87650365432a20594095100a8c3ca0332a0995072800cafc0ca03d2a0e950d2805288094606941c510d4a82a500a54392b832501254112a00941f15078ac0e28362a0c5102280428f00280fc882c5406283a2a0f91834501454322a09140115c3c281c2a061503c80d0a8285602141c150dc8830501057c1028002a1fe505c801c8876460fe407e50df282f900f970f48074881a443bc835220de582a40179433ca09e401e5e02901c910648812407b94112307720372802443e2035cb82b900b9439ca0ce404e50788c0e2036220b1104720072fe1f640f6503b286d902d9406230e88068880d943ac81aca0565c32c812ca051100b20f32864460e6406650d328299009978719031941222046408650088c00c83f4a1e1107080308e0fa407a50dd282e900e943b4b06d205088169433480423e09a41c1100d28304010443d4b0408075281a94354800221fe1c1fc0154a02a503f00df082f861ca403e106528129022978029037840bc21f240f250392c3648164a03250e920692e19e009e100f087b803b840a4b03700d70864941248024bf05700170878941c480c4a1a25828900894384a0c241ce10212e08240025067087f1013841f8b047003e286f141788078bc01c03b8a1f6106e202e2867160f60076104e2807107b170762036286b1436c0158a02c5873103314098a08c400c5f0fa207a281d14368816c20b4580d800d143ac21d440d61c0ac032c20d4502a204b0865160944014500b0879807917839101914348a0a440e610330c048834c21c4505300130e1c600c61023083110218400c302220422801143f081f0bfc0f08370a1fa107d005c280e161d840d8502c2866102614030b81e807a141d0a1ba006850d42c1508050a1c8505d00642f02420442802143e081e0a070586c102c14060a03a01d05c1a080a0a190504820ed08368601041e0502d0838101817c3408140a02050e020cd0826860c0404050402800107fe4034383fe01fe43d420ea01bf905fcc07f00d421df90d5006fcf055002fc80a84394033f209f9807e07be4194204a008a1c1df001421f210790037c86be60af807210d9082c800be7e03201cf9067c813e023e401f30fbc0e90834841ef00ef21b79c16f006f21d7906bc02bc865e6097801790f3c839e019e7869e0148414f2027819210490c024038f20c79023c043ce00781fb907dc81ee07884377305dc01dc876e41b701c43e062005b90cdc86880288404430e1006108108413701043806e07ae400421fc00eb9035cc35701f8207c10de005e0f055c01e080ae43970197204b9822e002e43b821f380dc1c0b801e7219c1039c0d9c82ce603381d39069c814e02707f00e00f6083b040d8032720ac1824e004e43c720e3806390260e08c000c10d1c87d003d041473011c0e1c81d0436801683c187008720839001c0fec83f6607d81bd905ec80f600d070eec06ec875040bb01a8219d981500650413b201d81ed9f076c036c8250435b002821e4182b600b6439b20e400cd9c0c8009b21a41046c006c87d660f5807590dac82d600d678290009043ab20d5805590e20c32b012b201590f2c0620e04400841002087e003e041cb3032c0d2c8296404b03703f05c00e2c8316408b010b2005980e0076041b021f9805810cc0e0f98098103cc86e600604173301cc0ecc836643d001d03c0d000b32199904cc0d4082a06028001990f4c83a6072070640024081a64110001021f0186a603c04153207001b01f0580014c872640600193204998226074041a0200981f19c1e300e321b19058c018c874660500090100808346014678646078041c02091806010d00c023014021e19070c030ce02001c01060081000686414330400010c8706418300003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff160482a243be230690be885cc4183e386986028248c685130699c54858f42caa0a4b0b258e3243da615d30ed283294176609ab0b7585fac55420c6d04b182ffc10221f110b88826fc175e16b505fe85ff413da09e304168590c645138a9840087b544a52161b04cd87e6c18b614db0bb8855c42e320a410ff0855342a520bd09294c286c725308010a8885e04148216410ab885c643cb6171b0b6d4a8a62a6217009914c7df43e252229841085e0278531f471c808539268531e8d1214c31b43a563ac90ae9874f43c7a15ab04f64df2617fe33c9041c828e4159d33c985ff87ffc2a2e0c390e734d72618da096304e9820cc2ba60c330e9585eac111a0b8304f64eb262a561d2b0f698574c11d61eeb11848754c3f4538c986368258c1496094b0f6987f4c135616eb0e7588c2416c63c8891a4c5f3413c53d4986368258c731216550ac18760c129621498bd187f4c39d52e498ff98d9262ba614ea9324c750c13d93a4985ac87fa418161ed30e794f1263c6a165504658574c2c9538498edd8a1262c3630498efd8830240931f4d0baa8be262cf637898e8d85fec41813b898bfd8f0243ee13389853685af43b7a0b1c96c4c79042c29358985368cfc42ac53989863687cf42a0a165505258252c3da61fd304d585bac39d6228991848f2263aa61fa304318588c7113164304f64a2263c263089857e82c7241131e130f29853925e130bd30b054dc262f46270984758ec263da62b098b6985c02661336f1053648c2618da096314848278c2b061d830bd14a4262aa60c230fd1484263da6152a9f04c31b42dca15150407854fc2e7e27309904c246c2d0e15029e04c746c2cb52c09863685b2c3d961ed30ae98292c2b56165517f8c78f43a7a09ec93f8c224c10ba09fc95f8c2d042e0133f19cf882c7417ba080305318224c3c2539f185368558c10ba0afd05318294c3c2536f184de832f416393af18faa8abc62fba0c2105ca48bc610020a6d0b4187d542fba0c210bc082e5451621e1a9fb8cc1c42a552f71846c8ddc6784217f293b8c26ec56e13b7186108235256e30801053687b543c821e151ab8c31742f3a1e829cb8c535411aa0c5d0bee82c727ce31f4d0baa87eb42cf61d1b0bfd4a9c63a36167a9938c574c3fa61d2b0615855d4191924718b498224c7162150c9838c7b4c2fe520718ab187b543df61dfb0bd687eb41112169311d8c55343a593db18636829b42ffe3781058e824fc3aba16bd05da87f9413da1f4f04d585eac3da60c330525820cc696315551258c54842e0138b1848d823ea5163091b05dd4c2c6150616830ece827f25e63378105a6853524e630c6d054a83254666317011198c27b47a630833061985eaa6a63156314a08e582726330a1050d8786c2a36161b048d8746c11761efb0b4387d1c57a122319c208d104638239c11c108d08455420a391af08df847a4223e1182082ed479a12bd185368558c2f5a1fad0aa6825c475a21e130b498264c3d060a830a7287b74124a15029d68c558c3daa15e30ef8874b279a308f104b18ef84165a15f10bd687eb4170a17850fc2821142b3e1f6304c685534193e15151d88899426aa30a6d0ab187b543a5a15e30b4987a0c15061edd1b88499462ac608110a708d38414da0bff0f4182a0c2c7a1edd0afe859541496164b0f698574c181608cb0eb5885046d2239610b0d8301c6e220b1d0f0185c742e5e1cfd1748c7b643eb136918ab18578c132637110b0d822ec59213c918bd485c0259230c490b88853942e5e1f050b428536415de1ea905274dc46150e17110a814ec462ac61ed50ac382e1c1236171b04fd85aec11121d2d04c9831242e2214e50b9782fe43e0a0c850b4282bbc10de0a4f049182d0c3e7a1ea90bd1875e47fc308eb17f0c7b4c2d1537e184788767c2be13be18a8a8e78257c30a6d1ef08558a47c31f4d10604f7863afa0b7d05414d78611e20b270af84e78611e209630ab1829242f5a1fad04c6855346cc215f105c282114164e21611a70c5df42d2639610b0d8286c100214e110a082b2c2a221711061985e042e5e080b0f7082f3c3db21f989cb0c7b543df608890e96485863d062e210b1e880826cc3080104788258c2ac61ed504c38561c170e161b048d85c6c143609fb0b5d82384102208890e96831242a22171104c985e0429ca1ee10f8285a142be2178504228293c2e5e0bcf057787cf459412aa1847882ffc3f3e15f09e50c28b47b812ca18aec859543d520b591e108292a614308010b9087a842f012f21843687a0c2d063b218b498594c3c2533218afe8b70246431ed30fa54f48611e220c10aa687d34608217e5064f857c2424315ab1f10c574c3d952e218541857f4102216b49d10c20a417312a218b8c8c8863a360ada9110c23ac78431ed306054b0863da616ca9a10c23c43bee15f09c10c23c4123e15f09810c2d0c10dd20218b2a8ff062d961ed305254df062d261e1293e0c5eac2e020c3304194cf062ac60b471ee0c26b43c252dc18bbe82a0a6b8337411bc08bb02738308f104ab857c2638308f10fff8579c2be12ec1840087ffc130e1d870b0d8746c1436167b0a6a8218415420ba10bb385b1c2f0120c1852487eb27e831fe50e8a8a9026e8315630fa68de0429aa1fad043687a0c2d060c7b0b2985a4c5283161b05a38784a428317ad0fd682f343e9a1e3505da8c102548308f10af88890618da159f062f827b2688308f10b4f857c2708308f1052f857c2608308f1058f857c27f0308f10f0f857c26f030a6d0ade82af416392b819f40820026703080105368756c130e1e830b208297412b20ca898c0c200414363e819b40859042f0136818410820024d030801053685da43ed21781058e8b2063e36089b048349206100208bb0b0d8286c3a223f018f7085e025e0308f105ff87e7c3bbe2b018b80857c43ba63d0185e987eca5a0308f10bff87a7c2be139018ab182ffc2ffe22010fbf823fc39fe099f0b3f82d4c3ea61e129100c558c17fe1753046982b4c3bfe085f0abf85bfc3c25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x247491bac2ecc18e61ed30619823ac3bd62975983a88c2262eb2c750400485d62da62e150f698754c3c863a7584758218a54eb08bb0f7d877ec78eb27650a724b1d614360a910bc0491d679aa1701170a8c1d63aa61e4304314fed610021563105a87614188a0a450e938795c2a3e0b9f054f8e32451ca2115044f82c44696a0c6f06428539411760abb0b0d8746c1436165b17344d2d616863cd504318754c616b2e150b80482d6486a33551a7287c14466a2d350baf8bf5414dd23358f138bf54134d2d359f1a8bf54193e1fbf1c648a3943e2208be9f1ac7e5c10de176f0fd78e324124621151e6a85c043f461d53170a490d614be1fdf0f7f8e324406b28e50f88876fa5fab1f111a7287c147baa17270f778248c62a93dd584788a75413e216a70bd388d5253ab3155049182bbc103e23550ef74db5679aa17a3049182bbc5c2a38c91daa4f35611d61ceb0f6987f4c2da6094b1daa4c35639e609f30f69830cc2da6154b1daac84542e012b558b428bbe266ab0c851a7248d56719228e49eaac7b4c13552d558f6982eca6aab09f306198552a72ab38c91c724a5565c2a24b098aac5f94168617a30475873ac3da61fd30b698252c51ca21150e6b8757c2e0124558bff87ffc16ce08e70af382f9c2c2e1e1705638279c3dce1ce70aa687d34182e1fe70bf282d0c3e7a09231c6485e8c422a27089b4ac5ffc2c5e09af0ff7855142bb21fc90ae287aa43fd21cf3057987b4c2ba60c0b0ff98236466420c589d8ac29b42ac61e830b418300c2c0628889a8acc4543b3125158bd18888416b1291592f282bca622b377105ac484562a421f1504aa4b8562da61dd30f6982f4c11d609eb1184488562e2a16230b6e85e8c482b0c6b1c0ac7b4c11d528158eae82c72602b0a6d0ab18ce243d061683060182c7415fa0a5d0f0985c64168e161b0a6d497962ba61ff29cf2cd924111529e58fff8239c2bce0be70ff38785c3a2e0c17040b8c19439cd22e5998487a0c6b1216829a72c77c42f123d649c72c5f9451cb0bb50a8a8595241cb0a6d0ab187a0c7c8a168293b2c558c3daa1fad10bc85eb246cb09930e964f59617fe17ff17d2857fc2d1e1f9f0eef82bfc11fe0acf0f88826fc4272161b05a38e40453b2098d0aa687d3410fe0b3f1832c54542fca0bb51cc44be962ac61ed51a5282b4c427229d90aa68586c143628790524820043e2215110bc08da94148215709b52c296c2cb6091b0e8d827ec2ff61d871652cd5442f5934a584008558c2ffe1ed50bbf87dfc29fe1da70eeb82c3c3d3e1cdf0fa78f5142c36099b0fcd8316c11760c7b04c3855c42ee208110f888544418921711052082634157e09af0bc087f8413b21e1b0a8d82c6c3e36091b0e8d85c6c1136093b0fa3830ec120e39010a72823142d8a1559049c82f4416de1e130f4182a0c3fea2f3105028294c2c7a15fd049f87be4176a38c90a8a87fbc2aaa15c50f5485484768b08d90b808282c2ba609d29ea2c286c2eb61fdb0f1d82dec180e0b471c808d1127c8b1e930f0987b14100616fd058e4a9162ac616490b29853943d261e129a22c20042ffe1f110a88831242e220abf0bc0826bc14821e410b2087b8413b21571052d8596c2ab6091b0e8d8326c2c761f3b047d827ec110e0abb0ec385bec29ca31f91e82858f46f02093f0a8282ed4600a23050eba854542f1a160d0b2a85f942f7d230584c6888127a0b0a6d0ab187b543d0616830f498784c13fa1ec504018294c10ba08790e74857e42a7122058bff858f466123781049f82ed447f128058bd5827b2600b0a4b0aa587b4c186616d304f985c042a4233f984d48286247f30a6d0566875d42a2a39890a8682e747b6131f98ab187b541326152c977cc2ffc2ffe16e90544877c462f21f7f047f85e242a223f790b0d8286c180e33891c944fde610020c5b120c855c467120a41048385e0411361f1a96bcc2d1c3e8e161b0e8d8cf64483131798bc48f9e242f3099311d84f9e62ac61ed5109c8586c180e0b471c808a764131a154d0fa68f6e44772287985f18af842b0e0b8705248246c2e3609fb0ffd8cee63a5a17ac91dccce2471513db984b182ffc2bfe0a67051b85a3c3f3e1ddf057f821fc167e1f111c5485f94137e163d0a8a82ed459b216550b968292c2c96094b1c6487b4c2ba61fd30ed282ecc2dd61e2b0e758aa8413c61fcd0f2185bd43a1a1da2909cc20043daa099b0fcd8316c117615710bb88544418920a410aa687f842f020bd10a8d823143a363c2897ecc553417a137d98b0d8746c180e0adb196c4cf662c0e338891ecc264c2f593dd9840087f0443b135d99c64859524bb30ba31cecc754c13c529d98bb88de242cb521d98b7085e027db315110bc04bb662a6238689b6cc7cc42ed209f89d6cc7b4c11d617a2996ccce24163231810b8c4b36617fe17ff0aff8299c2cce0a370b1b87a3c3f3e0bdf047f82b3c4e321fe50bf2821fc7b32170105a08a1643cee16850aa68b9627cb309d10fb84b966100224590b0d8286c168e17811c8082904771220c09a2ccf0242ff52459862d8e1662f121770942cc31b43a0a16311a148588c13da15ab193882eaa57331d05049088e66719215549eccc31b413a617d304198574c3fa60c330e95830ac2f56157504f68588c11192a998b0d8746c14360c07056d8d26610020a6d058c85c643ed21769058e822a42f0137198f188e1a24e330c6d05ff8a3a43cee1d0510f4874f43c7a09ed04d5876ac2f561ed305e9830cc2d661fb30419897a4554222198aa48f0662e022c1984908d0662c620c70920cc20043daa099b0a6d822ec1632171906248ae042c82151b0ff08746c2cb23c2896f4c2c645702171892f4c30c412920c7118f4c24842e0121e986368e32412aa09210b8085b4c3ba608330f6982f4c186608eb04f585eac451128e985ff85a1474d20bb517b4c7c44137d376986118588c76d309e304f6827ac17a61daa9eb4c31b42dd609eb0f6982f4c3f561dab04f6823f42b392e698ab8829042f0126698b0d8316a74d3) (ReplayFast.packedGroup 6 0x1ed305e98288c11d609eb183a8278a5027092b061982a2a4027089504f64ff8e18da1da905d48ccc24fc71ed30b694ef8e2ffe256304c68fe8c2efe14ff0ed38775c161e1cdf0fa787fbc16de26e304d18b30a4dc717ff0bc6824fc4a46161b050d8763441c617be9271c29b42d061e8305018c22241c708010408854442e22178104e8875c42cb61d1b0ec3853843dc2369492b1c31b42ffe24a3056485b243d920b0f0ebb85bdc68c61f3d1fd187d34101d3c6385a185f9466393463840885c4411ee09d90ae28e92240c7161b18ee4fe8e14922a0297d1c278c29fa0c5893d1cde0411a93ba38b698d3d45b4533a39b518fa8c2e022da384b185b4c3ba61ed305e9823ac13d62ca29f51c54845d470b150aaa4da8e12c60a4b04a587b4c3fa616eb0e758b28e13c634a38aa987e8a494717ff16a185dfc29fe1da70eeb87a7c39be1f4f0ff78248c464533238f8882afa46472cc31d648f3d44f8535238e8d8581a4a47080105368558c130e08110a8885c4429c236950f7085e042a361f1b0e8d8226c3e8e09071bc085a0c3d0620238f7e85bf45f871e131be1c200c163927c38bff87c442e220abf04d787aa42b8a17010a9882a543ef2168d0b4587a2c3da615d3047587f2c3dd617a30aba8790c46112cc3863685ffc167a093d04f6856ac2f5615d3061987a2c1066171104d787aa42b8a2f029ea1c5f7417292d439b81858f463ba161b050d8bf7415123a43046787cf473ba153e9d21c23c418da35830f9e874f43c7a084f0b678209c3d2e0a4f0f2782d3c13da17e504d5876ac3da60bd30b1587ecc643a15f09ac1c292418da28dd0af782a9c11ae095f0b9f8553c2e220923059e824f4155e09ed0f54857142b5617ab0ae9830cc3d1608331781ca8a43ef137039f5e8b3f455fa15ef0f3782a9c11ae095f058f85cfc2a7e154f04918f3d43e220a3f05248c80c2a9a2a038a888f9f26407163f05a188dd4443a17a3047587b4c2dd6081b1efe8586c3b760a890a8885c44663a0be5040a89e727bfb09630efd8261c40e217ad05418e5842bfa091304f18554c2e5a0bc506294abf63e9a378114248301a79fb161b0efd4b3f6437a347d11be493f62ba61e8a9c7ec31b415ca16e50eaf82ed478912f7d84788eb2479ea17010fc8831441519237d8a88829247cfa154d05a78269c2dae0c9f0baf8e0f27cfb08010fd6877ec2ff6161b0e8d8286c2cb617810520875c268fb0c6d04b1879f412fa08cf040f87c442d7e0bb50a8a8aef2777b0a2d19e04aef610221711065a856bc2b9615c50f548276418661e0b046c486f616ea281c9f5ec258c63ba161b050d82a245fba3fdd191e85f94102217110f888f4f4567a15270b2b8787c3ec60a4f043782d0c6da92b3d919e82d0c7479233d948e8d8f27a7b0c6d0e7685e9c2fae08cf040f85dbc427b3cd5049182d0c2f45363d9d1e82d0c66393a3d853788d5412dd323d85a78269c2dae0c9f0baf87efc707b0bef1c648fbd2607b0bb50a8a8d2c27fbb29dd12ee4bf761002154d052487eb42a2217fb0bc08746c13a2165b0eb8497762c7e39dd85248a37253bb0b75176e4c776130e1e830524881c25dbb1dbb0544854442e220a490f888a3743cde0aa7058f854fc16862d5c946ec7d343f5a0bfb0bfd87fec12361d1b0b8d856ec2cf60b8715b8853525abb0c6d0536885d446ea221d198e82b9417ca08151a2e89e742a9e1f4d10248bb0478bb0b950bee85a0a68bb08f10fc88314418ae08d7049188124759209150b4649e7611e20c6d04b1857c42e021fcd0ba88751413ea0b83164e87b4c3e1608eb055c8c1d42f4623090491827ac3c720bd30e854b27618da09ab0635827b43aba16230bd485a54172a16dd1f3882abc17fa0a3e998ec23c446ea221d190e857c42f220c510afa4a47611e2176104138249c2c4e09230ae2827643d522514990ec7f347a59221d8b15878ac3da615d30b75853ac52e9281d863687ffc49da0ac90b64827242bee1e0f0ac78239c56aa1d7719aa854143e7a1cf71a7282d0c3e0a16f7049185e8c11d614eb0f698574c2d16088b0ebc87494197124ed86368258c501a352d1316858f43a7a1e3d1a3682fe43e0a0c850b428313c109e16cf05278793c119e0b4f049182d0c13da09ab0ed58e9b63da60bd30475827ac17462c6d8aa98e76268db1fff18368739c3d9e34e49836c7ffc775a0b171c94890644f5b161b050d4eeb618da1fff177c82d9c2bce0be70f0b8745c158e0c1704f685f9413561dab0bd587b4c17a60c330b1587ecc10660801047887ffc15120a490624857c43f9a2a750b0d8286c7a5a1ee7130688cb657e217809e96c2d0c2ea21df49a96c558c188a0a450f2f8593c2d0a3e2d8a728b8b6117637d9055d498b63ffe3acd041387a5c149e1e4f04678739c3d9e0b4f0bf28cd5469ca084f05fc87c14168621751c648313c51ca09230ea785e8c112208eb0fc787b4c2b8a168b0b80854c44d9b1fa90fbc4eb3614da15630fff85a144a9a084306218297c3fbe1eff058b829fc2fca1f110edf8a39471920c050b0f8f2341892161b0f1d87be24a9b1fff15aa82d9c2bce0be70f0b82b1c182e17e510c68e32451ca344d040b4f1363b0e3221058c4d1366f1a161b045d87bec3bf63f8c9026cce2476293f8d862487ab478e9378d860382d1c67122b8d862487ab4762a158705c38246c2e3609fb0b5d87fec78e9218d8fff830143c0a09e70f7389834611a31750b0d8f23611761efb0efd8e232491b33891a4c4e2362c4a0a491e3a4c2363ffe081714728292c3da616d315f88ac3610021781050d8786c3e36161b048d8226c29b6179b048387a4467121569058c498363da217290ab88316c3cb6161b0b8d8301c2db633890b8c4a0362dd21f3d0a82831b43ffe28f5057285f9414fe0c1704d385b5c193e1fbf054f8e32469ca1f0505f78fbd612461f11045f82ed42a2a15550a9085c0479eb16d3170a8d3d63da61d53047587e8a51eb1fff1fda82d9c2bce0be70f0b82b1c182e2b759c648cdd6422a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc070acd85f6c2b7608fb0fc3859ec170e174f0f9e8c2843c7e2ebb146e4fc1e3fe22f079b7d8901a6e0f23db0ab149c1e57f61ff119834ac1e13261e129983c20042ac636fb1c038901c188a0a450b7787c1429ca08bb055d8586c3a360a1b0b2d8c2843ee21771052087cc42f01240784c88bfea700f156304e685fbc10da1f0516bd4bfee56aa22eb173d87c1469152bfb8b3c8e7ec2eae151f046f87b7c6df63d3a9cfdc9eec3fe236fb0eb787dbc18de3d3a9b7dc558c3daa0c8516bd87eb410da15cd173d82fc43fc63bbb045d832ec1576161b048d8746c143609fb0b2d8c2843a5a15d10fb84b5ee10021dfb0bfd8586c3a360a1b0b2d8c2844b752e7b90cd87eb410da327b18508c6ea64f71563050d8546c2c361d1b045d8261c3e8e2be104d6859243c2637bb84c9853924f771d3910dd4eeee2ac60c450522853924777161b0e8d8286c2cb625bb8fb885dc41482273a98ddcad5469c921bb85518302476752ebb840088aec6f022f31046a8caee3c8220b2915dc20043daa373b052085e0458b61fe10e88828341932204b0ee14dcee7896305a939dc7f042f013b3b949d82a5c2bee088f1e9dc88ec56aa22eb10cd89a6c3f59293b921d87fc44c76179f0b278d8ee3f42352c931dc8bac43361fad161d888ee3f4208611d4d4b0ee56aa0ccf134d490ee1002156310ed8a66c14a2165105048535c186e0861157e875c447b70c5b0b2d8586c3a360b470bfd8761c5e421fac90edc5e5410123d9b14cd8200414da156305c8829443ca21ec7061b854dc1102305b05168d96c2c360b470f098a56c3f5a0bfb0ffd8246c2e3615bb047d87e1c170e225a94adc2cb470b615210bc68248c5ef9365b8536826ec3ef609870bc38896e58b62a9b04864b16e14da1ed51ab88585270b716ad139582b5a60b70a6d0f6a821b417f6091b0add823ec3c1a160d0b2e858527b37299b05c887b1c7f561ed69ccdcca6c12c5299b852487eb443371dfb0b0d8286c61422ef2934dc212477c53a9b8b908dcaa5537284b0ee14ca6e39e61ef30f6987f4c2dd61ceb1c4dc278c5137155304314c26e3ffe17090f16858b4182e0b4304918763442ea23751d648a86c47d631c10bfd8586c12621d1b060387a342cf63781048a82352543715630fff8984c47d6161b060382d1c6b821e1305f285ab4663a081704918eb2412621e8d19f5c2a542e0123eb862d875c42fa2092311ba85e8c638208eb0ee287b4c2d161f791375c76a42e013aeb840082a84174217809175c99ac66d53ceb8ae987baa59d70bff0fff8299c146e168f0eef8545c183e296b059f821843e9a236b19b5c222410d9236b8efd85fec2c361d1b050d8596c68d5296b85ff8d9ac131a154d1ff9821fa6cd7386b1335c77ec2ff6161b0e8d8286c2cb630a11a35cf76416121d709c35c2ffc10da162d043f8feae189a3ff297d5c2ffc2ffe1fff19258588412e220ab0aff8299c146e168f0fcf8777c15fe08ff0a8b82b3c183e08ef04308c284167e0a1b0f9e8586c3bf61fad0f5689cac137d30ab85da88caa415738cb040085f046e5709911fe549cae176a178d11954acae2ba617b29995c54544731232b9b158754c128608630475873ac3da61fd30b698252c5c573ea30b804d8ae18da096319d18288c3c4609e30b75827ac3da60bd30525876ac3aaa202b8ff2827b27f9708010bff87ffc16ce08e70af382f9c2c2e1e170e8b82b1c39ce09e70f7387f9c3e7a3acb0b0d8286c3f0217809d65c77ec3f5a0b2d049185e344852228b0f8a8bdf2719708010ab185ffc3ffe0861055082e843bce1617048b82c5c2f020a1b0a8d87c6c2c361d1b044d877ec130e1f47048387eb410da378104d68fd4a649708091a454892e2d161f789e25c200414da278b0f20824345097085d05ce87a0a40970a6d0b7e87a0c3f3a1d5893c5c20043daa1dc316c48243247170bc11b09873ca5b170bff0a908286439e61ed305198302c2d160b6b05e0823643ef20895051187ff245171e8d1379824c478c5348b8ab182ffc2ffe1ed51c8585bfc17c61f7f15f08561c170e0a49048d85c6c13f61ffb0fd688ec42f59390b85ff85ffc3ffe2ff30533828dc2d1e1ddf047f8545c159e0c1f04778bbcc131a1f4d0aa682cfc10fe1f3d1ff9c5f9442792ff38bff87ffc66e6098304b3824dc2b1e0a5f0fef87bfc39fe0b170f678587c61e61f4d1779c5e247f4536f39e80876aa4de73ac90446855d42f96082b0f6982f4c11d609eb0bd18250c461130f38f9f87cf43e221dbf049185e3477462b739c648c0f266e717ff0fff8894c16ce08e70af382f9c2c2e1e170e8b82b1c39ce09e70f73889cc3fce1f3d17a9489ce3e9a31b310398de04180e38738b0d877ec60e708490fd6481ce14da0b31042487eb43bf617fb0ffd8586c3a36171b0edd8301c168e167b05c38f14a6367080118198586c14360c0705438de047e661fad0bfd8746c2cb6167b0eb88235429aa15411059c30842f013f3384008cf043d5a09ad13198561c3b0e0b8717608246c3a36171b042d8596c3ff61d71043685504145a0bd09319c29b42ac616830f418938c2d261503043685f742ff62a71046a4c0ce100215630fcd8316c18f61efb0efd8261c3ae21fad043687ab4135a34d31bc082af4140e1607048d8746c17761f470f09828b417a21f010aa082e542ea934d38ab187b543d0614d50b49820343a593f539be087a0a5ea717890fff8248c2f1a38c91dd189154607a08170fff82a243d5a1fad0efd85fec2c361d1b0b2d875c462ea09d11e318305a44a717891df14f14e11aa16831d8a8f50a48a70bb50bc688e4c3fca37930b808e3247d4537938636820cc77460c330f118a01247270c6d04b18b84c2e0216d30ee9820cc77461ed305e9830cc14461e230fd5827ac2f5609e304f68250c18521f7d0ace4e24e18da0963052587eac7d4616550b80874543ba608331dd182f4c18660a2304f585eac13c609ed04a182c4c1852159c9709c2c547a9136138f69828ca4c2709630b698774c7746) (ReplayFast.packedGroup 6 0x157d0beb879b42d7e1e2f042c8f824176a17f31610832d24a3f0c6d04b18d07c2dc61e3704b6825dc2b7e17af0e978f8243a0a0bb50f6c8b07e573231369a0fc23c412c6216f13f782114179e172f0a6c8ddc410b127ef9cf78d7bc134a1ed90b5782e5c436e0cb69af7cfbbc60e20c589cf7c565c116e0c2f0e82886da7ddf0c6d0605826ac11b209ed0b5782e5c196e1fe50a8a8741443d124ef85368558c3dba09dd0eee8246429b60adb0b0d8746c168e0cc7055d85fec72020c490524853942f5a09531583485be11e20a6d04b182ffc2f0a09c50e9282c942e4a2baf058e8ce2413ba1ddd05d7824642b8a14db060f8586c3c7617890afc4aebe10020a6d0ab187b54180e0a070b038586c12361d1b0a6d822ec3bf61d070f838261c3eb61f470f888246472020821052485aa43bba0ae90a7285eb410fa167904c98784c13fa1d930541857f45a5f3e2f0f6985fcc18b21597045b886dc185d3e2f86368258c2be60c0b0ec5826ac2dd60c2504f68278c2eb21fe50b2187c64694e39369017c200411e20c6d04b18558c69ee22f71d7b8c13c180e160704838586c3a36089b0a6d822ec3bf61f470f8d82464720214e104088208477762ef70bc0883043dc217110624829244f1e14e50bd685e143a4a0b250b9282294132639610f09879343b26080f0a9f8257c2e7e082f1047831642fe61ff30f698574c135616eb0a75827b413c6164304314c13e14da0bff058e8ce243d7a0b3e93c7c558c17fe1ed50603883042c3614db045d87c1c130e09190624829242d5214e50bd6825141326396104fe87934167e082f055782a0c3db20c590afe8bdc2411f08010636829b42ac60b6d0bb687db43aba166d058e8301c2c0e09070b0d8746c113614db045d877ec3e8e1f1b048c8e404104216a90bc087b845dee1f11106083124149217110a7285eb4128a09931cb08793411ae082f0557828fc3db20c5905fe89cc42c4617f31c6b85b725def156304e6857342f593af785ff85bfc3f7a1d3e917bc2ffc12ea1675059f4d3de17fe17ff047f87ef4127d30f78aa98314a41ef0a4b0fa5859542e020c3504e985cd42ba608f30505879a411b135779d8487d2a4aef08f104b182e14108a165705e7821646cef3b090bf9499de18da0ae50b7287b942caa3fc1045a4b1de15960c330405491de11b2387784f18f3ac141530778636827b45b6e15431a534dede4d6e161b050d8bada576f0bff0bff87dfc671208fe96dbc31b4746e09ec92dbc2ffc12fe33890abf4c6de17a609ea90dbc2ed4516d3eb7851687b125d6f08010b208fb624d6f099b045d877c4466e30b6915bc2ffc10fa1e051deb875743cee28b790eb8f0da616f08010b208dcdc5e6f0c490a724dcde100239010fa38746c2a363ed8919bc20043daa16410b2c87f824a6f1e250f094e4de10c61d53191b4c4de2e0216d3170a87b4c3e8a17f3062c4e8de60ea1543191bc258c7ad2389a9e1bc31b4719228e50b8087f944661283791eb8975c144636a29febc288c17a637d784f58278a4faf09b90ab84ef5e17fe154d1caa821fa47af15550b2a8c7a43fca379292ebcf79c12c539d79dd185c0253af173113064c75e1152222890ebc545457313ed7906b879642c36098706414eb5e12c616b30ed987b4c186609ab0b7582bac43cd38d78f69831aa51af1fd30ad94c35e12361f5a906bc79643a520c831b2b8f1324eaf096304d5876ac3da60bd30ab985fcc3f661df304f5878a45a0209e30e70853f4692d36578400829b414360c070bc0823a416393c57853687b5429b61cdb056d8586c12361d1b06038221c3b0e229693cbc23142a5223970a724ce5e7db2080091cbc22ec1576161b0e8d8286c15b629c70b8c4c65e2fa215f890cbc20b439c21f130f21823443c521d0905d283162452f09fd058e8200c19053497862c821643db20898944bc588c13d930978aec820a42c313f17847887df42e863c490efa824243ea133178f6a8791c128e091b0e8d8221c3b0e09fd06414c45e3da616b2908bc23c43a423a170af8820c46b8d3a178aa4831c414621700910bc554414e13c178aba85a32582f1f710bb8827445ccd381785368301c6f860a6d06038331c66120b1d1db38748c2ee2084904a94f79e1496094b0f6987f4c135616eb0e758879e75ce09e29f73c57642c320a1904148ff8a75cf0c6d0ea987e8c10c61e231c444b39e14da0c0706638cf04163a08030e918254a7ecf158506428beaa6ecf09eb05e98774a76cf0a6d062d8256c2c36089b06038751c163a1d230b314a59e2ac633090b318294c19052e67859885e026ccf09d90f548286274cf09d10bc04a99e3c4609ec9933c754c128608629e33c31b42da608330f69830cc149617ab1033c75542aaa1fe50e8a827b24f4f0a6d0ab1883943d06204b0f7e8bf0a5b4f0b6518dd4d69e13b2300492d3c7f1413c539a784ec8cfe2534f082304f14c69e11361f1b1f804fa9e2bb21fc90b0c4da9e13b2171104d74ea9e12920c3106384ca9e3a2a15549153c27642b520a189653c2ed4157d34a78ace853ac2ba6086a9453c55143f920c589053c2ed47d453f278ab18938c6e4f1e030f0949c9e72e20a6c9d93c20042f7a1e851f6385a0c3d0616e10bc082084163214db0b6d8586c2e360c0705a38551c6b112a2784a4829c2644f09630aa2857643f9216190e7982bcc3da615d3048585bac11161e3904f18250c19712bc78fc082002678f08010450856842f012dc78fe88d71e12920c7092e3c7acc2ba6088a94e3c20043e4209a10bc04fb1e1436151b0f8d8586c3a36089b0b2387d1c120e22e49663c7ffc16661f4b0570878d2518f0bd30ff54c31e4e8e2707041b82e7c3cfe2f0693a3c558c2c7a34470b0483114148a15570bcf82fc46df636470fd0821842c9e1f3d0b8f4d91e1002352d0b748b11c29ca08bb11dd82aea588f1f0519254d11e2ac63f0704e6857343b9a15d704bf85fc42fc6086d1b7d877ec17f617fb0ffd8b5ec2c36091b0e8d85c6c3cca168504c28286c2bb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9870ac382e1c1492161b048d85c6c14360c0705a3827ec2a0e16bb0ffd8ce5c29ca17ad0fd6859043c8209930f09874b43b260bf523488557450295c518b748c5e4102278510f41890646fb21d86bc28cce242d7a37b706038281c2c36091b0a6d8261c2d0e0919054185aa42bfa15030ec999642f72308f104b185e14108a0bcf0b978536411fa1ed9060587b4c2ae617f30f1487662cb230963234887454633e1ed30525859542aaa09d5065a87b2c2ba609d30f758c7a413c614fd045b51a4618da09631cf7853f411fa3b68b948c258c163e173f05db820bc155e1d050a7e823f43db209e32e3085bac3da6176b047587d0c10c550918ab182ffc2ffe15ff0533828dc2d1e1f9f042f8777c2afe16ff047f87c44137e4111117b8c13c167e243f06038581c3c9a161b0e8d822ec3bf61f471c8083124149214e50bd68264c72c141118bca82ed4ffc20a6d05519df842c360c0705a38331c163a1edd04ee8777412320adb04ed8746c19360abb0bfd85c1c7ffd5411863682ffc2ffe5501056495b8410be157f0b7f823fc2b2273e0bff0ce40419a60b470b0d9df8614da14db0e83824643bba087cadf0c558c3c2633c104a95cf8614da15630f6a877c449de0b1d06038581c487e161b0e8d822ec3df61dfb0e8387d1c72020c490524853942f5a09930e96825343c9a087cab70c5af43f7a68a12a508200418da15630404877c456aa7ca105699d184154e3af71827854fc12be0b1f046b85cfc176e1f1116bc85c44180e09070e82828fc155e161b044d820442a220c4905248536c2e7608bb0efd87c1c130e1f1b0bc085394123217ad0f7082514884216a905e68264c105e0a830f0987b143db215fd0ec9874e4b8c27a6104ce9ca043c523e093ac05e98612c608630475853ac3da615d30b7585facf8c31f1304f15718612c608a50ea9891dae8c3080106368558cb90250a105da9950467121f1106038241c2f6e1cd70b5f856fc3abe1f1f0b0d8226c3a0a151106248292429b6173b045d877ec3e0e09870f8d85e0429ca09190bd687b84884216a904c982a0c3d8a15fd0e9c96a84e5021fe504ce887a43e2a17010b698b8543da67aa18ea98e9d2b5430c6d0b3685c542c461e290b6e8e35c2ae57ca18bff8769c127e50a10f888b29aa94317ff0eda825d43b4e50a1049f5a2862ffe167f04ba8a8faa143080106368558c2ffe0809060482a243be25ac10bbf87dfc29fe1dd70e6f8aedc180e0a070b038241c2c36091b0e8d8226c29b6173b045d87c1c130e1f5b0b4387d1c3e3609191c8085aa43e220abf3410859b43a2a15910b88826bc2a220c4905fe85e0429ca1ee1221082a0c2a0615e31d4f87b143da61d390ab9878a2884315630f6a87a4c13f968218ac88200411e20c6d0bff8ad542e220c7704d785384102215110e8285e0415d21ee10b3c858bc3db261c1058a824842aaa0a4b04a587b4c3fa60bb304d5856cc5a0209ed0aa487f9414e215091e245870618da270913e085c0413da16d30ff2826743da608630452883dab58308010ab1825d415a62b5522a09950467121f1106038241c39ae16bf0adf8757c3e3e17b70b0d8226c29c215110624829243a0a173b045d877ec3e3617810a7285eb43dc20bcd04c987b143a7238c92aa09ca043fca1e350eaa87d2c4fc631e8aaa0c5c549c8165418f8887afa8a8309353320829f43fae1d9f0f6f827fc2cee41418e829f9062a2a38c9145b939062aaa16231dd18c7a2cc83080104788558c3daa338906038241c2c36089b0a708544418920a490a6d85cec11761dfb0f838261c3e3617810a7285eb412321ee105e68264c2d5238fd0f62827f43a720a830afe956043de217170beb878dc3a0a15151c648a3943fca1e2939409d60680021572aac0d6a043fca1e290ab9875cc16e61ed30ae982f4c2da6164b066585c04146a0b150e6a8555463d209771d4f9ca02b5033c490f1a82c546aed72818636827b43c5209ab0f69855cab9030801047885ffc3ac217610fb08769c3f4e097505698ce242e221f1106038241c2c4e16a70b0d8226c2a220c49052482ed411761dfb0f8d85e0429ca17ad0f7082514179a0a27051a87b6458ee1f98aa80c200411e20bff0bff920043ac217610fb08769c3f4e0a6719c487ef412ea0ad306038241c154e1f110b0d8226c2d4e08bb0efd87c6c2a220c49052482ed42f0214e50bd687b84128a0bcd0513828d458ee0858a400c80bc2f2a159112ff580063a5a0baca000c7b4c753d3fff8ab182ffc18920a490a728254c3c260ac504c9823bc456e0bac92ffc53846afe0aa3135f4c7fe100215630f6a8301c2c0e09070b0d8746c113614db045d87bec3bf61f470f8d8246472020821106085e042dc20c490524853942f5a09930e96825344d7d357f840085ffc3bae0b0f0e6f859fc576e2b5506038581c120e17110f88831dc2c361d1b044d826bc157e08bb0fa387c6c176a151106248e4042f0214e50f70825142c5e1ed9062c85fcc3fe61ed30ae985b4c2c962ebf98f48ba8c2e0126bf840082ffc547e3a3f053e87f5c111e1d9f0f6f85bfc56aa0ad315f0859dc130e1d870e828586c3a360a1b056d824643e2208210f5f85e04176a1ee1049785c443b5e1ed90a8a8b07a747f17111bef4a8fe17fe157f12db82b4c180e3cfd177b490fe180e16070b0d8746c3bf61f471c80883026fbf08010636829b42ac61ed504048302415121df118bc893bc163a0c0705038581c2c36091b0e8d8536c11761dfb0e8387c1c130e1f5b0fa387c441232087d1c808204410420c49052485aa415d226810a7285eb43dc2094504c982f3413fa38fd0541857f4613e345f0f64823dc2eee08590f6c85fcc784217589a2fc947c473e159705e7822dc185e1d050a8a8e3242c463cf505da8ce7e63d2155491cfcca7c433e1ed306058c67c2d5e1ed9046c4c67e3a2a3a9e90cfc5fcc11d60c590bd282694513d3a9f86358aa7e2c4616dc994fc2c942e4a08a5062c87fcc2ba614eb144fc588c3f45309f86368258c12fa) (ReplayFast.packedGroup 6 0x40198478831b43ffe3ea30b8085b4c3ba608331dd187b4c17a60c330fe185fcc11d61fb30ef985eacc5d215f104f3858942e626f8928e487f6415ce17450e708d25c10522896b0f4c31b412ea0a3921748d394e5d238c91f51913442e023ba314728588c40554ae98aec824a2e5d37e410f9b54ba6118a14e4b174ceb9cd05142e984008558c3daa16e916bc8c5e45c5a0811062485e24149217110a888538429ca09452e548586c14361fdb0f1d8301c150e32d90bc08ce2439b60adb0f70859041482091b0e8d858ec3e7609fb0bfd8761c2f5a20c1107285a0c179a09930e9682fd43a7215fd3fb88784c10f21d930a9c859e42bf216a92ac09f904116e0cb725d487b64473e2d2eb134c7694164a0ca50fff854143c0a0c050e828df24a952091325d48279c39ce1f67291485cc42ee215710aa69d0a412a20c170b2585f942f9a1e432dd4c574c3c561df4a5d4c558c12ea69290b5b87cdc156e162516bc8b8b43c2614e504d6820442f1217110a7082314116e5ca90b0d878ec180e0a87196c8ce2415b61d1b0bfd8761c2f5a168305e6857f4fee215f90b5495604473e27eeae54c266c483223370ede95042a95309630ab1924a412ea69290b5b87cdc156e162516bc853845c5a14e50562823143c2608b70ec98278c2dd615eb0f6987f4c2ae617f305f98d25c2f9255290b0d890643b7a56e0aa94c301c65b233891e2b85c743c51692998bc8d392925309630fff8279c39ce1f670b98948a4e8520a4b0f699dfc42dd6081b0b738278c1846172d0bfe8314aa4530c5b0f2d8586c2e360a1b060385b6c491974298fff85dc42a9a38e5060b5e0a62efa0c4928145a0a612c61dd31feb8ee8aa0531fff29989ef242db233c905ec85414899216e714aa91f2678ce4330bde4c31b412c61fff33a48739c2a0a5d8922648ce8c3f867ac904f394724df1245490fb3823f4a8920a4b0f6991344d91151c9862d8596c2c361d1b05cd87f6c3c760b47066382aeca59214e4bd64c258c1446362b04f18dd9c496152c984008558c2bf21ef9049c82b1410421e132df08780c3d2144c986368258c3efa1d130ea98218c11d61ceb0f6987f4c2da609ab04a5892c4654e09ecb3a4c7ffcad120a9933c4915243c0a0c050e8287b9c13ce1f670b9885dc453ae154d060b85f946119454984b187ffcbb126f890fb3999243a261d530431873ac4e121fd3058a8248412961554b324c31b412c60bff2a248292c2c96094b0f698574c3fa616eb0eb5873ac13c65f890e7e55126f0920b15049085552f0930c6d04b189c242e021dd305e9827ace91209e32fc4c5a7451356f898fff85dc42a9a3955060b59e2618b61e5b0b0d85c6c180e16db19c485c6416321d293ec4c2ca46cad5d898fff85f44ab127408bac4c2c542e01558984b187ffc2e6209e70a8a8e324124616551dd1890a42d1a17e52b84855d43a263ad90be555a263ffe0ae70a7e823f488e253f13bf895424c1121fff28448279c8de273f0b644c5bac991329a704f65d22618da09630b8089f0473ae1dd304f682f4c104637d6a844cde4cae116089862d8596c2c361d1b06038761c67120c82ab84c258c2a2a38c9049185954485217e50b808bb642a62172d0b468278c2aea09eb05e9820aaaa131fff0afe82c0c3c0642093f048279c6f261701058a854c4f0117e098ab1855a4163214db056d8586c3a361fdb0f1d82d1c157616f90f0985394158a0938a104c7ffc2fa2540904f385cc4e8137e410fb3550266f261701058a9e026719209230b2a855544852168d0bf2827542e821575065a8f8843f9577f18fff87814180a1d050f738279c3ece29d739f8c3244561953f18fff9cbc43b7a338906038241c2c36089b062d8536c11761f1b0a7299bc43c0a0c050e8287b9c13ce1f670b988a75c2ae226810adc82462cde35af12378c545484e230b4ad78c20042f020b41185a5cbc610021fff2bb88586c17361e3b054385e243d220b41041082c6415b61d1b0ec38320cfee215f904f383014eee17f7185368558c14a60bdd0a815ddc66f261700abb8c29b43ffe14db0b9d822ec130e1719058c8539419061fdd23389d5c413ce0c0538b85d5c610021563134085da43e5217810f62989c43c357171863687ffc13ce4e7105a089f0454ce39d6a738c20042f020ae9186b8786a8ce30a6d0ab1822a42e520b1d0f628281cc4e315e31904509c63ffe38c914728ae642fca1f67060b855347cb14471840087ffcc56259b10b0d8286c180e33890f418561c3b0e0b87048d8746c2e361f3b056d85aec3ff617191a4c8539413ce0c051bc988cb42ac617290b8087b14162a09930bd682cb45db159b184b187ffc130e0a830f418ce242d7a0a07048d85a1c2a061d9304d68278c54ea16eb0fb387b4c3a0a0a4b2aa091a42c563080105368292419227f3119c487a0c130e1d870b0d8746c14360adb0bc085c64163208a905b482c72fe63156306038581c2c361d1b045d877ec130e1f470a7285eb4150609931b9354cc612ea0a392e9850cc6600a2e2abe98d14c410015d3184009df442e2249310f419a4c48a633389048385444634d69319a729f8c29263080104c38586c143641318a888fc02fc6308012fa885e242a221ee10bc08286c3c360b1b0b0d8246c2e3608bb0e8387d6c12760c3b0a72831f439d208c50b8e824e42df2683110eb900c2d0631f370b5b8541471923793181e500c63a0a17011e338de4c3a420c4ebbe8c5c4418da5c511a7297544bea269d10b0d8741c130e0c7d0541820442e3a15fd2268827b43a2a61d129688208c39ba6590b4e8c29b4180e0b1d0b8e93b42c3a308b70f9b853f42a0a162319d153b4618da44d104f6874542c4652d1045b87cdc29fa150519d154b463a0a54d11dd1853f463d2178f04e78d69c2aa954d19dd18da8c673d44d184d585eac3da60c330525820cc2e023ea3058a8ce7c3e6d5f5185368558c3dba09dd05418261c170e0a490b0d85c6c168e0cc70b5d87fecb7c223d90a725754610020a6d0ab187b543d06)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb30b39875cc3fe61e2b0bf58278c2be217cd0a7e8fc5c432d54a58b8c82c643e521729134056296117623970b0d85ca4a14b0a1b19cb58296168e1f470b0d8746c29b6151b0b038d262ae4b6b253392c2ffc77ae6224bd92c53942c3608bab592c31b412c60bff0ed282c942a0a37c90567928942e3a1d050f3b8553410fe17e514728292c12961ed30fe9826ac2dd6081b0e75827b42c461da30f218278c8c4b1dfd0b968314ab44b0a4926129c892944b37b728485c89617fe6c253112d05043ced4225bae28758c4bae2ebeb612c564463754c2585ff85b646f921dd9380282ebc3cee60250ffc8307c2e6243c4b012c31b417fe151521e285f442e620c1f180290cc451ca08330ff285f9418667ed90bd58548c13d943c58bb88596c3b221d1b284c53716c9f21562bae2dd624506d55c5bf20879dacb8b0bff0bb885cc4183e0c0524e2ce324943171c586368545471923989181e87f94dd8b08331dd1830cc2c462804b362c5ca43a521ec4bd62c201c11361ebab562c558c3ffe1ed5056990464fb0a16d90b328df2414720bd90b739b5e4e00a1f672dc29e114ae8a161b062d87bec3bf616470fb882eb43cc60c93238255d16100215630f6a8286c180e0b473f228784c702e49450f238251c3a8e091b0e8d8226c13f617fb04ad82eb42ee268050fb8525163ffe16630f3182c8c2d865444bf22c29b4ac8a1e633e228230c163956458fff8251c3a8e1d1b044d85fec12b60bad0bb8828b42e625444be22c7ffc2cc61e630b918330ca88b09e7060b87fe48f0978458fff821242ee20c5b04ad8586c113633c10ea38798c15860cc30f738305c140a47858bf28c01451c95b858f818cc24180e73858b0d8316c3bf630730bb85f616100215630fff87b5481b266790e739b5e4e00a1f6721428cc24180e09070b0d8226c18b608bb0f7d877ec3e3617710fb8821243f120b3105d6853942f02099304e8874b2850b7ad92a4287e24aef21771133482d1aa90b7b0524428586c3c760c0705a390fe2910b15630f6a8316c11761efb0efd8591c3ee214e505d68798c152647058606874b2f60b15630f6a954142c3608bb0f7d877ec2c8e14e505d68798c152616c30e965541614da15630f6a8286c180e0b473d028798c118616c3042e8784c52ce158705c38246c2e3609fb0ffd98002f40b08010ab187b543c8e09470ea38246c3a36089b04fd82aec2ff6095b0a7282eb42ee21f7104c99a01616623a670e965c01611e21d2104828f19c5c560a4b0b258252c2a961ed30ae987f4c18660bb30eb98232c2b6609f332cc857c287f308f1053687ffc163a42f90fb387484120a3c6717158292c2c96094b0aa587b4c2ba61fd3061982ecc3ae608cb0ad9827cc2be244d926cc8552413ce09250638853a42e463196a17cc558caef238170f099a3e4128e1d1b327cc2aec2ff614e504c982eb2d1f30a6d0ab18598c3cc60bdd05498224c29ca0c8327bcc5aec2e360b86abbcc558c3f1215250bb88784c2cb6095b0e8d8226c2ff61d4705d68324c3cc56d79847887ffc129a08cd060b87d9c2a2a17e50e90824142caa0a4b04a587b4c3fa60bb30ad9939e62be215492b3cc754414e16679847887ffc2f7a5a390fb39c1e4129a0c170a8a85f942caa0a4b04a587b4c3fa616d305d9856cc63d215f10aa49e3642e01707985368558ccd72164704a38551c2c361d1b0b8d8286c180e0a87055d85fec3b0e16db0b8c82c64f3720bad22dc82c746cae1fdd0e948320c2d263316a2dccc75c100179b98400829b42ac609ad0b248cf0429ca1e93064187f74163a15030454875a42f0166b98ab18598c3cc660b904d685924a97266390a6d82b6c2c361d1b19e082aec152614e4aa5cc558c180e16070b0d8746c11761f470a7282a4c3c2560b985368558caa72161b0a6d822ec3bf61f0704c385c64cc720bad0f2e8581c19261d1b0fa38784c2a4a0a530a728fb5c88420c82aa9cc558c3daa0c0705a3998e439b60adb048d8746c13f617fb05d68324c3c261d2d0a9285b0c59cd6639853685c6490720b18ad1cc29b4119a7ad92eec8586c14360c07281c8796c12b6171b044d85b6c3a8e1719058c8598c3cc64839861e879741639503984008558c3daa17710fb887e241662178104e8825042e321cdb056d8246c3a3609fb055d85fec29ca236505d65776614da1563062d8536c3bf617870b2387dc42e320bad0f31830343cba0c930edc85f0afdb309d30be98574c3fa61d2b06158f05acdb352290b9885dc2f5b315630424859242ee20c5b0b2d8256c2c361d1b044d8cf0415761d470a7282a4c3cc544d984028e85af1b31fff04a68305c2c621d510bd8543663bf62a990bfd5036612ea31bb258c85c4484b21f37254c87e3c2b4a15152268823c418da0963214c8a3941496164b04a587b4c2ba61fd30b69828cc176617cb0a9585bac119615b318f4857c42e020a110b1885ec41782150904848754418d21e350aba827b43efa168d064687e4c13c542598478906641496164b04a58552c3da615d30fe9830cc2da60bb30af98302c13561d730465856cc13e624b10af893664134a0b250482832dc2e020c6d04d48284410320b59046c87c6417fa082904f65366611e26199065b996662a920c710538855442a1209090b80827048a3161999cd385c0283330c6d05368fa8c89a217011e338748451ca1fe50bf2827b4a9321fb6a54cc7cdcc13244d1147290a6618da0a6d0ff285f9413da0b4f2a4cc7574129a243f198482c742d861e631bc48251aa13317fb0fd65826611e20a4b04a587b4c3fa616d305d9856cc63d215f10aa496c6618e26b198b1885c02963317bd16bc890642c360c07196c82b6c2db61d1b0b8d8761c2a8e22e4a28cc31b414320c190aec824a43fca1e9d0f1a58466174a0c70a08cc7ffcf052626930f49d02471921fff200c8df2439ce481904f3928662a2a28e50491855542fca3cf5121485c04ae121f410ea985a343f461575047587b4c2f9548198b98948a4df1150198bb88d1643f59) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171b04fd87fec3f5a17ad0e96855342cee1d05280655e363ffe6b7505fc8559416ca6d0d0eda95c34cb1a5bf5298685c14eb1a097532868279aeb1b0bff32868307acb1b0bff0fff94634a61a16850f3b825d43ecd518d84b182ffcb91a09750f3b87c14190a0c1f047788cac4962152134148bc043ac61d5304a191324168a082d3d305723612c61fff0fb387c14190a09e70f7388cac496216d334148de4c3da61d630ea98250c89920b450ff28e24cf4c1570d85ff87ffcd61a15170fda8205ad61b0bff04ba821d4137d530d85ff87ffc39ce0975056757436a01a580cb686dafd4c2194d0d8bf282d44168615f4b286c2ed4a21a16d31bc99a0a4921b1ed30b219ea82a21b422504b1584367192720d3d06918342d0a17050bdb85adc176a49c4a306d3bd43e6d7a0d8b7493bd42f6e4a0d85da9c712e41b1fff28068205cb01a1d4f0e909d7d43bde0b0504b79e79478c66be523f256036110a170504b7953d43bdd500d85da9f902c01b44d90af85003611e216d30ee987b4c17a616b30fd9857c42a927bf58aa887ec2b7eb0bb538025afd6126a1f11297a85ba4bdea1d213efac7ffc719271f504f39d7d6edea09230f18831c477461fa5207a8845a93eb381505d95c7d63ffe0b050f739e79478c66c54af7ac7ffc3ece4ef586428b11aedeb1db31d6b830cc2aa60a23057587e8ad5eb15730e79824a4183152f58fff8739c2d0a08850b8287d9c3dce09e72a7ac23c4f3ca09230f188c7a4beea44d90638857c43f4a40f585d98e0543f455f758ed98eb5c18660aeb148455dd62aea1e8b0ae987f2af6eb1dfb38ea87fead6eb0bff0fff93994a0aa1517040b82b4c3d5a1fb520ba854146f921ce72cba8d1343ecd59758fff820142c0a09e70f7385894f3a941758fff9cad42db216651be482f643fb216e70573996d42c360b470663951d2e4eb0c6d0b69820cc3da60c330e7985eac454e7475984b827b2a8eb0c6d0fff98ed48f6a1f671802973943fca0811257285c042da608330f69830cc39e617ab1153827b28f6b38c90fff85e24b9ca17e5060b85534a03163b592588558c5c2a3ba3048987f0ceb6b1e130b0196f82cb6b1fff0efd87eb410227eb50e90892c43ece154d10ba8305afd6b1fff2b5a87d9c2a9a6ab5060b55ad6719266e4b35ac31b42da609ab100985c02d56b17e5180297392e56b1fff209a87d9c689a1ce70624829b43ffe1ed5153a8586c2eb61e3b0edd855ec3af60c07062382d1c2daa16910b7382764f66a15b50548876542bba2b8cbd9ac29b42ac60c030b0182c743c260913040882a442f121ce9329a8233466125504b29ac7ffc11462e150afc85c0413ce1da90a98857145b1541358458831243ffe1ed52a6a9e75439ce1d212e1a8586c133608bb0a72823142fc15235853685a0c15061d9d2210570d6100215630fff87b543b76157b0ebd8301c168e0cc70b6a85a442dce4d6504f38c5d43e0277d505629d752efab15630a7282aec2d761ebb0e8d85c6c11361cfb04a382e1c100e22e50fd685eb4faca75d58f098580c85ca1d950ada5e756bdaa14e5045d85aece3ab161b0b8d8301c168e0b87102657b56158a08c5396a8586c3e0e098738aa8580c2d060a830ede91082e5ab0c0705a38ce24762a1d870e8d8c5d415b617290b8c553562ac61fff0f739795439ce5d550b0d8301c168e33891d8a8561c3b0e0b87048d8746c2e361f3b056d85aec3ff60b190b8c853942f5a099321aac7b14cd8a7d88aeaac558c2e7608bb0efd8261c29ca17ad04c987b14e2aa16033f2a5c5562ac61e13180a905566a461f46bf2ac556415055e558ab187ffc3daa16e90e909d1542c3608bb0f7d877ec29ca17ad04c9874b416ea38c93cf29b156d7ca16910b735d15610021fff0b4885b9c9aca09e718ba87c042f1248e4a82ad2594dcca0ad304ba828e463760a4904b18558c3e2217b7380a8753c5af22e2d0408831242f1215110b888538429ca16af04a29aa54e42a48950e9c82b14118a31e90f09830bc2da61dd30ec987b643da60bd3330a855cc2fe609eb0b0d954a45f456a95a14a930542c361dfb3c7285eb2852b1ed5056293d942c360c07196c8736c15b6091b0e8d827ec2ff633b8a44ac200418da156305ba9c854f6ca0ac50462877442c821e130ec9998542c361fdb0f1d8301c65b233890e6d82b6c78ae091b0e8d85c741386163b0ec3821e42d0615390529857e42d526ae5308ac5ffc3e2a1631142c82f04155a1e3305e987aaacc2b5ca923488e3242e2a55410aea887a2e42b4c150b0d85cec3bf624190bd69f4c47d6d4c1586038cb6467121cdb056d8246c3a361f3b0ec388392e02b1d21267282dd4efca09250b1285abc9aca1deebbf2d479412de7be523f2c5c442d5d7be59c649e794d7cb170125f2c5ffc3e2a39a7108a873cc3de61fe50f6987f4c50b20aab0e758a424155979e58b698b854d3cb1ed30ea98250c74e951e58408854442e227b650b5782764600a1ee1061799b9618da5ce50ff292b94d5cb6ec50b8052b963e2a39a704d4858c4471542e58f918200cb7c15ce586368c354a9c94ce5845f85f9456e954e5908a88a9c612e3330bc72c558c117637bb1cb05239614da175b0fed878ec127216f90f7c830f439d14f65845d877ec29ca17ad05628e582f6cb08010f6a85e041436161b04cd822eca5d21fe0beb2c28b43d995d658bf28cdd2dacb1d2126b2cd99c39e61ef30f6987f4c2da60bb30ad98845a92cb15050e828df24dcca0975349487c442f6d6e6585ff8bda29ccb0bff0fff824d4176a6ac50a8b9de943eca390105a387d1c2c361d1b062d8536c2a361607343296194d64a1d0532e2879dab0cb0bff38325a19617fe40653832d8194ab8950658b948ce5ac0cb3bd732e25019617fe1505060282b3c69320c1ebbd2c23c412c6156305ff96894ae4a67250ed2832942a0a37c90567830143c0a1d05060f823bc3cee16253052855344f2e087f0a97962942fca15150a728a394158a0a4b0b258784c3da615d30ec982ecc2dd6) (ReplayFast.packedGroup 6 0x9a70bf28e32451ca667d3ede826ac3b561ed305e9823ac13d62974b33ec5c542c46095512148588488fa1ceb0fe987bcce8fa1fe905d48249c3e0a31baba3ec7f243c4e0c8518dd511f62ffe29092ade87e8c2f4616eb0f75827ac114a1ea505a187b4c2ba60bd30bf982acc3d1616ab0e8587664155a163904f487a343af21d30bedec31b413da08fd04148c1daeb7b473d3e9e556f612c62c6d0fd1516f62c621f150646566f618da1cf30bb5823ac7d4e3097050c827b415ba1cdd04aa85e8c2fca1f42b35ec5b4c3ba61ed305e9823ac17d609eb295ed0734461208fd0fa28590c3aa61f12a65ec31b412c63ba3183a8278c172608233eae5a2f617fe1fff060b8c31c10fd60bd86368255461aa17153a3a5bcf6e1da4a4ca79ec2ffc3ffe157f18638285a8e7b0c6d05258552c3da60c330b69826ac13e624b1302e5f4f6c07a64dcae9ec28641382753ca69ecea9c2be1753d8638954f612924e3cb29ec3344544d453d84789d8f439e61ef30f6987f4c2da60bb30ad985c04754e2c19271ec55242be1763d8478831b4612e0a1904f685ea42e2a1cdd115385c0412aa16d30ee985f942baa1dd50f6982f4cfdb217f30fd9877cc186208990af8940f62e8a1f98b01edd77413561dab0bd587b4c17a60c330e7985fcc11d61df304f5820cc461224b10fa2853f42e0221151cd38775411321f98baeec31b483ba08eb0e758f3543da61fd30ff2821542da61ef3202e5077618da62dd125885c04422a1fe504f685ea42c460a190fd1873cc3aa61ed30b7588c22c5bb0c6d2f2e907345c2a08550b36820a42c863936b26ec31b4beba16d320e68b8543da6166d0ff2820a42c8608eb1c9b57d76496217010f8a85552eebb0c6d0e90875542aaa1fe5335a87b4c39e60a19056e877046661435d8bc48a762fabb09ed0aa18218adabb725d2aae9e3b4185d555d85ff85ffc3ffe15d9282e82afc102e09bf0464828e415a6685cbf2ed5e7412c55e5d863685b4c10663ba30f69830cc39e617ab184b8286494bb1cdd04f65c9762ffe5c5d0aec94174ae1a0abeae2ec2ffc2ffe1fff0b1782b9c12ea152ea22ec2a243be2691d282a5a176100208e104089be72a0bb469d063658176612e405d850c9fe76792209ecafcec829c2e016f9dbbce93e76941a0c2ebbcec57648f39579d99138758cde39479db5ce92e74941a0b5eb5ced28342c1d4b9d8fff93a74bb3a08170b7382ed48f915d9d85ff85ffced3a4a0d0edf82afc137e16af224e90674ad6a17b6b8cec94dc29c9519d8544877c49499419d998385534117e38c9248e53a762e22569cbb4ed283415ad569d8fff92834102d469d85da8f19c2e0220a705258552c3da60c3304d5827cc612e0a190bd4827b2e93b2be1053687b546161449dbbf68fb9af13b0bb51e3396fd45c56094904a585c043fa61fd10ad9831c2de3b0c6d1f538c89c39e61ef31ccd8554c3da61fd30ea1826ac39d609ed041187e8afa3b500d0ef75747617661ed30e7998662ea3b16b30ad987b4c3fa616d30f7998662d23b70ed2cf6524762fca5ce4b88ec29b42ac61ed513f85047687da6a1d052487ffc180a150504f38739c2c4a4fed13d68a9d2d43b08010fff967b43d5a0c49153a8586c143616910b7393fb439ce09d918ba82104600a6fed04f385cc4ffda154d2eb28305affdb1fad1a2c82dc2dfdb77ed1b3353fb6b9da0800bbf6c258c39e61ef30f6987f4c135616eb0e758eb9c13c60a231a5150fb618924cecbef6c2ffc3ffe3901056987d1c2a2e1e770e8d8546c614159ed8ab182ffc3daa44ed317685924a5da30a1050d8586c3df61dfb04c387eb42f5a154d0e9682f8c72623bd704df54bb63ffe7cecb176c7ffc99da7cedbc768205ab9db0ca10ed085e0299db30a1050d8586c14922a74a276c5edcf1db0bb51995563b63e0a0c850b428beaae1db1fff04589e534fada4d6d05fc94db4102e17110b579edb4ba1a1d4ebdb6db5943bde0b0504b78f18cf7c9536d8f889f7d4a5e9436d8b0d82a6afadb0bff0fff82b4c8a994d6daaa6829243ffe686d0b32825946f920a3905ec830e4120a08170b739b59413ce08010ab187b542f82178904b082a6c2d361e9b0b0d8246c3a3631752472858ec13f617fb04208310414f21fad0bd68324c17ea1d2cb436c7ffc1892606d32a08245ac0db08010ab187ffc102217c10bc49d0b43e2216910b739fab439ce096104829b5941536169b0f4d8279c2c36091b0e8d82d1c91ca0887055d85fec3b0e14e50bd68264c118a1e130b01948d2fd5b7b750bd695ab42c361d053f9655ab610020a6d0ab187b543b76157b0ebd8301c168e31750b6a8ce2418823b150ec382e1c3a36171b056d85aec2a3214e504c98784c2c0615b5051e87652fe5b080105368558c3daa0a9b0a6d822ec3df61f0704c38598429ca0c4104c9874b416ea762d06018580c3c261f470e8d8581c67120b1d0a8c85c742d5241cd0b8087c542c62611505e08a424702a0a32bb16c7ffc2d06523519c487864118a0a070f0387b9c1236171b2a7a824ec187609e7049c85be2e85b0a6d0ab187ffc3daa08170b8885abc8d9a161b0a6d85cec11761efb0efd8261c29ca17ad04c9874b416ea1d051c649fb34538e4d4d0a8d87c6c2d061d1b044d87d1c120e1e1310728764c10060b1d0b8e87ca42a3216a9308a85c04839b6ec506365fb363a9e4be50b8099b94f3ca0c2f0462825ba8d9b08010ab18286c2eb61e3b05a38331c538e17810ea7821041882090536b2877bc91ca4f4d0f0982b1429ca0cbb0f5d8246c1136163b0403829e4192617aca7a6c558c2bc642e50e74857e495ca1fc31ceb5ad36120e3b14a5a6c558c3daa08bb0f7d8261c29ca1d2d0f4987a0a9a9b29c716408ce22aa9b0bff0fff915365ed21516bca6c23c4176a3c67175f8292c12961ed30fe982ecc2b6615f10aa4874147831564d850d8586c130e2be11f63569362e0a08850fd7529362ac60bff0fff87b54af1a16ff05f18245c15a60975051c8af84ca82158705c3829241236))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17050ef785c0418da08333414830cc3c7a2804bae9c31b412c617010b69820cc3da60c330f85823ac2f5654d33d698221495a609ed0ac185e0cff2614ef2369c7a9419717ad386369cb4c13da4ad38f1e9fd4ae5a70bff0bff8559c2a6e1d8f041f857fc29fe0ad33c695534e3ffe1d173a498205af1a70c6d05ff9fd4c2c7a1e3d04f6857fc12ea5752bfa9dd224bea70c6d04b18560c3b063708aba9c7a0c130e1d870b0d8746c14360adb14e38b7a2a6a709870ec390d4e2c361d1b050d8301c15b629c7196c5554e17fe1fff0b63825d42ccd59538400829b42b921dc90a8c5454eef26257706368258cf4a6157d1b3b9d94e10b20aa50bcc5994e3a36151b14e35e94e18da17010b698774c10661ed305e9830cc116616b30bf987eac11d61df304f585eac692e1ea52cc185f94ff265b1304f6878f499797f9386368258c2b061d8305d15de4e11e20c6d3749873c42a924b930f369464a97270c6d21c9825b4a32563938a8a87952872708f10b8085b4c3ba61ed305e985acc11d60beb30c9827ac14e21d3d0a8494af2a3273b0930c9c5acc2ae60a710aa8878a2dd2766930acf9da4e18be6c930f8f59a4e761208f10b599950ab5270c6d0b808555429ba3ba2a949cec24149562938ea787a5c119e16cf3649c2ed4992717013a49c31b410663c670619878f43a7a2804b449c7adc14ee09770b8b85edc3e6e1f3d2f89c541494196f138aec90d8a9e272dc704a487f442d660b890f69879cab6271d3d0aa18567296270a6d0eee87f742d05631384789644c9a7a5d13863682ecc3f661ed305e9873cc3ba61dab302e5644e11e21ce10ba28552418e20a710a8487544afc646130e7987b4c2da66b18b309c246c2c75461386368258c14323ee704e085c042da609d30ee985f4ce4ea1ed30ae982f4c3fa617f30479874ac3be609eb0615825a411321575064a873743f32088d0a7e9df8e2e5a09e2abf1d6f8c143209c12f2e85c02b7c70bff0bff87ffc39e60af30b7987b4c2ba60bd30ea587e2c11960bcb056a85ed4146a08fd0478873842a920a710a8487544182a0834af71c31b42d6615b30f6987f4c2da609ab0f7998172b5c7080105368558c3ffe1ed50aeb825fc2fe217e3050b878fc5dee1dfb05fd85fec3ff6161b048d8746c2e360a1b0edd8301c2b3608870b3d82e1c678e37813a4e87a0c3fc209fd0f80879042bda53638faa826d4172943638478831b4ac860935353187404160217910fc887bc42fae1e37043885acc2b661db30f6987f4c186609ab0f798252c15d60a19184b827b439ba777cb531c23c418da5f23057285b943dca1eed0f0f85b7c2fbe16010ab687db412aa0a4b0b258792c1296154b0f698574c17a61fd3061982ecc3ee60c0b05b585bac3fe608cb0fb582e2c2b661ceb04f9828642c323ea73cd185a643d3216351d53857c42a926882bcd1c23c417fe66a3245187384133215f104a49728c18e21ffd0b44820c43d1268a2b351c23c412c614fd0acc8278cb94615f10aa4829c43aa21f43144d5728e11e2096304a48209418e20865041885a242f2668a38fac825a2914708f10fcc85a942e8a0c710618857c2be4708f1063698d0caa460ac90f64827dc2c321cf3057987bcc3da615d30fe982ecc3fe615b3269e873842e8a1d98aa91dd30c11e209633c1182e142b3e1cf10b7891cf4eeba622304aa87f942fca15d50eea92b0cbdfa1ed3050c85b4c176609ab0b8085ea454816223ae1182864612e58c2ae11c73cc15e61ed30ae999ad43fe608fd1d105e08e18da09633ade859f43cda176333e19630c14321cf30f6985b4c176671430b8059f0e95861ed30b6982ecc2e0241c30f59856cc3b6615d30fe9830cc3fe61f6b0f798252c15d63ea70aaa825543baa17e50fcc87d0c3d4a0862a0e1c23c45b8e15f10e7085d142a921f99063887fcc138215d3057982862958708b30b5985fcc1496155504aa877542fca59830fcc5d30e11e20c6d04b1821142afa75bcac61c23c418da0963056e877044f82170104f6889042da61dd30b3e855f43da60bd30b5985fcc3f663aa70af887384a079634386368258c3ffe16ed0ac18760c3a2e3ad922a15950e754e2b00a2a1c5b4c2e0276431cd39250e112217aeb8a1c23c42b821dc1050c87bcc3fa615b316e39c10aec8721490f795590e18da0963302182bb42dda16e30f1b856fc176a08f10a8a855541496094b0aa587b4c3fa60c330b6982ecc2b6609f32e9e85c02e08715f10aa4831c2c0870c6d3c019ba0ca3061cf3057987bcc13e61ed30ae987f4c186616d3065987fcc2b66154b38c182ed4bf3a1d55056487b242fca598305cc85f543b3159838b52855142e8a4f7cb8c1c283cf40551838636828647d4e30970b649fc0add0708f1063682b942dca1ee50f0f8757c12aa0bb505258592c12961ed30ae987f4c176616cb0465856cc910615f10e7085524106a68838a84829c2910708f104a4831c42d120989045a5fc0e18da09633d0182ed4a0ba44d10b3e879f412fa157d0bb19780c3b8217010b698774c3da60bd3045985acc2fe60a4b045587ecc3aaa17e5288187384ca7a3f40a881c5ffcd4061f990ba2830b2bc071555052587b4c2da616cb0b8085b0419697a038f8f85afcaab96a0386368258c15ba1dc10b8089f042da609ed0f69859f412fa16bf0fa582ed4146978038478831b43a020b010bc887e442fae1cd7043882ed42d6615b30f6987f4c13561ef304a582864612e1555056e827b2a7fb08f105ff87ffceb7a1d610bb082b1c3d8e0bc70e9387c9c2b4e0a670600853c415e2457d0e9096df495f97efd8a8a85552bdfb0af30f798574c3fa60cb30ff9856cc3f3216a50aa293df295fb0c6d1c6494df413da17150b11825542aaa17e50aea9ddf429d61ceb05758574c3fa60c33065987fcc3de61db30fcc8fa9c2d4a4f7d8668829c2eefb55bd0fd185bac3aa61ed32cde56df611fa0829184b8a4542f31537d84d5876ac3da60bd30bf9823ac13d623090fa2853f43f31457d84e38c31c2a9a) (ReplayFast.packedGroup 6 0xc710b59856cc3b661ed30fe9830cc1766168b0425854ac2dd61ef30f3582bac2be208bd0bf485e942e4a15790b7b9246c2d461e430b4682a3413c60cad0f4a5246eac360c2305d15446e17fe0ba53b4582ecc3da61cf3053585fa41179561b84b182ffc2d661eb30ad987b4c2ba61fd30b75878ac2fd61ef30f358278c117a17cd0bf4827d42bb20aa504ec82d442eee1f13047b873dc118a177d051287a0c9ef214e4bbf5c23c418da09632a7585d74ddd616b30f5987b4c2ba616d305d9879cc2a5609ab0b75878aced1615f104f683274113a16f50be685c0413c608530fc982e243d820c8cb775c31b412c60c713b4582ecc3f660c730f6982f4c1866162b0ed5877ac13da0c9d044e85bd499d717cd06118278aa9d70c6d23b5831c43f4a768b05d985ecc3f661ed30ae982f4c11d61d2b0ed585a343eba09ed044e82e8a8ed708f106368258c2d661eb30f698574c1766152b04d585bac3c5615f10b4682a343eba08ad04f68278c193a089d0be685bd2a2d708f106368258c17fe17ff0fff85bb4130615830ec182e0c2f0616e30f338559c2a6e1d8f0b2f820fc3afe09ff04b685db416c608e30aff853fc3a2e0ad30464828e412ea658b0b9f90e2c3a0a420b39e5938ac3c9a0c7f2f55986acf25671ab063885acc3b661ed3061982ecc1816084b0a9582dac15d615f10b469fe4c3e5a1d890bd2950ac3d2971ab8478858c48a5561ab8ea887f348e560a70af55deaac3e820cb12a9587f3413ea46ab9d84858aaf55708f105ff9dcacd65670ab0f69829ac117a1e210b808274c3ba615d305e98312c3a561fb30b46857c43e5a1e94b855c23c41766084b0a95857c42d1a1f2d066087a52ee571d510fe687ec48e5709f50f598574c3c556b2b85ff9e4acaa560a8d0a95874ac3da615d305358274cc71608bcaa95c23c43e82452b86188ac02f25708f12095857c417661ed30b5996f2c18e1412b9d53830c42d6621090546538aec05633c72b15c90fc4182462b8400829b43bf617fb0ffd87c442c361d1b0b8d876ec2cf60b8713d18abc42d05542b85ff858c42d1a0a950f60877042b7e1ffd046c9250ac0570a1b0a8d8586c3a3608bb0efd8261c3e8e1fad0f418a9142d055bcb8fd982f4c3ba66b18b9e5c23c417fe17ff0fff9032c2d661eb304d9856cc3b661ed30ae982f4c3fa60c330b6982ecc2e66088b0fc58232c19561d6b05e5879ac15d608bd3fc99c12c114a1ea50b809b02c143e0b050a77832e415721fc905a88554439fa0ae1060a857c4185a1e350b1a85ed4166a1d3527895032e17fe454b0b67822f4110a17050535859ac3cd614ef050f87b4c2ba61fd305d985a2c11161ceb28c59fe4c114a1ea505bc832c41571454bb825829c418e20bff0bff87ffc3c620a1f0582853bce4160b510aa887b4c16661f0b0bc587d2c3b9608ab0ab5823ac182a0c2d3fc987a9419721fc90e7e82b84598e16350bda854d43a6a16311ae485c02e0971e210ef482fa42e0216d304e987b4c2ba61f0b047587a2cff2608a50f52875e419720a1f0582853bac7171e210b8050e2e12ee1f4d34c58dbec688e16cf0502853bacb17498b04bb9a62c3e7a16ceb4c5c7e8456a9498b8e829aa2ae3171f4735a65462e11e2768b0538831c42aa26e8b8418857c29d172d553b45d54f411e1568b8f4294d4cac9a29c71d9392c62d5171f3d0b679082ce61614ef044295d4c2efa4f0b0b5987acc3b661ed30ae9830cc2be61d730ff982bac3c520ba30f5285384c7e634970e9753c2eb6163c18bb85daa5429c9570b8ab189e5c3dfa1e530f0956c2e29c263f32df9874bae617690b3d0587e5463d216d304e987b4c2ba61f0b3ff9874ac2a8a0ab9065885a32d21708f10b5987acc3b661ed30ae9830cc1766088b057582e8c3d4a0ab90aa897ecaf41708f105388554458326542b905c5b4c176657f30b805082e11e209490aa49402ad81716b30ed987b4c186616d30b4582bac2e020ba305188229416f1500b8fd2857c493ea7f92bff9c55cc3e1608eb0b1491b4c174557f384788b71c14e27bf38aa8857c2b7e716d321f987b4c3d4a08eb3fc958fce18922796a1f9c5b4c3ba61ed305e9855cc2fe61df30f148d25a8be769f328f99c7cc3a9d69f38bff82afce3e74ab33f20547ce95665ef327799f9043d4d5ef385ff9f904137d4ef3856999bccfc821dbeb379debccfc820ad6bd79de3ccf9e60a6d0ab1858743c3a0a130b0994672f9e76cf33f2082d7ad9e774f33f208583ae9e72e2d1ddd9f904197e519cbc79c5c14c5d27d1cb479d4d4caea616830bbe857f410221e350b5a82f34165a17ad0efd8df642ff5477386368258c17fe17ff0fff926ccc4e61e7d04be87b8c15fe177f0f0b85afc3c5e0975051c82ed4a2e665b304679c5ce3e7a6f12a8b9c23c439c217010b698274c3ba61ed30ae982f4c2d661ecb0fd9857c412920c7104c485a241569627384788258c17fe1fff37d985b8c2bfe1d170e97828e4bea61f3d31499f2cc39c217010ee982f4c3f665fb38544857c2df670bff0fff9b6cc3b6a0bb50f8f830bc102e09bf051c936ccfb6665b3378998a4afb670bd5335e85c02db6775b326d9c9f04956575b393e09d8cc8b6565b38b749caca8b675293063687554b526202aa4d9c23c418da17910fc885f5c3c6e1cd7043882ed42d6615b30f6987f4c1356094b103392ace5fe20c6cb959df2cc3a5e1e2f3649830baf9670c6d04b19454c2cfa177d0a7e823f4a86617c906368258c17fe17ff0fff9b8cc3b0617830ab3854dc3b1e083f0aff853fc3a2e0ad304ba97d4c2c7a1e832ba98261c3b0e17050b0d8746c143e0a1b056d8a71c2e021d190b698274c2d521ed30ae9823ac3d167f930452875e2dc677a332b199d8ce99261f1eab19c31b42e024ad311985e8ce17fe17ff0fff876d4176a1ea70edf82afc113e0cbf056b87afc3e3e77d2aa19c2ffc2ffe1fff3b499d74c3b6a0bb50f53876fc157e089f065f82b5c3d7e15bf3be9c205c2c1e0b5f04df82b4ce7a657530b1e91172e7a7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9270b829c29ca6a67d272ba982714144a16830bbe8589c2bfa7026a433cec243ffe093305905819e18da1fb10b5987acc3da615d331d38222c153a089d0b5c5ee9e117a1f253b45823742f6653a7927e87de2c74f0c6d0be5854ac135609ed26d3c55d4bcf575a78e709ca9aab4f08f104b187584104e170504428249c3c4e0b430f188248c16a208710b59876ccbb0e1ed30619853f42dd60aeb04f18554c174572a78aa487544ae4d62a795b888bc2854f15630ac382e1c1236171b04fd85aec3ff614e5052485eb475a209931a985c29e18c22e2d0a7287c24fe4f2d79052483124ee154f27847887384560157278fe6829c43a121eb30ae9859cad64f090b0e8587b4c17a616b30fd99e49afa4f082705139b49eaea62e2d3a93c55645e6d552784b185b4c74da1dd2bc93dda2c14e1592784788258c2ac60b850bc287e14108a152704fb87d8c193e1d052013858c43c620aef3be38293c18c21705305294d4caea62e2d0b4185df42bfa17110a70820442e5e702705e787bf42ab2719cb813c7b645d2237710fcc5009edc8e70c7276395f1c3c4277c7859e9bd1aaf8f0a4f29a995d4c2d06177d0afe85384102259c7043798fcc179e4dc70ae99171a9b8f0c6d0ff99051c153a0858a2e3c282c5d2269faace3c2d4415721f0b044587b4c2ba60c0b0f5987ec4174a59faa763d8b1c149e08850b82821bc15de0b513563c248c958f0ab905bc94b1e5fc21f0ab163c78843bd20be90b8085b4c13a61ed30ae987c2c3d160cb90abc821bc160a0aeeb863c31b4113a474725238293c3c426f478b80820cc186617ab049e889028e8f0c6d05a1821bca68e093d0f108ccc2a68f0c6d05ff8293ca6a657530b4185df42bfa14e131f982044179e41470ae98282c2cd608bd046e9a11a828f1d730ff9878a410b16e4786369d21c2eba0b5d046e97e1ce48e4a4733435a91e2ca63530a523c221460417247849e82d0c149e086f2ba985df429c263f3040882f3c908e16b30f698302cd08f14d934fd5211e18e2087105d2853d43f323f712f3d57e1ee30e093d052795d4c2efa14e12cc3821bcc7e60bcf2ec3831c43f4a0ba505d18b9243f315d878f59876cc2ba60c330ff982bac3f3217a505d15661e16a2087112e382ae2e30f093d0527822142e0a086f057782d4416f20871188b85a2acd0f093d052751a1e2ac61e4d3cdd828b4ac5633c7050d8546c2c361d1b0efd87d1c7b821facba43c31b4b60e0c710b5987acc3da615d304d587fcc44821f1d054e8227493f6086f059e8293c110a14e131f982164179d5b07863682ffc3f4a0ba52dfd827b4135615ab0ed585eac3da615d305e9830cc2d661cf30bf987d2c3b960a6b0ab5823ac2c660a0b0e9582d2c10660871045e82d4410de17012a039701c29ea1cf5057a85a8cc3b627310b465701e17460923057782c14d00d540785ff873f429c270070af487662d00f6ffb0af49c01e10220bc105ac82a542e5e08910f8f5bfee173217e905e7826a4118a172f3dfdc2894c0755bfb863687c74153a089d30fd87b4c181649fb043782cf4149e088529a985a0c2bfa08112cfdc7d64d3f717110b97527ee16a20cb912e3821c2c3f717f30f85823ac17320cb905e7821bc2ac60ba3059e8248c149e5a4d0577831844f2e57533052878943dfa1e12b67dddaecc97664faba7dc5f2ccd76082ab27dd2aec89f708f106369b9ec18e216b30f59826cc3b661ed30ae982f4c186616d305d98752c2f96152b0b758232c195617eb05e582bac2be215752f3d827b4193a1f1d34bd83234e5b609630bff905ec1859697b84b187cb4115a61db04f1905ee2e261513203d579eea0f60c6cb73dc31b43f4a16a53b4582ecc2f661fb30439831cc3da615d305e987f4c18661f4b0ee5822ac11d60beb0e958774c1056174b0ef5855d480f609ed283dc5d743eba168ca03dc31b42ac617ff064e87c74113a61bb05e6830b4122679bb0f2682cf41746092305a782fbc18c2170529a998294a1b216830f098594c2f5979bb8436877ec2c360a1b06038cf1c8c5561bb84b19876c3e2609e30b968cfac191976bb84d5876accd771ed305e985acc3f66768b063852aee11e20c6d056485b243ada08ed288d831c42d6674bb8f69952ee17665fb2b25dc31b417fe453b3a9d82b242d9209c90eb6823b4a2360c710b5987acc2b661ed30ae987f4c2d16088b0f79879ac117a17e90b9282a942af216f70582873dc16a208b8ba9dc31b412c6493b3bf5514ee18da0963364d9016c927750db0b36832743e3a089d201d831c410e21fa50b529da2c3eea0bb30bd987ecc10e60c730f698574c17a61fd3061987d2c3b960beb0e958774c2e961deb396d9876c3e2609e30b968308c3d19603b924085392807708f104b185acc3d6609b30f698574c17a616d305d9879cc10961d4b0a9585bac103608cb0bf582f2ced1615f1266d9bb6cbdb6170130ed8304417121d25045282094f8c161db85ff85ffc3ffe5cdaaf6dd33ac12c56edb84b187a34e5b617cd04f18209417121ec10f4a87cd461ed72db85ff85ffc3ffe1701054a9736e2f6a0ad50fea5336e12c60bff0bff87ffc3e5a08ad0bda82b5413c617cd0fea5436e11e20c6d04b182ffc2ffe1fff3f2d85dd429ea08f5043885acc3d6609b30f698574c17a60bb30ea5854ac135616eb046582f2c2be209ed0bae87d743d1a1f2d045685ed415aa09e30e8987f52fcb70c6d312d831c43f4a768b05d987ecc3da60bd30475876ac13da175d05d15496e29fa1f12b12dc23c418da16b30f6985b4c14660bb30a95826ac2be209ed0bae823743eba1e8d0ac482f042e01405b8478831b417fe1fff056485b243ada08ed288d831c42d661eb30ad9876cc3da615d30fe9830cc17661e730ea585bac2e6608cb0eb587bcc3cd60aeb0af8822f42fd215d90bd285c9415c2669b05d18743410220b88b34dc258c17fe17750f21823d413c61cfd0456858d43c6a0b89059a82b52d93708f106368258c17fe77eb056485b2413920a010eb6823b4a236) (ReplayFast.packedGroup 6 0xa1abd67c3124149214e53d6287eb2e59f0bf925a7823c4110a5a4d0bb787e5c3c4e164d25599daec13561dab0bd5820c43da60bd3061985acc3f660833300657d3e11e2554f3ea782fe4969e08852d2685dbc3f2e1e27348752d3e11e21e9704678209cf21e084ebea7de13cfa4e1e9704679953c109d554f854c9d63aca9f178f2498827843dc208110b4185c442bfa1f8f0e8285934956609ab0ad5876ac2f561ed30ae982f4c186616b3050587ecc3be608333b4587c6463d20c710b8082d0413827b6504e285362f09f1f1136939d63c29c215970f178289c3a0a164d2559826ac3b5617ab0f6982f4c186616b30fd9820cced1631e9160c9cacac71f0a6d0ab1875f4199e1f6f044295d4aeb1f08f13b47875842ec208270bd38789c110a57530bbe874f43c7a4ab33940826ac60e20858bb47c5ffcb11e4d0f0f4b8775c3f2e08850f888735c3a0a164d255985384176a49b304d5831543f2a1ed3160487d2cd1e5588f86368258c2cfa1e7d04be855f43cda1f110b5f874142c9a14e1040882ed4e61e47730fca9051c7c420cb4b987c2c54196a16cb0f69855cc2fe67fe7042c5343e11e25df704279683c17f2790f85828313cd21f4ab30b26826ac3b5617ab0f6982f4c186616b30fd9820cced1631e9063891364dd155a0f84789495c3a0a1d3d25598593413561dab0bd587b4c17a60c330b59855cc2fe61fb30ef9827ac10666ff70f148d25c39c27ff78af88b71c2e016ff784b18558c2efa14fd0f418278c130e0b870ec98586c2e360b470b5d8784c158a2f36aefbd495c3a0a75f6a6fbc2f4c3c6575f78478874f43c7a4ab30b26826ac3b5617ab3b5d87b4c17a60c330bf987ecc3be608330b80828c43fa272812d26857c4aea61ce10bbe8d25aa5ef0963255982d0c13561dab0f6982f4c11d60beb04f59f5dc17460c2304f185f34a4b570f78e9e878f4e50214e134c582adc9566088504d5876acaea61ed305e985df42fe61df31a4b5cdde3c9e698b0adb58dde104e698b04e35f5de58da0962aebbdd5dc16a24d77a4bb940daeaef08f106368258cad6e17610abe9c5dc92ef1f4124335c5dea8ee1d513a3b87b4c2ae617f33ff3931dc2f661fb30439831cc2ba60bd30fe9830cc14161dab05f9877ac11321ed93bdb9a6da98ef5fb304785d1dea97608f0aa3bd1edc3f6216b30f5987b4c2ba615f30605826ac2dd61d730ff9822643db259b73bdbc258c29fa25a724db51ede3e4a0ba53b4582ecc2f661fb3043987b4c2ba60bd30fe9855cc2fe60a0b0ed582fcc113249b72cdbdff9cd36f14e1062c526de18da1f1d04f682d7411ba0811046c57ade18da0963057682b8ca2d556b7b11b82ac419621f41385b94adc104e7a57379b54adef16e7a570f27830c463d216d30ee987b4c17a60a730fd99f8daf16f48672c5bc31b417fe1fff2ccb5c2de18da0bff0fff9dcdcde6e599724335bcde2a02616705535dcde11e217e5052a994dc2a021d610fb08209c2f4e1e31049392acc2e0a09ab2ba987b4c2efa1f4b061a594deac6e1ed30539858ac9c6e17010ee982f4c3f660c313f1bc23c42be24f2729b3538de18da09e52686558de18da16d304858c7a413ca1e310f1c93434502678e6b11bc31b482ae0b51381b95d5c13ca17272686858ac3c561ed30ae982ecc3d6665d6b81bde35ca06f0c6d05ff9f75c168645d70f6982ecc1216768b0fd887acc2ba6088b3c7385ae43c720a9d276b8237411797dd78535879ac3da61fd305d9856cccbaf768b0fd85175e18da0bff0b5987c2c14d608eb0fd885ae43f4a0a9d05d185d7411794ed7863682ffc2d661eb30ad9876cc3da615d30fe9830cc2d16088b0f3582bac168616b9054e822f42eba1f79045282e8af1af1fff060082a9c16424a6705a1854cc12461fd30ad9873ac3f621fa505d155d5eb2ae17a7255982d0c135615ab05d587b4c2ba61fd30b5987c2c11d61e8b058587ec415721fa50f929a59c3c71595798f485b4c801a1ed304a485acc3f614157a6cb9be5cf4ae08cf04138793ca4ad565784199995e186617ab25595e95e84ae0885053785dbc3c4e5257a5598f4c463d14257971695d4ca6a6177d0b418538410227f270afe87c2429ca09c5056c9c09c115e16270ad7874f487e631e8b7cbc79bc2a9e0885171695d4ca6a6177d0b418538410227f270afe8331429ca09c5056c9c09c155d4d97863682ffc3ffe179524cb85804b32f156d0fb69199a932f5897254b8233c104e084f274b82c14852e0c4ea74bdaa5cc6ce6b670fd8833042d661ed334f35aa5ebfce0c4ea54bd139c110a5a4d0f1390a5ec6ce092335b387ec4118216b30f698242c2d1616390bbc5625e11e209630ea887ac4f62e44e70442969342ede1e2704919219c2e8208c106609d45af62f08f104b18233c104e084f243385d0411820cc12e0b8313c12467517b50b8574c2f66150b0f75857c42c721dc50bbc85a2c1316158b0f6982f4c186608eb04b987cac1712168d0456853d44bb16a178f45874ac29d61f790b468229429ea0ba2ae0bc23c4160a14e13a5d9905aa82f0a490bd65905e2ae617f33ff3821643b32177d0f6c87a0c3f1e0a2521535ff9eb3ce0c6caff3c31b490ce1741046083304d3ce1ed30b59855cc2fe61fb10f9282e94ed1617b30ae98282c16b21f8f051290a9c3d06177d05cc9679e153a1e28b4f3c2ecc2a5609ab0b759da2c3f621eb30ae9859cc29c256e6bb73c7b642eb156e78478831b412c64dc729b387c7429fa15f104f68278c2eba08ad0f465739e2d6617f30fd882e943b3154e784009639c2b9d44e786249c29af1cf0b43055c5639e92621ee104f087a0c2d061781052c8286c2a361f1b0b0d8746c11360bdb0b9d87d1c120e27a6b5b3d8d9c3f6273679d8485acaa6cf1fcd0e8458d9e3f4a1f253b4582ecc2f661fb30f698574c17a608eb0f458742cd2cf092305d182de416861638b0b3c7d04dcce1e3125339219adccf0c6d05ff87ffc3ada08ed2333c2c84117a1d330619825aa94cf08f10eb082d84104e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa270f138249c2c4e15450ae29c09ae3ff08f10bc887e4410a2159705cb87e5c18ae15c504918551416864ac6bd7fc31b417fe74ff0f18993fcbd6e417f0f3682db42ede08bd05a89f75ae9ff081f050f905fac9ff1e3104919c3fc2ede14ef3edf94efae1ff0b5105a19c5fc2f465daf0fd857dfe18da16c904e48783c11ee17770e7b85bdc3c620b510aa2857142af252c73c7350dfebd6e0c7f2105853bc143e751f05a8878c43f61457fbb7a9c5fc14e21fb105189219ae2ff1fa53b45927d410c5417fbedf931fc117e175f0517855bc17de781f0aa2878c4124674fb3ef7855d4f8fe3ac919f585a32f8ff44fb0aa485544c0cd4c7fb83f87ebc3b9e0b5105a185514d64e421f0f1c82ae2e0ff1e31049198d9c18e216b30ed987b4c1866090b0b4585bac15d67d7705d19a59c168615c5059754efe18da531f0b72962fafb7f0c6d3cdf85b942c02175f0f77962dc3c6258bebcdfd219c16821f410660823042e825cbf295f99cfc12466367235f9539c165e1ed928af51afe16a21fb1281b85acc3a4a72bf8f698892aa57f0a2f05f787abc3db2715eae5fd62fc17de1eaf0491857147592168d2bba87de2b17f08f111ba9d47ced161fb10ea882d442be2096f2d2687cb412463ac90f4659cfe3f5e1dcf0aa2975dab67f1e3135b35acfe14da20230ab15ccfe10020a6d0efd82fec2ff61ffb0b0d8246c3a36171b0edd8301c2b76167b05c387a0c2d0627270f268adc475e17e3f853682c642e324b13052e82c72ac7f0bf90fff928fcd47e1d050fb35a8fe8d0e44e6a51fc7d346e0e69dea91fc7ffcf6ea461f2d8f9a97cf07e1f110e8287d9cc87f1f4d1b839e77af07f1fff2c6f8261c2b0e1d870f888586c12361d1b05b38239c2bce0be70f0b8745c158e0c170aed8301c2b3617db0add827ec2cb60adb0b3d9e77c3ece0b8d24ef9cc7cb4be0ae6bcefc5a143e9a69df903985dc293bf0801053687b54adbe17810aca87d543c2a095d041087462adbf1fff243387d04b9be171904429337ce63e1ee7057390b7e2a8a0b51281b5737e10027e9f05365337e3ffe08850f7388dd4ea3e0b5132eb5637e3ffe76af3f5787a0c2d061f1105738586c2bfa1603048182d9c11ce15e705f38785c3a2e0ac7060b8536c18f616e70ec687b64ecbe1f672d2f9797cb73e48670b8287d041182174104f39c57e1246515f8ae287de411b22f0904c55797e100217810aca9027aecbf15630b4287d34e2aa169304365697e94be531eb52fc7934d7dd4a5f8fff95a7cbb3e7eaf0f4185a0c2c36160304818536c18f616e72dcf85c14110a09e70f73878c4124615c53ef785c043f521f790b4587a2caf3f1ed30ae985acc2f66518aadcfc20042ac6171938aa875042d261f550f5a85eb2bb3f0801053687ffc130e1d870b0d8746c180e631f056d859ec182e501f3b4f85c64fd3f08a90ea082c74132a1f54bb4fc7ffce13d569f8400829b43ffe1ed50bc085654813e161b3f5798c7c2b0e1d87060b8246c3a36501f0add82b6c2cf61f550f0a825742e32709f8b829d4ec3c6209e6a04fc29b43daa09bb063d8261c3eaa08d50f41831743c9a1e14ad8fc20042f4216a10bc05cc7ec63e601ea98fddebcba3d631f8f2690c7e10da3bbd0fd65747e46ea768b2d8c9d47e2d661db30f69830cc2dd60aeb14ba5a47e3ffe1fe73757975baa23f172f040885384e04d7e1fb8b98293abc3f080f0ebb9c5cc2eed761f8f278257ce2e617cea30fc286c2a361f1b0b0d8746c1136098738c55887e95665d6ea10fc7c2c11161ed30ae982ecc3d667926aa0fc31b4127a0b3d04f65e07eed76163113e05a07e3ffe1fe725f79d6f2a03f17453ad35807e2ac61ed50ef887ab42d2217ad064c874b42d8a16930eac874a43bc16bef8f5687eb297df5eb725d75cfbebade1e2f046785764d4c57def8b6990034dbdf1ed30b598ea9aebdf161b04c3557be15121df1379e517be2bb253fcbcf7c2ffc2ffe1fff047f828e42c2d51ef85ff87ffc3d1e0a390a7357bbe17fe1fff0b63828e42ccd56efad269c3bacddf16b30ad9876cc3da61fd30619826ac2dd6094b05759f5dc12aa08630fd187f942ee609f336b7513be146276f50638563be39e66af50aec82862e1df0c4f05828213ac1df768b1b79961bafedf0c6d04b19f5bc2b061d8321059edbc2c7a516abdb7c5e8c11d60aeb0f69830cc2da61db31e0c50dbe3e7a5d6ebeb7d1ebcbadf556f27d75b5be18da096334d7827b2aadf0c6d0f8a858c443d276bb3a7d87f942fca09ed0aba8588cfcdf24290b46579be11e20c6d0fff936bcb0de2c190b59856ccea3a1ed30fe9828cc3e66152b04a5825543fca17e504f6855d42f5245bd05e0856241221586f863682e94ed160bb30f69873cc14960a1904aa85ea440554faf8b809debe2da641cd24868b8528f5f4db32559858c4ed756baf847082002975f0c6d0a9e85cf413d963af8efd90d4c2ff57daf8fd2831c2bb5f1db3061982baa9b5f0bb51e3382ed45c565bf504a58a35c5b8d69af84118737413c60a19060c8250c95d17eaf860382d1c76296eaf8fff87cf439cd76af85368558c3d0616830f7e85bf42c060c033957c784c82aa0b1cb157c5ffcc71e5f4f0b109cb3cc79e29c72ba994d4c1436151b0f8d85df42d06161b0e8d8226c2bfa14db0b9d822ec3bf61f4704838ec547e4e412f0bbf8769c3bae0b6f04d792acc3a0a1d3d0b2695c2c2b5662733b5d858bc2ba61fd104e082b043db22757050587f1411b1412f8478829b42ac61df1152287eb42f5a098d05e685a4c3c261525040185394163a20e50b7e87ca42a3216a90408980bc805e1d610fb085e9c2d4e4ab305da826ac46420a34b017c74149365402fa9e7874142c620c6d04b19cf3c12fa16bf05da85454196a0bc126fb8272ae79f76bb255954f3e3a0a4772b1e7c7a5c119e08273ce75773e2f661fb30ae982f4c3d161d0b0b1c855e2f39f1d050b2692acc939f09ab0ed585eac3da60bd3061985acc3f6608333b67dda2c783156cf8bc08798486da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d0ab194c7ced3ed2610af68540c2ca61e530bd68539419124b4ce930c558c3daa09fd221085a4c29ca16490bd66f1863ffe563f399f990fd4b42cf210af38745c3ece0c1705c68258c17fe1fff7b90b3c8416ce08e705f38785c158e0817060bb7885ab4215430f21bd90557427dd76bd087ec4ed1617b3063988dd42ba60c33045e874ac3bd6dba0ebd0c258c17fe16b33a8f87b4c117a152b0b75b6e86192a09e30b9687a33574309630ea8853d44e62168d0e9582cac759215d305e99dfac2f661eeb04b987ac490ce174118e08278c3e5a082505c4756878142f6a14c90b26834b431e4d318f8586c18f609870f4185a0c4e4e41555010726863aa2e3810f69823ac17461fa53ebb831c43dd61deb2433833042ba60c330e95831cc3d1a1f2d18e07da8618da096305ff87ffc1246162306118279c2e0a60a550108305c16a21d510f73b82843da60a6b047582fad41420c7311ba830cc3d4608bd0f8e877ac13c6f4a10be6825143e25f4a186368258c2ac60bff0fff9f5dc13c60863048985f34117a1f1d0f0987c4c3c4a1f450a7282b9c157615291510782861766a0a185448c70381431fff6390b1484182e092304f385c14c14aa020e790da8fc2e0aa720fb90c7ffc3ecea341351f859e54e430885762071c8618da09633eebb14842c460c237e9087b4c176609ab0b759da2c13da09e30fd8820542f9a5ba90f597f48618da096305ff85acc2c561fb13b459c5fc18e608bd0619832743bd623490efa7148732421fb10fd29da2c93ea0ba2cc90c5acc3b661ed3061985bac15d6be20d890c23c42be22b09063987b4c186608eb0ef5af886faee0ba2ef10c7ffc2fa2e5c15b10b8904110a6a3f41206d8863ffe56ef7920a8d04d47e09e73052858c540420c176610a70848d56c221158487b4c126616b3047582e8c3f4a95c0e110c2c342bea09f5040a85f35ec819c218aa18790dec82a420e610c7544e3558c2186368258c135616eb04f68590c13c5a42186368258c3ffebfc10f69826ac2dd6081b3ebba8084182e15430f21827b413c61dfd76e0680862ac61e4d04368f2843f59bfc18fff824cc2d660a6b0475bdf04ed1695c0fbe0c31b412c60bff0fff85ecc3f660c730ae982f4c18661d2b060d820ac3bd67d772ade82274117a0c9505aebb70413c61e430aba8305c111a1e4d059687eb3db831fff0ec985cb418a609c50fe29f8242dcd95c18590829c3cb831d397120bc9054682f9c184788258c186216316660a4b042c460c237f60b7b043a8a0b450af88278c18e60c330ef57fb063a8609437b2077b0611e20c6d04b1aab043da60bb30485826ac2dd615f10f1c827b4faee09e3055c87df4105a0c8b146387c4b55831fff049987c2c15721e3905909ac9b2583b4c17a6082d0dbe821f0b047582ae417461e393ebb8c6dc3a15ccc18478855445601f4c1f1a0bfd03698308f104b182ffc3d4a1d250ea282d142be20bb30bd9831cc3da615d30619829ac11d60c1b0ef582e8cab7a09e30ea1918941179ff41cda0add05be831ed3048585bac3c727d77055c8e7941745b741863687c2c11d616b9055c82e8c2f460a9d0f1c8754d52819b418ea18250d528285410f1c87b4c2ae61f0b0b14822e3c68315457ea068d063ffe1f67492085adbfa8316316d20b59043a8609437b20a15043da616b30b809219c3ba60a7105e987ecced15854186368258c2f96152b04d585bad3c81a94186368258c2a161d0b058585c2c2ba60bd30fe9830cc3a5609eb05d5828ad3c8309e304f6855d42e5a0c9504467d90618da376904b17590676121f0b582085ae43e1a170d05148f6642e01da41958487b4c3e1678e70f1c9219cd64df2418fff8205c3bde92418b829a8fbc4831fff0b3cbf10504831e310fb37f106d316ec41351f771063d0627270b417b1068d0e8a81059b85c5c14ee09c70adb825dc3d6e17b7055b87edc2d6e0b430ec68248dbd0208b70aa2b41042a62b041aa9385c03a08314e10478ade043e4a08a50ee282e8c11d614eb0f698574c176616730af885d44a6cdb781f6c085d456d02e3810f6985fcc11d60ba30bd29f5dc3dd615eb0ae987f4c3d160bf305bc8226416721d98f1c0c23c42da60bb30a9585c042be20a950f9687a33db030c6d54c087b4c2da6168b04d585bac3ef27d7705d1853ac2ba6088b0b5c828a413da0a690b806a60618da0bff0f85829ac11d616b90bd182e8c14527d77045e87bac11ba53a6ef40d24c43d06168375008586c180e0b47359f6da07d5021ed3047582e8cfaee1eeb04f58574c17a61e8b0ee9b2a03d50316d30b45b2a064d9a1700c540fd8044182493104c685c4549025f7f7e40a8005c901fc81847885d842f4e1e6705138789c124e09a70aa2878c416a278d72ad379207ea02f080d240c23c412c60b850bc287e14193e086f05779291c16a21e3135637c20686fecf010f7787ebc17de1dcf0aa2931fc16a20b432ebb9d47ce2fe49770fd873c063c6208f14a80822fc2ebe0a2f0ab787abc124615450ae2bf4042aa2e301367d9219c11821f790f4582a242ba617b30af878c06ef5e1701054a87ea4b97dfd01d68097dd43f621fa5207a9da2b5a0360670aa4a6004d9f5f50186368258c3cfa9000ca80c31b5720216e50be7829bc85be58bedc80c23c57c020b2f263f8248c2b8ae1010ea89219c11825dcf2fd978406c6ce5b3f0fd882304e57e16b2df00c2d4498fe0923387f98d9c8d7e08c12d9f7d8062ac61e830b4185df42bfaea010b0dbb004131a086d0fd685a4cd48dea018400829b429b60c7b13b887d5445e21641061085f743a320b950e6c82ba410f6089b046d7b006180e0b471f939acfcdbfe9000da00c31b414da09630ab1826ac2dd609ed04f185c7412262fc2cc00c2524ed16400d0bd98574c3d161701046087de320035f7f6000a8006e3fe16d6e000d7ffcf5fe77ff057757ffe193e0c7f0fdf905faefff08f104b19ebfc2f0a1f850f0f8567c18be4a472c93878c4124617a31ff082de2dbff08f10eb082d842ec2) (ReplayFast.packedGroup 6 0xbcb18b748544599619cb18f419acfc2d05acb1ac768c6eb996315050bffaa2c418ee58ed18dd8588461420861230f824fc157ed8b18bc682ed43e7a332ad458c200411e217ff611882a243e220abf6a98874843c42093f0b80a56442da61dd30f7087b4c17a6162f053985fcc3f6615d927939da2c2be2ca310ba2b88c42c360b7b0603875d5c662cb910f4185df5a6630c5905f49debbc66308010bff82634171a15b113d185efc3a120a7b050a82f34123608fb052085833aa6308010bffa00c4127e95910f70858bc2bb2ca3171188586c16f60c070ebabd8c4131a0b8d13d185efc14f6167b050a8246c3a3608fb04438761c3d060a41388e82433ec63781f040085ffd0062093f4ac887b842c5e15d96518b88c42c36cb91451885a0b9463e0d14fe8628c62ffe0c0705a38fc9d606209aef118c200418f6d390e118c5ffc2c421f11055f82a242ffe8031049f8cf1c1436151b0f8d8586c3a36089b04c387d1c120e1e830b418fc9cd67e09af0b1782764109a781f5818d507ce4ea5d132f71a80c62e02768b1a0c600c63f1a49cf25d796fd3bfa30b050afc67f463be2080105368292573a2161b051d874ec2e7608bb063d853ec3e0e098719c089dc429aa1e830b41853841482098d0bbe85f74136a8211062485c442f120bbb0bdd87eec10f6091b0e8d85c6c1136083b0ba387a1c2a7608db3fb8873a519a23d050a726e74610020a6d0ab187b543fb61e3b0edd82d1c198e1f110a70879041892178905ca857b42fba0a3d041e85a0c12a615870ec382e1c3c26091b0e8d85c6c13f608870fc38231c1676167b0e7d8251c2d76092d0a6a82635d9a282d10a728be9415260a630b6660b463cca1593063182f0c190a16ccf668c5df4884214e54668c2fe529a20c85054285b3329a317ff049c82dbc3bf228a71fb387fbc2fe61ff3066687b4c2ba60c7705d98ac243d661e2128c578346142a080105368558c2dc20a410b2082925b2a21e8304c38561c3b0e0b870f888586c12361d1b0b8d87f6c3c761dbb05bd8301c168e0cc70b1d823ec13f60b3b0b3d85aec172a1d75179885354189217890bee828f4107a1d4d04a98784d4aa2150d054987b0d022214e4d2a8c558c63f20c930a72a84457a21d951853687b551ca2161b0fbd87bec3e0e0987388e85a0c2fba09b505ca82eec1236177b0503875d4163a150d057e854b31ca30a6d0ab1876ec16f60b47066387c44172a1d75062485f74107a168304a98561c48e21e12c528c29b53722b4510f4185a0c2fba08092343877c42ac61ed504da82924172a1dbb0b0d87bec3bf6f590da28c200414da15630f6a8261c2b0e1d8705c38586c12361d1b0b8d87f6c3c761dbb0b1d827ec1676167b0ffd85b843c820a410b20853543e9a174d0f26820243e220a494108831242f1217ad051e820f4854e1d2d4088879941926a110cdc8c200517221e8365c8fce443b0d8b91dac8a4e43e7231d1b0b3db4e463c821f54c9c8c20042ac61ed50b70879043eaa0a7b0b3d8246c3a3609fb0bfda36461492f591d33085eb36b231e4d17c4823532b2308010ab185ffde6220c450522859143c8a1d270f2b857dc2a3e099f05f88593dc922f6910f26bdb842f028e91046a859ec3a361d870b41820442bfaaa90c748c30841001f691c64885a0c2bfa08010408aaa442f020a1b0b0d831ec4ee2409f04da88bc35523080105a08308416221d110fe082084813e1f2f0b0d827643c760a873fb8877e42dde1ea90ae28ed131923080104c3a7c442c360a1b10597924610020a6d0f6a87a0c130e15870ec38586c12361d1b050d8566c2fb615bb0b3d85e0418421fe1046a87d543ab21e4d04ae878533e230a6d0f6a8561d76221d86c788c261c2c3650a4db88c29b42ac6711d044982174190e15c30e8d8211b7623091b0e8d856ec2cf61f55062e878531623493161887cc463daac3110ac38246c2b3649317c8870c463d0616830a88a74437a230b4d0ea6a04433a2308010f6a85e041436151b0f8d8586c3a36089b04cd87d1c120e6b3f7c88c77c43fc1b9118400829b42a221781050d8786c8c3e161b048d8261c813e0bbb1e2e68446160a1539063c604462b0a09390efc6f84610020a6d0bff87b54186e1ded0ff687dfc57c208c904c38561c3b0e0b870f888586c12361d1b0b8d8286c3b7615bb0b3d87fec41821e4d410885e043c2a0c210faa6084610021f010f20ad383b823080105368558c3ffe16e90fdea80443c3a1d7d061b87fb4122e2be106308261c3b0e57530b0d8746c2e0a0a1b0bad82b6c5d6e1d190410b80462e220ae8d008e0044101287e0c008c20042ffe1fff0aeb8743c2cfe0a170464831845dee5ae30efd8586c1436733f05888fc030fc317ff0fffb53843b4e1dd705eb82c3c2e1e1e9f0e6f8585c18c21d490bff9a62c18ee1d05437085c14110a1fef05b78213553c1cde185a882d0d2bc2457f26bb9d69b2bc3154522bf940dc10620a311584ac4843da61e790f859e39b53c317ff054485c44135e15c50f188248c801aea810b8087b4c3f5216b30fbc87a2c2ba617b31680a3b86ed167bf4fb70c286c3e36161b044d831ec130e09076e2061b86aea61f1129a98b8b42d061df104008558c48322d790624854442c3614e5050d876ec180e32d90f4985e043db61e130f208226c1006097b5a70c2e543ea9d4e18400829b43ffe8f610ae4877242d020c1d0a738232418c21d190a6d8736c15b61edb0b0d8246c3a36089b0edd82d1c2b7617fb0ec3825ed4042168315b894d8b1ec31ff176b07dd863dd609eb0ae982f4c3a56082b0aba82a330ec308f171c087b4c11d60ba30fd29f5dc18e21eeb0ef59219c2ba60c33054a874ac18e61e8d0f96857c37ac31e316eb0c2d0c16a2c720f6b0c2d243ffe523f5e308588414c25b1f06308286c3c36151b0f8d82d9c11ce15e705f38785c3a2e0ac70fb38586c12361d1b044d822ec3bf61f0704c385a1c3e8e09070f4185a0c7e4ea021359f8305c15ce1d0505269407d8cc1a6618b49874b38cc3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc8905b385d9c2bce1e170b63854143ffeb9490573bdbc416921fff40648263531921e4d0fa6b0924182d98c98fff87f9d21920c170bf29babc7192d0c9bbd78ed5321931fff0aa687d9c3a42436ec064c7ffc6e0e086d0fd6b0d243ece084d053687ffd26928249060bace2540428a890f4185a0c3e8e16210b7e8746cf03e16072a0fbd1c4163a09d9050185b9b26931fff0ff387484d23dc3498fff822c5f292d54970a4858b43fce58ed042485dc4dd5e1621208e755263ffe0c175b2487f9c2fca6eaf15ba7e5263ffeb148dca4c7ffc2bb2aa490f24bb924131aa1490fb3ac5273c921fff65c4b852671968a88d0a4dda2c3b6216b104d8a99c4a83e5d12cf24c7634182dee49dd2487ffd4492d6490fb3ad9267196cf88eb24dda2c3f660bd30ee9876acc716541f64446e9263ffea249692487934182daa498fffb1e24182eac4904c6b49263ffea2490fa6b092344931fff5824709263ece8249ee78bf126c71608333bd7830cc2f56541ed624c2d2520921d8d0fffb73c43ece8849542487ffc3e0a0c8504f387b9c893a1fc961c49507b50931fff251fac12310931fff1c65ac1263fce6eaf4f44641262c421d8d6bc4b3e24c71616d30ee9820cc3da60bd30619b83c39f131fff0fb3928fd6f131df12c7675e263ffe1fe7340f8f4c44961c789d6c48263416921fff75c4a2a259711eb898fffa2e259713178d0ff362e263ffe084d6cc46ce26130e0b870b0d85c6c3ff6631ee1c4c26ac2f561ed30619873cc106626eb0bf46b6263ffe998937579507c3fce1e4d62c48588416928a88e2c4c2d243ffe8a893c0fb662671961f66ccc4c7ffdcd125ee3224e8279cfcba1ee70582b3a253d12179505a4980ad15123aeb52d887d9b3d131fff0ff382d24a7f9ce898fff879342a9a1fe70fb38b0649f5de6898fff8588535121e4d0aa687f9c3a421f66cd44c7ffc16928a8929fe87f9b1513a5a17944c77ec2ff61ffb0b0d8746c2e360c070b3d82e1db881bc8984649aebc3fe2c908f644d507c109a781ee644c5e9410c58c898e7987bcc3da61fd30b6982ecc2b660a710ea8a31c3f1131cf30f7987b4c3fa616d30ad996c6391130c6d0fd282e94ed16717f05d987ecc3da60bd30e79823ac3b561619050c87e8c133a4a5ce784c31b42da609ab3fce6dc26109afb093bd79e07d10e2170105d28d063f6130c6d04b185acc3b661ed30619826ac2dd60aeb3ebb8c99cab7a086304f18208c4c9183098426878c4f03e541f7a389dbd4c231ad098a9595e7c3a558d098ab187b543d0616830b49a64243a5ac27105a361426f03eb5f10a8a92ebc2aa999098ab1821b476421face484e1bc56412098d7084824143f1a99f0f084c23c57c121ef10b8bbf8262a0a30c6df04e78242a0ad008cf04c23c5bd621f111b7d85414688e30c717fd873c42de21f1f05e7821bc2c4230a11f538286c39e6161b0f69877ec17662230d904c31b412c697f170048541533e2d0096f5887c4560121e7d04be87b8c2d7e1e2f186382ed42bb2154d0fdf87cf42fca151514728292c2a961ed3061985b4c13e624b12f01828636013c9f17978740263d6e0a7779787802611e21ef1046b85f5c2e2e1f110e6b82ed42a0a30c70aa685b5c3e7a17e50a8a8d7632fe308f10636822c4120a99f10e9087c45fbe217910fc885f5c39ae087105da85acc2b661ed30fe9826ac12964baf10337f7c612c6f9f10f7185afc176a1f3d66f8c54556be21554faf8c7d2c1469b5f185258252c3da61fd30b6982ecc2b66a030fcf8fcbc5bd627e1f05e7667c6163e08d70a9fbcbc393e31eb76f5882f3c2bb21f110f8fa07c4163e086162d8607c7dde234471b7d941742c422ffaf778c55343e7a0c9f239e8e393ede31dfb0ffd8586c2e360b87675869bc6143675ef6cb861bc78b62468719e38286c2c361efb0efd8261d6ce21e82f978f1dc4130e0b870b0d85c6c14361ffb407887c45d9e220c0ee78de07ca83e531ef678c26341322deb162d882a2521e2082f0aeca56c43c42638b15848774c10661ed305e9830cc2fe61fb30bd59507dbb6208fd20e6643c63a42eeb0f078c23ac13d617ab66d8603c75ee2deb162d888304131af37173b86bdc62c4230a119e382edc3e2220c104c6ae5c3cee308b70aecb05c38ee31e830b41acdc4618e154d79b8a85c46141ab718f9e93e7516e315d93ade7cdc63be2acb0d9b8ff9c43e229d716f58b16c4116e0bb70aec85e35bae31f3d29fe675c62c42e5711060877ec2c360a1b19e382edc2f1a6892f2b8c2635e2e2d97119e382edd72e31f3d2276765c62a361f1b0e8d8226c3e8e09074e587c5c6116e15d960b88cf1c3c9aa171e7388286b82e30bb740b8c7cf4eb79fe71f9d885885cce233c7050d91a1d9ce3161b0f7d877ed6ce315630f6a877c51b21e6718426ba9c34ce309ab0ed587b4c17a616b30fd99da2c1761ea71da38abac4abddca71bc0f9507b14e315630f6a821b43f5a16930e968cf0584e3161b0f7d609c611e216d30ee987b4c17a616b30fd9939e398e356790af8631c6ffee08f0fa38ddebd10e1b47185368558dab62082f0f7e85bf4f03e541f3bd7a21c413b20aaf0f018280ce55d88718636b5ec4ed165b190b59856cc3b661ed30fe9830cc2dd61ef305759f5dc143255bd14848218c39ba8c20ebd8c31b417660c730f69830cc39e608eb0ef582864ab7a23093ebb8737471120862f9d8f7ac43e22c5b146d8b8ec6c7160833061985eadfb63084d2a0f9debbbb6308f12793857c42e8ad330e6d8d507c99798db18426bbac4105ed5b18aeca56c6f03e541f52d8d7b8cc625c5b18400ae4443e028a50dcd8c2ffc2ffe1fff0bbf87dfc11fe14ff0ed382e9c3bae0bd7058787a7c39be16170ea4adac5ad61deb18f70a2c433d631f8d3eb77bac6dabaaeb1bc0f92ebb9d630c0705a3a72c3ed6356cf04006dac62dc2f310eb58c5ffd79621f4f34c5831dc3a0a82b10bca85934fade162118f485b4c10661ed30619823ac2f561f11055f82ed48be582b18bffb7044127d) (ReplayFast.packedGroup 6 0x97990f0f85b7c3dbe1fdf04afaa664487e1e4d0baf9d47c46eaaa28cbccc258d17320983057185b8c13fe173f54cc890fc3c9a0c7f5b549747b1733f19949cc82c7c2a7e4faec9ccf26658b328d9904008567c2a2217110bc085cbc3dc21701393a82f3b1b334faf053eaa664487e1e4d0fdfadaa42e01c599850d87c6c2c36089b04c38241c57c2a9999bc0bf8a393330a5f0f7f93ebbe333e19960cc8297c3dfe8a98f0ccc2c7c2a7e8a98e0ccfda643e2208110f8f82a542c6217110b978e69c1352238afb4ce2a6414fafe291bc08301c2c0e161b0e8d877ec3e8ea0210fdfa64a4734e17110ad762a67993217a904e0b222418e216b30ed987b4c186616eb05759f5dcab7a08630611a30839933b4996444b52652931b4998aeca96c3a933fb091a0c65266f03e16317a38831c42f4a16b30f59856cc3b661ed30ae987f4c186616eb0eb987bcc15d62309060c8218c2c860928ff8cc2ffc2bfe0a370fcf8777c15fec889498c93ebc89de0c1f7c4482864183239a70b6c857642f4a0baf0a97a946411defb093905829c43da61f391d3a64c67223285190638829c43c620bff060f82ffcf03ef4711d5385b642bb209d96660854bc175e08ef528cc2314160a7bfac28cc31b42d661db33b7a9d4743da60c330fb985bac15d609690e6e956f322330c6d05ff826a42f5209c1227782ebced760c71060f8776413da15b37d8487f4c11de1ef305828c25c2a5e08c53dfd7e86617fe17950e90bb0642fb21dd9051c857fc146e168f0fcf8777c15fe152f05d787e355d62751d393a974754061ec19863682ffd1bd20ac90b6487b24112e09f70f878223c2d1e098f0ac78280411dafe290b1e8306439e61ef304f987b4c3fa60c330f9982ecc18160b6b0b75856cc39d6154b3b4587e3411e2156305ff87ffc14e20c715b348ea9c3c620a0f0af8878442dee15510e7b956f4bc3e2309148482314160a1fc3048987ff5dbd214e5045d8586c168e0cc73ada7b7a6138a0a250a6c823db1bd30c6d6354b2ba415ca16e50eab8787c2dbe1edf0bef87f7c2c02156d0fb6be0a42c7a1f8d04aa8292c2c96094b0aa587b4c2ba61fd3061982ecc3ee616eb0eb9856cc39d609f33b45829c418e2761f054c9f5dcab7a08635574830642c32097904ec825a355d31f39049472ba612c6e2e9057185b8c3c6e1f8d3fb778ba618da096378b4829f43dc617d70f7f879b416da17630a71bf8a42c7a1f8d5af8ad9a42d7e73ef054cafda43e2a73671d5385c0411e216d30ee9a09c43da60bd30bb5823ac3f66eba93b45857c4442e1f42dfb4c23c42ffe09550bf2a15a4754eed690b8085b4c13a61dd30be987b4c2ba60bd30fe9855cc39e608f30e9585aac3f660c2b05569da2c2be215750446829c42aa209232c77824a412d209d90b0c7b5a62c622c196ad4821c4174a154938bf87b4c11661cf35ad4833430ad316b30ad987b4c3fa616d30f7985c04734e08910ad77c5a611e286690bc887e443de21fd7049bbf8a42c7a1f8d043885acc3b661ed3061985bac15d6d668db34c2ed4fdf9d669948499bbcfaee171546108218b0cd3fc690b1e92ebc13561dab0bd587b4c17a60c330b5987ecc10661f8d1d53888646fc238415e447f1a611e209635354873c42de21f630e7187e351752e468da34c57648e79d4698f188248c16f1e4698bff85c042da609d30ee9820cc3da615d305e9830cc166616b3052587d2c115608eb0b5587ecc169617ab755482b54155af7a90bf287f947b32171511207dea618da17ff0fff82554c17a171505708a905d752169d0aa1830b42c69eba98bd18218c3e1a7daec5d4c58c43e2ab1a90bf287f95f352d5a90f69822cc2d661cf304758b06410e21fa505d28334410c6b5a98f9c85863ab5317ff0be5854ac15561575055683233f3530bb522688829c44820a4b0b1187b4c2f96152b1e0b6c6a618da21151e6a8c3541496094b0f6987f4c2b662c190fd282e9410c60a190b0c826759e11b6a98b699b7bd04e196a98b2690dbbcd530b117b5869aa63f1a5d6ee354c2ffc2bfe0a370fcf8777c15feaaa8f554c2ed478cdaaa9fb9487e355d6288a90f74a34a43da616b30ab98292c3e96775d05daab2a43b8260ef160c6b2a611e20c6d0b808774c10660bd3061987ecc169617ab3b4582b5418e20a710618b33048a7add291780622a7c15209c10ee09daece9f65e6ef054c2ffc2e0216d30f6985acc39e6161904ec82ebc754e80310448826fbee53a9290fc6a34a43da616b30ab9873cc3e96aeb10478831b4143215d905d2829c4583217010ee982f4c3f660b4b1d53a00c42be2ccc1056ab74a62a120909049487f943d3a1634c694c5b4c176609ab3b4592ebc17feb5f11e0c8c0f4ea3a09bf044882ebb32531cf32745a322352531f8d3c0f92ebc18321cf30f7987b4c3fa616d305d9856cced9dfe29863687ffdf052b5c9056485b243b8e17c7044b82a5c11ce08c943788203c2a0ada2904c687e355851da29f614a28a598520b36d514dda2c754ecc70c514f7ac43e22154d0bbb8283c3c1e15d905da854543e7a17e50ff48d5542ca9ec29e614ab0a73c120b36e614c74843e220a0f05da87cf4183209f30619854542a961554fc14c31b43ffe0ae50b7287b942e4e08a70eab85d5c3c3e16df05f3823250de2095f0a8287cf5df92f5c90b26b6f23df93098d6de4856dc3e22154d0eaf85d7c51ca0a4b04a587b4c3fa616eb0e758a5d3b79308f10e9087c4412aa1d5f05258592c12960bb50f698574c3fa60bb30b658232c2b66768b2441829c42be209090a84820d3eb9330c70adb6d72611e21fff6f64878042ac209f1056387b1c2f4e1e670464a1bc4154e91c90a82b47243f1a81c8e8e4cc31c138d91c984c6854150391a1c985da98e4b839345ef051360727bd620a270aecb75c3bd9309630fffa0b2415c616e30ab3878dc2a6e0b630e8b823250de2173f656482634bd6e15050f88856fc5c2a2b72e564f0b24120a1d210fc697adc3e2215bf05dab37c385939e0904bb60b263ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f050642963b413ce1ee70f048c26bac0b08490bb86581617fe22f74202857fc3bfe168f0fcf8777c15fe0b3f043087d345b4e31bb05ff82fe43e0a0c852c768307c11de266b1675821b4a83e162d04d5876acd17a1ed305e982d0c11d609eb0491876357c4184058569bc015d00a0bf91175963b3d00b435d043082c7c3e7efe08f802c7d343e7e150504c8a8013c00b16492676680163be258ed1a726001629ca14f905dc6ffe617fe17ff0fff85dfc11fe14ff0e7f8769c174e1dd705eb82c3c3d3e099f0e6f82b7c2cfe1617063b85d25f3f20b651c8082d1c3e8e161b0e8d8541418b6151b185087c44157eadf9049f879d46375adf98f9ebd7e4131a5f12fafcc5dc42f1a17ff16d3876d418ea173168fc82afbf3f317ff4f7c876d43cea0c75049f82afc3e7a150558fcc5e34e389d1f9a4e287fbb23f30a1b0b0d822ec2c4a14e4c0fcc7cf4e389fef9925885b4cd3ca6828cf7cee6c42c7a15057b7c85885e6e1f6f98bffb9be4127e086179b879be62ffe178d1c64ad9a46645faf98aec980f375f30a4b04a587b4c3fa609ab0b75873acfaee55bd04318c1d42a864c88d17cc5ffc3ffe08b10482bd3e416929cf98ea48585bd9f317ff0fff85b1c11920ba6fa7cdaebc11e2156305ff85ffc3ffed9790f00824042a0209f1056387b1c178e1d270f938569c3b4e17a70fd38299c3cce0967051c82b4c12eab5c90b1ea3de43a42fdd9055363de736f21e650632b9de58af20aa6f3bccde04180e243f0b0d879343bf678e52a0b66de72af2098d56bc8289ddaf2378106038586c1176171106248589c29ca6fed04939f974160a1e26f6bcf0724154dad799c64ad5e5f2f20aa6fabcc7b85cd51b5798400b166482619579e2bc82a9d4af3243f1bc0715e62c9a38c97cbced9a43e2216a6ecbcc5ffc3ffe86790bbf853fc3bae0b0f0f4f8737c2c2ee3b15b3c685e610020b470fa38586c3a360c7b0a8d8581c678e378113d18caec29a9b679842685ffcf03efdb12a0f8da9d10e18679840082ffc3ffecfb904eb8575c2a1e1d0f0b4f8237c29be1e7f04bf855fc3afe0b7f050b82b4c12ea0a39177b877ec17f617fb0ffd8586c12361d1b0b8d8286c180e15bb0b3d82e1dc0f216210e90878fcb5c61ee11bc0a01e42f021e4d058898a9bc0f3bfb9403ca7ac43c7d807999e38de05e511bfb984c69f5bc3c7e1e4d6e7882efb9f730801053682ffc3ffeaeb90e72857943bca0b570bfb8247c3a3e09df0aef82f7c107e0c3f0bf382b4c12ea0a3971d8b76e4131a9eb10aaf87935b9e21f5eeedced6e42abe1f8d6a9cad7c56cd21f1105af6d6e7a372163d47ec87d7c109a83095b849debcf03e09ef0b37a21c4160a15d904ec87f3d09720caee8dcc2d5418f6167b0b0d8746c168e17fb0ec3821b540421df146846bae610120bff0fffa22e419920c970efb87fdc191e0a8f0f478763c171e14e728f782b4c12eae3b1515c62ae63daa1efb0efd874b410d992b98f41a64242d05a2b9c1848213504921ef73c0f9887c121efdb12a0f8303d6e128871057b8576413b20b050fbb853dd097308c505128539411761ebb0b0d8226c100e631ec45cc2ffc3ffe933905c882a5c12ae1757041b830dc2c6e15370e9b85d9c15a60975051cbf8a42c7a084d3bd798e2cbade83095b849e07c29ae0a57042ba21c553320b050aec82764180e1d97409c85e5b26730bff0fffbd8e416ce08e70af382f9c3c2e09170a8b8745c162e0ad371d8bb2252a71d5398fc6abac32a731fff5b8487b9d3c72be390fffa0c24109a77af04f39e07c160a88710b6c8576413b2a999057385b9c180e8139846282894f649be398fffa9aa43fcd9e398fff876d414ea570d551c87f9bec730bff651c876d445ee570d04ba874842bfe0a370b4787e7c3bbe0aff551cc7e350a11ca3985ffbdf6472020ad305a387d1c2bfe0a370b4787e7c3bbe0aff0b0d8746c18f6151b7c1c8263528721e4d4124821fb28730bff059f874843e7a789d17b47e0e617fee839059f874852d51e83984008cf1d5fb2e039046a8535418420a150bc0780e617fe163d04269debcc716781f443885c4413b20baed7ecc2ffc10fe8fd98526a0923efb3fa194bec8213577b197d98ab182ffc111e168f0ac7b0f64101dbbd9db2cbcf6413060937052f87f7c3dfefc48f9ecc558c17feb5d9046b87f5c146ec3d9851cbd965fbb30abd54cc8301c140e243f0f888586c12361e4d64ac6d76617fe8ad9576ca67643dbe16ff0e9f98e2decb2163d636c6676617fee1d97b2c8777cc7160833061985ead3cb2fe58f0ecc58f503b2243f5f6c6076612be96d931c56fb6617fe37810eefb1b64c715aed985ff8767c3f3e0b1f051c890fd533196d9e36c854fc2e7e77aee36cf6b65fcb186d98be2830c42c220b88ed6cc28e4487ea999053e827fcef5d8ad985ffa0b6414fa1d9f0f6f85bfc13fe8d5931c560b6618da0bff6c6c82b9413ca1e1f0b6f8777c12bef6590f26858f42ebe221d11ba82a247f021fcd0ea887bd3b1b308f104b18558c17fe638b04e9820cc2ba60c330f4585eadbab217850fc287e7c163e0a397b2c85d343c9aa999055e8301c140e1e076a348586c1236171b0577874ec3bf61f5b049d8291c18761511052485c44189217890e7485eb4f1ca396105828578c11468110eeacc2ffd6ab20b3f0a9f85cfd1ab3f6590b1e9debb6ab315630f26a7965fcb20a3954ccbd964180e0a070f8882af42c36091b64acc77ec130e1687052485c442f5a39610af185a4c2a060a82ff2cc2ffc2bfe0aff3bd76796617fe163d2f5bbd96415fe541efb2cc28e598b1b65985ffb11642c7afa59051c857fc146eea58fd2cc2ffda8b25eb76e2cba9663f3e1ddf057fb29c314b3c2590bc0820042ff61d1b0b3d8790429a9c259840085fec3a36167b1db87716798b20a5f0fef87bfd94e1cc59ff14874fd7c22c59919e37516617fe1fd7051b824ddfc51c4598478bfc641472c0590bc887e443de208d70beb87f5c126e087154cc890fc3c9a751f0b6b7016611e2) (ReplayFast.packedGroup 6 0x9d658fffa65943c2ef564e6b2c7ffd45f21ce6fab2c2d256acbfe655fe295c332acba2f929867959617fe17ff0fff85bfc3efe9965048b765962ffed064ccb2c232412eafe64d4b2c5c65994a0b18c4b2c7ffc110a17050f73bdc9413cde1658bff87ffc2efe09750f0b7f99618da096305ff85ffc3ffea0650a76829f42cfa1e7d04be8219c106e0c8f04ef82bfc3dfe177f0f0b828e415a6a8650b2687c442d7e0bb54a32822142e0a176f040f878c4124615157a32b0e94e9f617e50abaab4242d19f46598f49655c16a27ed8ca32d8ebc2a2a14e10408a1196196a0a490b6585eb43da60bcd7af86a19745f208cee432c2ffc2ffe1dff0569873fba0cba2f90fa764196538e2bb716f4681962c9ac065cbd29fdbc12425f530b1e97adb3f4b16d3041987b4c186608eb0bd592accc5d1d7a58f888583b2f4b7d6f292b9f5bcef5e31e8c3d2c5eb43dfa1d2cddd2c29b42ac614db0f8385c64fc7e0a5d0b038746c3e8ed2610f7e879644111c3a5daf8a8723074b0bff0fff857fc14ce1667051b858dc2d1e1e8f0fcf8777c2afe0aff0a8ba29142dd2698b0f3bb5294131ae1a505fca2695f14a2f68c4d2c2ffc167e1e4d5f92821fb234b0c890a72786963a0ab4a54f529f5bc63d20833332bbf9633d4b0bff059f8793410fe92a50b1eada96149282a50b0d8286d914a17ad0400822242a220c490bc0859042e3223970e6d85394123609fb552264a9642ea23753a8f9da2d794982a58efdbd2942f59bca5847882a242be2eca58ea89ac643f61cca58f9485ca46cadf4a586249e393694b0bff48a27529617feb0a5059f82ffc2c9a1f115c527e29617fed8a4dc52eff14137dd8a5844285c1411def725060f722962ff61d1b056d8b7a3614b17950630890fd1e4aa0a598248586c1436cf2510606fc9617fe08850b82823bd7ac20c1ee792e296410018f2585de8c13bee4b164d328692acc13561dab0bd587b4c17a60c330b5987ecc106631e928c56ac9610020a6d6312833242b920bc905e38325c3bee1ff706478763c171e0c810b408307416eea2f90b9b87c14190a09850f7b82bdd324a0c0f0f9e87c4448a6160eec92ffbe4615599258ab187b5410c21f1105248e1243f5a1dfb05fd85fec2c36091b0e8d8311c168e0cc70acd85f6c2cf61fe10eac87bf43c260b950651823543a060952e312c7c45b04a1ecf041385b3c119e1e970527875dc3c9e1d4f1863b0515444aa5794378688962a9e164d5fe26089614da0bff0fffb7f14123a151d04c18259c126e158f052f87f7c3dfe1dff058b87c443b7ee8255c12c7b3db04ba2f96a22b2213d04b08015122855dc109abfc50f9f831843f7a24190b0d8286c14928a590fd66ff163a0aadc4efe2c2ffc3ffec1c505b38239c29ce15e705f385f9c3c2e15170e8b82b1d238a8dc5043687eb464f61ead04248205dbb8a1fe70bc6a0f149fda17712732858f46e0d83c58fff87d9c3a0a9dc4eee2c5e55b8219dc58fff87f9d5b8b7d6f292b940331b8b1fff0efd85fec3ff6161b0e8d85c6c14360c07056d82e1c67121e833f1f858849fda5b1f0fb387f9c3a0a9eb0c8e2c7ffc39cea2f969227071614921fad0efd82fec2ff608070b0d8246c3a36089b050d8301c2b360adb0b3d87aed718af4c55662a491545f21d0505bb8209c2d9e08cf0f4b8293c3aee1e4f0f88a01e43a9e154f0b269fdbc2c4231e92b2b93993598b8cc50f88a0513198b2d7b60a27d31639ca1f2705ab85fdc123e09df041f87c45cc8a0b5edc62c200414daa24563a2873942bca1de50f9382d5c2fee091f04ef820fc3b6e1f110e828312416be14e54ba285d54466e155f0b8c859342c7a500ccba2c588418c29eb10aaf71d1610020a6d05ffa7514199215c90ee482f1c192e1df70ffb8323c3d1e1d8f0b9b9654c12321fbd0e82858853d620c0ecea2c29b417fe1f1114e398ebc2bfe0a67051b85a3c3f3e1ddf057f826fc3cee7acf119b824642e321ddd0b1e82c74177a0b3f0b2693993228b162106309f5bc167dc145e44287cdb028b0cc90efb87fdc191e160f05bba8be42a0a173721ae821842c42d8b1060779916129ea2f90a82876dc86ba08610aafa6916176aea458bc6a07e3548b15630f6a88d93148b0bff0567a4915a48bc04564426491617fea2f90567689163f42435ce122c2184409182458bfd8746c2cf61f1105afa31142abe08610baa631163e7a0bb50bc692713a88b156305ff87ffd808a081306098759c3a6e158f0eff82c5dc60a0ad314cd826342a9a0a7f0bf2854143e7a2434e022daebc17fe1fff5bc282d9415a61637042f855fc2a2e7ded18dd6de1617fe1fff41c2ba6143b0a1d270f2b8555c2bee151f05cf8217c3bced3851b7d8c31c140a0c6ee9c2c26343e9a154d0b8fa1614153d83858fff8569c13ae15d70a8785a7c11be1e7f050b8bbddb30a098d0fa6855343c7e0bbf42c2c5f942a0ab9858f9e8add3b30b4f3d05fc8b5ebd30b0bff0fffbe21416ce176704738579c17ce1e170a8b8745c158ee3057f1485e542c7ab2850aa6b2a142f1a15053bd7892c54d0aaa8528ce69a162da2162d0436877ec2c360b7b0eba8578460b5aa85ac7690473950b178d724262a163daa2bc705f06ca163ffe0c170bf2856342a0adb05686460a16bf3a16d30ee9820cc3da60bd30619823ac13d617ab265e6d2162cb61d1b0bfd9afbbc90b1fff0573857642a0a75bcfc42c7fc413229884ec42fb5e556e198858a82bcdc3d10b36fb0a828bfeb910b0bff0fff82cdc3cee087704db876dc2aee15b704bb87adc2e2e0a770ae387c5c3ece09c70569b8c1412ea17957f14858f5160a16210bc685415d60af304ed82c31b575f20962f582ce3256cd2f5790bdb62c162f1a519cf982e2dc4116db3058fff87d2411921f66f182c558c17fe1fff4682879dc2aee0bb70fb382b4c14eafdd943786341617fe1fff4b0282d9c11ce15e705f38785c2a2e1d17058b82b1c3fce0ad3053a87d35fc5238cb54cc858f4180e161b0a828316c3bf6086d0fd682cb5ac0a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed92e30a1e53e36b09630f8894d4cc75ebfe50b538289c176aa2b5795a8ce242d7a0c07050385c446f6e161b048d8589cb90214db0b4387b642efa14fd048c82a0c2d5215fd0a8185d643b263876f95ac7a0c2d06177d0afe8545508c9a2b58b10935342d0615fd19958545495662121065a6b2d7b04a0826e65af02d5b04a08cf0ebb85d3c2c9e09977c5a692d66df630c70f028213bf16be0b54c5a82fe56f1198b58f888c6ec61420a1b0b0d877ec130e39310ef8b8013c16bc145505ac741540c9c0b58400831b42dd2d235056485b243d9209c9054b857dc2a1e098f34c582cdc2c9a1d050f888283d126a163d19c4876f49a9a0c0704838586c113608bb04c387c6c2e2214e10408823ddaa6a08850b82873dc2dee15c57a9a904c42eedf5358f6c855146a29d535dff28dedc63fe17770bbe831243db20a830a72857f4128a17591bb887663126bdeb10bbb8538410228635044285c1439ee16f70aa28545412461e310bbc85a2c3d16158b0f698574c18665ce70fe587cac16a23c16c31ad4d4caea616830bbe857f4eca617f30f698302c2e2276e7047b748d62f1afc35461a8555c6c76a3d504db7f0d62bae1e7f177b98ebc17f216856032821db186b1ff12b459a62d706a163d26a6be0d4a33aa3d504bb7e0d747aa0a76dc1af7ac557aa0bf9044285c1532ca0977053b822dc2d6e0ab70aa287c442f6e0bb504b185454124649c5121492acca5ee09ab0ed582eac3da60bd30fe9823ac13d60c2b3ebb855d41746088d04a19df8b57ab535331d787c44aea616830bbe857f587aaa3d58e82bf99387ab0977053b822dc2f6e0bb50a8aaac55b3aa2e2d5dd28586c168e0a490bd6858b4189214e504a29c8543a72af54eceac23c414da09630ab185884538e1f21050d8786c2a361f1b0b0d8246c3a36089b0a6d822ec3e0e1f5b0b4387d1c120ed2611f93857b42e3a0a5d065b8540c2a321ed90ec98794c2d520ae90544877c429caf51504a2874e41022c4d52e3082c94d23a4ab304d5876ac3da60bd30459829cc2ae617f305f587ecc13d615f110cb8278b89ab162557aa85884538e1e1b048d824ec2d0e08110b8885e24fee20cb70afc85aa411b20c0b050587b4c2ba60a4b0ad592acc2aa9af55b87b946739eab0a6d05ff85ffc3ffeeb550b0e8319c2dfe1f7f048b82b4c12eaddc572b2874fbd6ab080105ff85ffc3ffe6baf6eaa8760417ae16370bb382b4c12eaddc551b28535bbaab17ff66aaa8d942efea064e6aac5ffc3ffec9550b8782b7c2c2edb6505b28e404168e1f470b0d8746c29b6151b0b03a419392ab0bff0fffb595416ca3901056982d1c3e8e1e8f05ef82bfc2a2e0b3f0b0d8746d694a14db0a8d8581d1e4a2de8eb2ac2ffc3ffec65505efa03938cab1fff7172b5d951ecaaa55117bba95614ea1fe6d52ac29b42ac61fff6ee28303c2a7e1fe77db2823243e220a3f6ff298ebca6a6bfe50417bf4543cdeab1505baae6543c6216310618857bc9e4ebb9526a68a71caea6168349b28286c3c361f1b0bbe8586c1236089b045d87c1c2d0e090769308fc9c2bda171d05578540c3db21e530a728251456121ed30ab985fcc3c520c58c3cac5b74482a1fa2ddcac29b42ac62e2d1060be654aea616832a52a4d942efabba50e6d85c442c36091b0557829242c7608870f6c85eb45612d261388e85fd4145a1ed3052e829e43c260945584a7e6562c7a4faedccaf82545c5a08110a70883052d2a163d19c4876f42d7a37b706038281c2e2254110b0d8246c2efa14db0b4382a0c123215fd0a8185aa43b267290cb4ac558caea616830bbe857f5774a161b050d87f6c3c760c07054382d1c65b20a490b888736c2f5a0aaf3fb88246c2fea0a2d05fa87b642c7608872832821e414f21e136930831242f12153904a28764c2e3adfd1139885aa5612a1ed3063598e9c553eb400d84ac55cc2fe65529062c7825618da162126a68a71cf03e74fb2ba98286c2aea161b045d87c1da4c2171d04f68588c192a7ed90b46854ac3a561ed30ae985acc2f66a030d58afcc549a9a9f652ba97cc5641821ecd0a7d82bec2c36171b060385b6c65b1fd158e9c85515002a15ef7ce0bd4542c7add61730a7d45614da15632ba985a0d26cabe1514e38286c3c361f1b0b0d8246c1136173b045d87c1c2d0e090769308fc9c2bda15030f29877c441ca14e4df0acb8b5774a17110b0d87f6c3c760a87049c9fdc42f1216250f7c7985618da77af7d84aab95502a14e17a0abfb042c46717f04f687ec411fa0a290aa885c04152adc150f6985fcc11d6cc89062c7705611e20bb30be5854ac2be2157559b27d056759296e5047587b4c176617cb3b45855d43f62168d054685544192a70aad40add3ec754e0c710438855d59982717f054abfb047592168cc00ac78c41246bbe4dff2df4c5bd61dfe5844285c143cde15ef0f188248d77ca082f6f58858f4beea70ff6f72a5b9493ea518addf2f7d942a8a8de53ef79d3ec2aeabde50aa885c05c7020a950f6985a342d661d2b15959462b7bcbc52104388250c3a8616b30f69a15031bcb0c6d05ffb7b950bca7dd762909819c3a867ba6c2f2c2ffc2aa2486771c0823043da616b30535a1d843a861739045e85de43d16158b0ae9830cc3f961f2b26d377b96beea3ac94b72823ac3da617cb0aba85a34152a4866cb72c23c4ab7a1fa30ef5bdd843f4a0c330f9687ec418e67bf2d572c26ac3b561ed305e9823ac13d63267118478b9610020a6d0fff857943bca1d1f0a6f8277c17da17e70aaf825d411921fbd68dc831843eaa1e4d053d859ec3ebe091b0e8d8221c157617fb0ec387a0d41ca08850b82859bd7ac209eed072dd49da4c1c0e58fdeb46e301cb1517046488bdd0749df658aa2b37833ecb29c7050d8586c3df6b670c7b2c7ffc142e87650f1f75d9617fe1fff042f8779c2e3e8765917bb7713f6cb08c9117b95a2bb6cb0bff0bff87ffc11fe1617049f879d50561b3658f96830c4191993658fa39994cc149a36585ff87ffd3aca0aff0a8b823256ac9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e2db5d782ffc3ffee64d50a6bd33416ce176704738539c2bce1de705f38285c3c2e15170e8b82c5c158eddc50ff3bb335b99a9ecd27f6b70b5785b163d28ce770b610021fff43e6a00b4130e1d870b0d8746c180e165b056d8d2641632171904f38d95c2e5209410e9487b9c3ee20ae70bfc855142a9a0c170544877c4a5ee6b74c016c7a0c2d06afcd0b0d822ec3bf6bba4d7e6c301d9d627e3f0e6d82b6c12361d1b46e28221c1576d260c3e6c29b42bdac1cd0b0d8301c150e0b4779e6a37156b99f3cd84008561c3b0e091b0e8d8216c2cb60adb058c85c6411521f290bc0828842ee215710ef88bf636b9b15630f6a87a0c2d067eaf495c9f8fc15fa3f270a818553439b60adb0b298794c12361d1b0bd6827ec157691a50e967073614da14db04c385c6414ba1e82cf66c29b42ac60a1b0f0d8546c3e36161b048d8746c113608bb0efd87c1c130e16870fa38241c6712461f537887a0c2d063f276930857b42a0616530f2985eb429ca0c89153a773363ffea0b50fb37b3363ffe0bf90b42a81943ecdf4cd85368558c17fe854d0a8e8260c3f06084306218204c12ce09370e9b8563c14be1fdf0f7f8778c3bfeb54d6ba687cfc18c21fbd0fa6879342aee0a7f0e82ada94110a17050e77af5842c3dd74dd05a855dc2d0a1fa10aa6829fc2fcab6a50b1ea2d342c361dfb1cb09505b169bed4d0602878142c3e1cef56a687b442e5208790b1d8246c14b617890ab87b537b60a2034d6a6c200414361e3b1b6c85e036a9be38d0abba82d43e7e0c610fdea82930a9b83a56ee2a8234154e080f058f8235c2e7e095f0a6b878fc181e698b4a2682edb429b17ff0fff853fc39fe1da70eeb82f5c161e170f0f4f8737c2cfe161734c5a513418ede64d8bff87ffc16ca3901643282d1c3e8e161b0e8d8536c2a361607712682f5c2e1e90650b0b7893617fe1fff0569857fc14ce0a370b1b85a3c3d1e1f9f0eef855fc2a2e698b0f3ba51363a0add54f226c200417fe1fff04c6aa635871ab04d05c087f1c3d1e0b8f0a7382b4d4719b04d85ff87ffddf1a1dff0b33858dc17be157f0a8b9a62c109a1e76f7c6c200414da0ad375c6857943bca0ca70fab8747c29be0c3f5dc6b03942abdbb8dcdc687e343b6d9b8d8b42b1dd3d71b6baf0ffface34162eddc565c46ce37471ae38d0426855dbc71b1685512268e37411a888ce1c6c2ffc2ffe1fff047f873fc3b4e0ba70eeb82f5c161e170f0f4f8737c15be167f0b0b9a62c18eee98d1c80a85e547aa093ef4c6c7e35b6c9a98d8bffbf235a31ad96558c6effe43e9dd18d8fffa3a3415a69e8d065387d5c3a3e14df6b4685f9b3d1b1fff6c128739c184ec28cc746c2ffc3bfe0bdf452275a3610020a6d6146873942bca1de50f9382d5c2fee091f04ef820fc129ea2f90edb883058eea0bf90f82a091413ddc28dec1287b3db119fc8d840082ffc2ffe1fff05c087f1c2d2e0bf70e8785c3c3d1e14e70569a92378eea0bf90532879943be2ab24ec46e6c35b04a0997525a821343e6d888deee2a3d9429ae0c0f34c582134176da08d84788258c2f2aba0d0ec282e142f0a1f8504228549c2cae095704fb877dc3c3e169f0acf8317d361a698b7586859343d6d9b0dec128293bd61b16e934c595a2c3d6e1d050f8887c7d021a535331d7aff94179e1df1558abd434aea616830bbe857f42e22511efa86c58f467121dbd26a68dedc180e171116bc950442c3614e10408831241492177d0a6d8f8b415060919390a857f42d521d393dc860436110a17050577a92042a2a1e310491b51a416ea168b0f459fb643da615d318f48292c2b564ab35b346e83618dab5f5057285b943dca09e50f7685c9c3aae17570ffb8547c11be16df0bef858043edaf5f50b749cddc3a0a164d0f888757c176a97f5044285c1414de1eef5ffa820c43b8a0949049187cb566ca0b2b0b9587cac17a61fd30619825cc29e6158b436c859a43ef1bff58f188248c2d1a152b0e9587b4c2ba616b30bd9a3b847f0197f5a9a998ebd7fca17cf49fa95d4c2d06177d0afea2fd43faa0bcd2a0b62fd63e961ed30b6582044196993f584b1858f43b7a4d4d0b2a8dedc14965411040887b4c29fa26770b759df8bebebd8250f276d7d611e2b0f50e8082e443f220c51064b8795c13ae17d70f1bbc3d42dd2698b0b8b859343a0a1f110e6b926cc2c42e8f5171694d4cc75ebfe50acb853843be215630bc485c4414920c490a888b5e4172e17ad0a7287b64128a6a95390a8264c3a727b650b948784c3b261515647a8315dd9ea163d0ede9504411fa14fd7b209f9bbd9eb15632ba9890642d0662af0bbe8586c2bfa0a530f1d8301d612adfd10f6985aa4633eb400f47ac5c1418aec8f58a8a8248cfcddf0f5ec1287a5b61eb08010536b59d4199215c90ee482f1c17ee1d0f06478763c2fda0c1d0bc6b25d416eea2f97dba85cdb2eeb15630f6a85a4c13f9c7758544877c50449fb75d9ba82e1c2e361ffb106085534121e15050f9ea65d366eb0aa30a8287cf54aea0c7d0f4185a0cd73a16030ab19debc71925f5d7d7c87ddc3dfa1e13103182d1b2aeb9fa512589bfb34aeb0b070e8d85fec4182154d0487a65d62fcadb051472b5e9392ebb6750b4287e84123214db0e6d82b6c2c36091b0e8d827ec2ff61d871060855343e221df105248b293eceba0e50f416d9d7416a1736eb3ac23c5996a09010eb082d842ec21f610f638749c2b4e17a70f33ab2d42dd2698b2b4598ddc2c9a1d0578da822142e0a1e270493ba1d49a9a29c76f588286c2a361f1b0b0d8746c113609870fa38241c3d0616830bbe857f47e4e6dfef43ae4ed5bd620a270f8885a9d976a1d8705c38746c2e360adb0e7d87fec418217110b13857143db208010f66854543c62092305ba890a42d1a1575478887f2c2c8215d30e8c8282c2d520b58e5dac7a0c2d06177d0afe85c44dbfd93b58b1e8ce243e2209070b538226c176a1f1b0b888589c10020c6d0a8a8e324124637195572854442caa172d0bc087f943dc209ed051382ff410d2) (ReplayFast.packedGroup 6 0x16db19c482c65e23a1718fbaec7ffc2c424fed0ed08286c2a36161b0e8d87e6c18b61efb0efd87d1c16e20bd141aea47e413ce0c0550e49271414963d55255960d762ac6aa4505628f70417599d5d8fff859c512ba570d053a87f9c189aef9d1be48739c9fda0a1b0b0d822ec3df61dfb0ef887e24109289ed0a7262577b1da37c90fec8541582ba0a1b0b0dbdfb382bb1fff1d7587f9c189a17e55cc26797670e60a1af72ec2ffd0bda15ff0533828dc2d1e1f9f0eef855fc15fec59d043fa767520ba37c90bec877642a0a152f05d7bc175b8ba1621043082cfc189a17e50f9ead1a5f5f21d54ee2eca7642fa2cc5d39c28286b98bb080105ff82cc42e6208490bc08307c3f5a1d8d0ae28248c2ff6b6810e8d82d0c2cb608ef442ec7b443ee1f05dab8688bdc189aaf9cc82ec2ffdddda570d0b3a88bdc189a17e567ce82b3ddf3b150557cec7cf5c3d9cf9d8fd0877c5ad3ac79cdbcec2004163217190510825042f01c79d85ff82a249cca163d2559826ac3b561ed305e9858ac3f662aa1190e823bd7b3a1e5b0b8d85b6ca0ca1718decec5dc410925038cecec2ffc3cee92450e82829342dd208396eaa7567617fe1fff0b1ba17b42ecdc59d85ffa3c750bda15ff0533828dc2d1e1f9f0eef82bfd7d3a1e774922874142dd2083967aabbbb42c9a22f6df4efd27410721fa134c5876d4ae1a22f70ef8b9a75ad3b0a1b0b0d89163cd3be9ed0ab18316c14b6165b0f2d8586c12361d1b0b8d82d1c3e760abb0bfd85b6c15120a4905d6828b43c2615250a72ab2742c7a178d3bd26b27616321719283290d53e93b0bff056785415b13a0c5b0b2d8586c3a3617fb404e90c7bb13b0801784e8c2843ee2177104e889cebe13b0a1b0a8d8586c3a361dfb0fa3b7c75013b1db52b86ba91445eddf1d85ff9afbd404209bf4d2282cfb1e3b156305ff87ffc16ce08e70af382f9c3c2e15170e8b82b1d863a8d1d6e0e830e46712eeed048382c0c2e06089b304487c6dfc39c31d8fff87d9d9aca1d050b74830e59eaaeeed0b26ba9531a3bfc1d061ca047418b60a5b0f2d8586c1236171b050d8566c2db64fed0b8c99e2410021ed548f67c47614da79b922dc82eb4163a97750fee8320b023bbe1d7f0ed3fb5d3d9be1d850d8546c3e36161b0e8d8226c133614db0b9d822ec3e8e09070ef887b55743a1da10ef06e87614da15630fb885dc42e3215d10fc48212429ca4dc50f628784c16520b1d04018fb5bf83b15630fffb707639ce15056ff6b63b52fda0bd90fec8578c2dce0ae7500eb60741436161b0efd826b43f59d81d8fffb20743fce3aeb74f672076dd5eb46974f685884e4ea901d8bc6bebe4beb9a01d862d8596c2c361d1b19e094263bfdb1fff0eda95c3414ea1fe73757ac7e3efdb099b062da2a143ee197ed8ab187ffdb1da16d90fec82b9ddbda0a2d0f0982d1c3e8e161b0e8d8316c3bf6151b74f687eb42c423aeb0f5687f9c102e178d375794173dbdb086d0efd82fec2ff6161b048d8746c1436159b0b2da2a15d3d985ed851c825d5ddd9b9edaf779554dddd999ed8fc6b3d53d3db2c1704006a7b62ffe555305d3627b7548a0bacf8f6c54543e5a09310f46647b62c820be0f0f6f6c150509a1ed8aa68a79383db0bff0bff87ffc2dfe1f7f04ba8245bdddb0a6d0ab182ffc2ffe1fff6c76828742c3a1e1d053e8284c2c261fa7063387f5c186e088f0ecf87b7c2dfe09ff0fbf8245c15a608c915f08261c2c360a1b62768333d45f216771850ba2143e22098d0fa6924c42a0a1d3f0f9eb621389db698b6ee2859dd416a1d3eec76c5ffc3ffed76d0472bb3e539f20bff0fff82325660a0b6704738579c17ce17e70a8b8745c162e0ac766b2b77143fce164d0e82a7593aedbe44d5fd6ae1b580daf06d743682b4d7adacb6d05fb8747db04a164ee5b6c7ffd26dac36d0fabbb5b42fcd936d8fff85a5ddada14e6e1b6f6095238a099776b66f5b63a1e14df6c1285d3bdadb08015d36a55b41702a08d703687d354919956d8400829b5ccda1ce50af2877943e4e0b570bfb8247c13be083f04a7b09142abede6d63ba855343ebe15050f9e8e3242fcad0c8ef36c2fe43e0a0c8504f7859bc3e7a95756c92832bc11220b5ef336e8235b04a9b0d525a87d35c0d9ba6d8478b61b5828aa865517c8793c149e16cf0ebb8209c3d2e094f5046b81b50de2163d1bc08301c2c0e1d050b0d8746c3bf61f47501082d3c151277af3a8f88dd42be2768b76526e1b7b2cab06cec36c2ddd45f21736f436c2004130215816c128309be0db0bff48366c1b62ffe170f58c6641b63d1e8e8cf036c303db04a154ee036c29b4123a151d5c126feb610020a6d05ff85ffc3ffe16e94716873942bca1de50e8e87c9c194e0b570fab85fdc123e1d1f0a6f82b7c13be0bdf041f830fc15021e8105f6820742fce0ad37716a78b43f42c2450aafb2ab42c7afaad72d6827bc180a38c94f56a8913cb5b1df10f6aa3ab42a5208c51e468586c2bb6a2450b1285c441492154d0a728326419761ebb048d8226c2fb609fb0403a1e943ab19ead8f888553416be38e50faf63ab63daa1fe10acd8766c1236171b065d82fec2bf6388cfd56c59bc3c0a0a8951228f18c2a9a1f5ee556f1dd42a9a08cd0faf85f95815a166f0f0282d0d015a84ad0ac38761c170e091b0e8d85c6c16b609fb056d85aec3ff61719055482784711984ad8f4185a0d765a177d0afe82c642e3216a90be4b42b412b21fcee856c5514a5ee221555728c1db815ba72d4056e3cb4130e1d870b0d8746c2eb60adb700882c631e5b16835d9682c6440c6175b0e6c82ba34e5bd12d0f4185a0de65abb2d8e6d82b6c12361d1b044382aec2ff6f674f996c2c642e3215690a94adc456a5a31dd0b98858942c361f110f1d82a1cfee20a490f7c8da944fadb52d866282b45525a14e5065d82aec12361d1b0b1d8596c3f721cf90ab86a4b615f208f90ab887ee4cc260a5ae896c7b542b0e1d87048d8746c2b360adb0b8c854a5f2219e2dca26876dbdc5b0bf90b42b3d543b6d))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14e6c821c7ffc3daab87d677eb859412ea0b6704738579c3bce0be7050b8745c158e1fe7060b85f957306162127f6876843ce2a1c9050d8546c1496161b0e8d87b4c13360bdb051d822ec3bb61f4704d592acc66560c050f028279c3dce1de10ab18331429ca8a850f12828942a521e13064c829e411261d58dcc1c7ffd70fa8d030f04a8a0c14361f1b0b0d8226c29b6090719c485c64163217c95741830143c0a09e72a5287b9b5d070a6d0fffae1f446aa4ab304d5856ac3b560bab0f698574c17a61fd30f85874ac3f660b0b18e0af9f413ce1e392a5287da5c2fa1ee6d141c7ffd70faa70311aa858f43a7a4ab304d5856ac3b560bab0f698574c17a61fd30ab987c2c11d60beb0f45874ac3f6609eb05858c704faeebe7d04f3878e4a452ef030f7382d0c1746f6410be682d14a4b61629065c7bc0e1002b87d05688331537fa15710f98af40c2e521780d381c20043ffeb87d06028781413ce1ee7291482b44198a15710f9885e042e52bd030b8c8246467120af93d928301b7a071cdb056d8246c3a36163b055da00131a071fff5c3eaf7f542060c0504f3948a4151241190b9892acc2b46157104d5876ac12a21ed305e9858ac3f661df50fe68c703420781030b1e88d53020708010fffae1f4151241192559826ac2b561dab05d587b4c2ba60bd30fe985fcc2c5608eb0f4587ecc3be609eb05858c704faee321d0f73858e537fa14db0e6d82b6c2db6161b048d8746c2e361fdb0f1d82d1c2c7608c7055d8761c3cb6bffd540185cc42c4a29d70ab8853942f021eb9041085be3500709630ab187ffc13ce1539049182e8c14861e430bdc8278c158ad43cdffec20042ac6b87d0be485ca42a5217812e2e82cc42e8a1ce11a4b855c42efa1db90adc8320c2b262088cdfec20043ffeb87d0b8c82c64a94a17290b548279c2f0209230eb4875e42b8a16e6defec29b43ffeb87d050d87c6c2c36089b0a6d8261c120e33890544904642e320b19255985f2413561dab0f6982f4c2fe6162b0fd9877cc6382321d0f7387ca42a520b1d2e2e87f742e8a1ce11a4b85df41905cefd8478829b417fe1fff5c3e857fc14ce0a370b4787e7c10be1ddf057f8545c167e087f0fd085f956afa3bd70b1e92acc135615ab0ed582eac3da615d305e987f4c2c5608eb0f4587ecc13d60b0b3ebbb7df414361f1b0b0d8226c29b609070b8c82c642d520a890af88c87411de16392a5287ca4183e0b1d049182da43af215c505d777df7eefa161b5dbe8796c2e3616db5bbe7ddf629b6b77d8b8c823c417feb87d0544941942be2321d04776edf611e20bff5c3e87f6c151215f1190e823bd52ca0bff5c3e8736c1236163b2832bd5f42ae217310a9c8307c10f20923052182e8beafbb87d58be6d5f617feb87d060287814183e08ef68be9529429b616db0b0d85c6c14361e5b0b98855c562fb1ed119cb745f770fa163d3592785f6163a0b43065c82ca42a8a5c5cdf3ec248de3d9de7d85ff87ffd70fa8fbd05b287d9472020ad3777682d1c3e8e15ff0533828dc2d1e1e8f0fcf8217c3bbe157f057f85bfc2a2e161b0e8d88bdc2cea0c5b0a6d8546de8fa30a10bc687dc42ee2a53d0567af0b56f39f47d85ff879dd2aca1d050b2685ba59ea9c47ddc3e823942eca987cdc3ec5ffd817a0adecc3ec2ffc3ffeb07d799e823243e92833cd83ec5ffc3ffe14ff0e7f8769c3bae0b0f0f4f8737c2c2eb86d6db285d242dd2eebcc7dec2ffc2ffe1fff435e85dfc3efe08ff0a7f873fc3b4e0ba70eeb82f5c161e170f0f4f8267c39be0adf0b0b9e7bd70dadb65777685ba418ea0abf475ebbaf43f421df16b4e829b42ac63859062d8296c2cb61e5b33c48586c12361d1b0b8d8301c3e760abb0ec385b6c67121719058c8ce5ca0ca08a9058e831243fba14e5064187a4c3d89eebd8bff831dc3a0a99ecc75ec5ffc17f216850b828221418ee1fef7b9282dbb0d7b0bff5cf6b5675e67ac0bd6f9e82fe42acaeeed60f695c35457a85ed0abfa92f3457b0bff0fff82d9c11ce15e705f38785c2a2e1d170563829d43fcee4bd0fb3a25952ac9e4bd8458be8f3497b0bff42f688bdc2bfe0a67051b85a3c3d1e1f9f042f8777c15fea0bd0f3b85a15927a0aced05efe2952489c0bd85ff87ffc17be85ed0bf377cf617fe1fff6d9e82d9c11ce14e70af38779c17ce0a170f0b8245c2a2e1d170563a50f58639db3d85ffa17b43d1e085f0b7fb34f5c679f33d85ff87ffc3bfe85ed058b78cf617fe1fff772ea0cf616ce08e70af382f9c2a2e1d170563b0c739a7b0bff0458be8f50bda1dff0f4782f7ddcb9a53d840082ffd927a1ff905028307c11de1f310f6885e03927b1f3d05ffb84f411de0c857b1ebb973c27b0bff4f1e821fde0bad8ed0fb285595dcb99e3d85ffad8f4183e1f0562cebd8f63eca863cdb1ee98f43ecaeeed122995c334c7bee5d0ab2a18f7013aeeecfd1ec2ffc3ffe0b6704738539c2bce1de705f385f9c142e1e17048b8545c3a2e0b17056382b4d287a0bf90ab285a15ddda530d0eda95c35d48ae304ea1ec764c3c25943d8fffb1674182ec6dd6c7685b646f920c3905ec87f642a0a16e70573877c5a3badddd0b108763410020a6d0ab187b55c7ba0a1b0f0d87c6c2c36091b044d8316c13760c7b0efd8261d15721687048382dc514e215e335f78210453ca378104418540c2bda17dd0f0a82d53c7bb1fff1d7587f9c3e7ab4692f2ea4073bbbb0a6d0ab185dc418b6165b0f2dad215403a161b0e8d85c6c2bc60c07054385fec3b0e1e7b45388763453ca378113d18220c2fba1502e8eec5f453aba9e5d0ec6820043ffe1731042482cc413ce1fad0bc085714124617fb5b408746c1686165b442e87b9b8dbb1fff0eda95c343f6a0a750ff3831342fcaef9d1be48739c3be2d8dd0be8a757412c61fff054493994cdb24ab304f3826ac3b560c050a8a8248c3da60bd31c34823ac13d6172d3ebb8278c3c860ba2ec6efdd742ee20c5b052d8596c3cb667890b0d8246c3a36171b050d8301c150e0887055d85fec3b0e) (ReplayFast.packedGroup 3 0x570d0aa687d34126a29e5117ba17b42bfe0a67051b85a3c3f3e1ddf057fa710b068717ff5e2185ba42d0a95430a7f8769c3bae0b0f0f4f8737d9eaa0c76caa1c2ffcae1af143117ba17b42bfe0a67051b85a3c3f3e1ddf057fa82f43cedf1438fffaf10c16ce08e70af382f9c3a2e0ac767aa87d9b7c870bff0bff87ffd7886a2430ac882d9c11ce15e705f38585c2a2e1d170563b11f5bcfa1fb5053a82635a486c31d5e21a890c2a9a08cd52217490f0486956550f6b0513448717ff6ace82f5b048717ff5a2185c3b788717ff799e873fb38870bff4922b0514159e154d77ce821fb68870bff0fff87a3d0bda14e6d221c2ffc3ffe16e91be4bbbb43b6ac1ed2b86876b42b5a0935482187a3c12ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79ef47de85ba545f2098d5a6182d9c11ce15e705f38785c2a2e1d17056387d9c3fb21f4d0573afd0c3fcdb4c385ffb7d0c2db217650fb28df24f3de8fbd0b74a8be4131a85ed0bec857fc14ce0a370b4787e7c3bbe0aff0f3b854bc3e9a0b3f5fa1c541502e1df4385ffa090ddddac1ed54f6af90c17f21d6505b2a3ef4131a83435c36a5595828a) (ReplayFast.packedGroup 0 0x5ff87ffdbe8616d90bb287d946f92))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 90, 121, 141, 143, 155, 159, 193, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h65, h77, h87, h90, h121, h141, h143, h155, h159, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : assign p 45 = false := by
    rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L1Data.block (assign p) result b1 b2 b32 b38 b43 b45 b60 b70 b71 b77 b79 b96 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)
