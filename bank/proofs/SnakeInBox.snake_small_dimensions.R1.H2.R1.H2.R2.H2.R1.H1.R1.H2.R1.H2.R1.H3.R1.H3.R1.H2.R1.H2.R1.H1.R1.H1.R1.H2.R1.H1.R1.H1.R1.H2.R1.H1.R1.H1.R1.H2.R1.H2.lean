import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,true,true),(35,true,false),(41,false,false),(31,false,true),(7,false,true),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(35,true,false),(41,false,false),(31,false,true),(7,false,true),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299797)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 8657575993) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (leaf 55531042021381) (.fork (leaf 97926681115941660810297348) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 128106595147973)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 121509793800333) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 52232238784527)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843418129) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 51133264076869) (.fork (leaf 48933972254741) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (leaf 65427317923927) (.fork (leaf 65426915254343) (leaf 65426915254295))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509769) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442787) (leaf 16309313731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 149311710749391465442230478)))))) (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4227345)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4276567)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4456871)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 97)) (.fork (leaf 13087334531) (.fork (leaf 10939949187) (leaf 11545476112387)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 90719709601923) (leaf 91819355463811))) (.fork (leaf 42333143932933) (.fork (leaf 95118293049477) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 114910844559503)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559501) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 29138736029701) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 47830836371463)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 123318403422882320981606548) (leaf 15944730714125))) (.fork (leaf 125906229436549) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 106114751783085) (leaf 93089501971846011145191444))) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 35737953542169)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 124808731320451) (leaf 46734412128261))) (.fork (leaf 136617030286625992909299906) (.fork (leaf 47834057990151) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 61028331806791) (leaf 123709085556881)) (.fork (leaf 64327403610133) (.fork (leaf 52232775720983) (leaf 65427317907539)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584074776)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297449857048) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 136903761928345) (leaf 143871470702081848601379020)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 6644326435) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 140203773452463) (leaf 149311710749391465442033838)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 70926084186217)) (.fork (leaf 68727329300565) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 136905775554793) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 16980599019) (leaf 17114816747)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 4243715) (leaf 4309251))) (.fork (leaf 4227333) (.fork (leaf 4227337) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292907)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4260159) (leaf 4325715))) (.fork (leaf 4260183) (.fork (leaf 4260185) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4309349) (leaf 4260199)) (.fork (leaf 4260223) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4505989) (.fork (leaf 4489613) (leaf 4424093))) (.fork (leaf 4489631) (.fork (leaf 4473253) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4522421)) (.fork (leaf 4440547) (.fork (leaf 4424165) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4489709) (leaf 4456951))) (.fork (leaf 4456953) (.fork (leaf 4489725) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 12080799796)))) (.fork (.fork (leaf 483347) (.fork (leaf 1532051) (leaf 14228283476))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 13087637548) (.fork (leaf 136350985551916) (leaf 13087653934)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 13087703092) (leaf 136351522422836))) (.fork (leaf 13087719478) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1038003a1fed07f603f6c37d817da03ed0ef606f6e05ec09ed00f687bb03bb606ec1aed057680bb073b7833b013b411da00ec1f6d83db01db436da0b6c036dc3ad81ada056d04b600b6c3cd81cda066c1a6df05360136871b418d808db0436003687eb41f580f5b86eb02eb4075a1dac0dad816b026b4035a1eac0eade06ac1aad055680ab072b60cac04ad0456802b07cb70796039686cb41658065b0e960696814b024b7e012c1e2d0716818b068b60a2c022d0e16830b010b70416001687f341f980f9b0de605e680f343b981b9bc0b98139a01cd0f660766c0d98359a0acd01660e66e0ccc04cd0466803307d360f4c074d0da605a6f80d3075341a9a054c094d8053079341c9a064c1a4dc1498049a1c4d06260226c1098009a1f8c0f8de078c1b8d05c680e3076360d8c058d04c6806307a370746034686a341518051b0e460646812302237f00460f8683c340e18361b05860186874341a180a1b8243004343c1a0e0c060d868302834041a1c0c0c0de040c080d000687fd03fd607f41bf505fa80fd077d706fa02fa827d403e83deb077a037a86bd02bd7c05e839ea0cf5027a047ac01e83eea0f7503ba0dbae0b7403750eba835d015d6097401750f3a073af033a0d3a829d404e838eb063a023a821d400e83f6b83ed01ed4376a0bb403b5876d036d40b68136bf00da0f5a83ad40d68356b055a015a872d41968096b822d002d43e6a0f34073586cd02cd4066a1d340d35e05340935009a878d038d606341a35051a808d070d7061a021a820d400683fab07ea03ea86f502f57c07a83baa0dd502ea04eac03a83daa0ed5036a0d6ae0ad402d50e6a83350135608d400d50faa07aaf03aa0daa82d5406a83aab06aa02aa8255402a83cab83950195434aa0a54025587150315408a810abfc00a83f2a0f9503ca0dcac1728072a1d9506ca02cae099401950f4a83a501a561a940a95014a872503257812502254012a1f140f1581c506c54162a03141d15c1a280a2a0915008a0f0ac1c280c2a1a140a15f010a0e0a830540828102b000a0ff283f940fc837cb82f900f943bca0de405e58279007943dca0ee406e5e1ae40ae5017287390339604e408e5007287d903d9703b20db282d9406c83acb06b202b2825900597e1e640e65033286990299602641c65063281190219700320fd283e940f48374b05d201d2876941b480b4bc1348034a1ea507520352c3548154a02a50e520652e04a408a5005287c903c9607241b2505920192f8749034940a4a092401258789038940c4a1a240a25c0448384a0c2502120412c00483f8a0fc407c5e1bc40bc501e287710371605c409c500e287b103b1703620d6282b140588398b06620262823100317f0fa207a281d143688168b01a20ea2835140a88128b8051079141c8a06441a45829100914388a0c440445e084400450fc283e101e161b840b8501c287610361702c204c2806143d081d0b03420d4282a100a17c3908190a048504420042c3e081e0a07050d820582e03041d05068281410241601041e0507020302f0d020502808143808180b02020402800143ff01ff381fe06fe417f203f81df9837e017e433f013f3f00fc0f7c83be40df035f3057c017c873e419f009f3823e003e43ef20f78077986de02de406f21d780d79e0578097900bc879e039e606781a79053c809e071e7063c023c821e400f03f7307dc03dc86ee02ee7c07703b720db902dc04dcc03703d720eb9035c0d5ce0ab802b90e5c832e012e608b800b90f9c079cf039c0d9c82ce406703a73069c029c824e402703c73838e018e434720a380239870e030e408701073fe00381fd907ec81f606f660bd803d90eec83760176704ec00ec87b641db00db30d6c056c80b6439b019b3c09b011b200d90fac07acc0eb036b20b5901ac0eace0d58055904ac8056079660e5806590d2c052cf80960716418b204580859801607e641f3207981b99c173007321d9906cc02ccc133003321e99074c034cf0d4c054c80a6439301933024c044c802643e301e3381c606c64163203181d1983460146412300233f0f0c070c8186434301433010c0e0c8306408301033800607fa41fd207e81be982fa00fa43bd20de805e9e09e801e90f7483ba01ba61ae80ae90174873a033a702740474803a43ed01ed303b40db482da00da7c3ad01ad2056904b400b4c3cd01cd206690d340534e02681c690634811a021a600681fa907d403d4f0dd405d480ea43b501b5302d404d4806a43d501d5381aa06aa4155202a81ca9832a012a411500153f87ca03ca40e521b280b2980ca074a41a5205280929c02503c520e2903140d14c145004521c2906140214f0414001487f241f900f930de405e480f243b901b9381720272403921ec80ec981b206b2415900593e1cc80cc902648232003261f480f4903a486d202d2701a40ea4835240a90129300a40f2483920192786920292404921c480c4981120212400921f880f89c0f1037120b8901c40ec4c1b100b1209880189f87a203a240d121a880a8980a207224191204880889c01103e120f0903840d84c161006121d0906840284f04840084878241c100c130d040504808243810181381020202400121ff00ff181fc06fc417e007e3e1df00df102f8827c007c61ef00ef1037886bc02bc701780e78833c409e011e300780fb883dc01dc786dc02dc406e21d700d71815c025c402e21e700e71c0ce034e20a7101380e38c18e008e208700071fe1fb00fb103d886ec02ec603b01db106d8816c026c700d80f5883ac40d60356305580158872c419600963c116001621f3107980398c3660166203310e980698e053009310098878c038c606301a3105180118f870c030c408620830003187f403f440fa21bd00bd1c07a03ba20dd102e804e8c03a03da20ed006d1e1ad00ad1016887340334604d008d1006887d403d4703a80da882d4406a03aa306a802a8825400547e1e500e51032886940294602501c51062881140214700280fc883e440f20372305c801c8876441b200b23c132003221e9107480348c3520152202910e480648e04900891004887c403c4607101b1105880188f8744034440a22091001118784038440c221a100a11c042038220c1102080408c00203fc20fe007e1e1be00be101f087780378605e009e100f087b803b8703700d7082b8405c039c306700270823800387f0fb007b081d8436c016c301b00eb0835840ac012c38058079841cc206601a6182980098438c20c600461e086000610fd083e801e861ba00ba101d087680368702d004d0806843d401d4303500d5082a800a87c3940194204a104500050c3e401e4207210d900590e03201d21069081480248601201e2107100310f0d100510808843840184302100410800843f801f8381f006f04178203c01dc183700170413800383f0f60076081b043580158301600e608330409801183803007d041e8207401b4182d000d043a820d400541e094001410f208390019061a400a41012087100310702200420801043f001f0303c00dc082e000e07c3b001b02058104c000c0c3d001d0206810d400540e02801c81064081200220600801f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b098d4c245414260e5305328daa62fc608b90b7587ecc171532a98bd48256c1136093a9654c288c3e2534a98b8d8796a4953091505098222c3fd61f1305328219419b1372986c48321418a20b310f2d8256c2e36089b0fed824ec705208289494c284c10160e0b0fd9825cc3cd616eb050d8350c2fc622298fc18394c3e252c29854d8326a685316f9059c490a658020ad49c14c35b42f51282984c4824542dca0d1505a482ca42ea527c985c18b7242dd61fb3052585f641bf12dc9858e8284c17c617e30fde82e8c1bf20a4b072587ecc10e62e490ff589dc265930a130bd9831cc3f660a730b758b92410363f709864c8fc4161120c9858e8b5241b7a0be30b7582fac3f660973040587fcc4a912d4991788b7c44a9326f10b844e5263e260ba304194c5263cd20d9490a4c5e042ee20b489724c2c743cd616eb06a1836f417c53249858e8284c7f120d4306de8260c17c628498f8985bac40931fb30bf54fe2614261e6b06b587ecc14e617eb04f587c4c17460be296c4c59a417f135898bc087dc41b620b4894c4c284c2f660c730fd9829cc3cd616eb040d8350c65130be304e987c4a79131f1304b98286a691309150f7287e0c5e112889858e8eec41425208987118248c14e12f09858e82fe414960e4b0fd9821cc3cd616eb05d58350c4a1317e31c84c5f7414b92909858e8284c2fba0823130487c4a6c130851041449826122a1ee50fc18350c17f21e6b1604c7ecc14953409858e8284c10160a0b070587ecc14e609730f3585bac2f560a1b1bd84cfc6177208b891f8cedc417062df18509827cc17e61ff30fd9829cc12e617eb06b582fac41e126f184c48245417d209e905a448bc61426080b070587ecc12e61e6b0b758286c41e30d431fb8c2f8c2fc60ba313b8c314c3e253b71858e827cc50620b1d0ff98f6c412e617dd05f585f8a52e30989048a8284c1a520b2906ca87b943e2608231e084c9c6163a0a130bd9831cc3ce61fb30539825cc3cd616eb040d821ac6f6317e3052e8eec62fba082319d8c350c47631f830f894f6c6163a0a1304f982fcc3fe61fb30539825cc1b5617eb06b582fac14ba0d430bf187e0c796308230f894b2c613120915058e827cc2dd617090bf182fa41c460b49052e8282c14e617aa9998c7ecc14e60dab0bf5835ac624125318b8e832f42d7a16d29898c308c2ea521318400831cc131636319d1085e024c630a3904e24e8c63e0a09149518c36ac14b932318479833cc3f66097306d585fac2ed631209418c297460631fb306d5480c63dca1f129fe8c350c5fa33b1104f54df46184617e293e8c5c7412ea0d3d15884cf462e720d8b0b39837aa5ba325d10f754d7463f6616ea92e8c21cc2e5539d1864185b4a53a30a7304c582ce243a30b5b160887a6c12da26d18fa38347275a30c011ea8835b464c20d1d054d82d1c3e8e0c9b06ed8226c3d36093b05ad85ea42ce216c10570828c410c216889ea8c30041b1233e104428e94415c209e10b608326c65220a9b061d820a274a30d8917c88b904123a168906a387d1c2e361e9b0fed82d6c10520b6905184be4618020d8910c8820a43fb6083b0b8d8226c3cb61edb052d828c42d12086104e8486461b120ce90fb4828c42d120d5b1548c2a6c1bb53291870982c6c1936171b054d8351c3d4e2f6119304c2463f420d309048cbe0414b93f11844a85ce25e23173904618262c76230a7306b54ac461aea17f49988cae041051231186c48384c18761efb0ba387a9c64c20829048e82ba41bda0ad5056987e4a74230d1d1510826ea64230a9b0f7d82b52782309030ba94b0461b120e130f2d82d6c2e361e9b0fed82a9c3e8e08290fc9837b412392be1860a87e4a67c30d8907098c3841a3a091d04b68cb8410521fdb071d85c6c1b360afb06d382b5455c30b330fc94cb861b120e1306f682ba43f260ad5055385c6c15f530e19ab08362241c30a9b0ba34fd8676c20d8897b0c247412da276186f687e4a76c30d5b061d85d1c126208290674824726ac30d470fa38231c2e361e9b06cd87f6c16b60dfb0414824c411d20ad49930c5d1c3d4e3c6196008347258c3171d056387c9c13ba1fe3053e8304a40c3091505098c1046f8208c293d0ca884190d3ba184398392c13f133a18bd5829cc10353da1866a8b004143a25a185538e6862e360d4694d0c7b94106531a1842987e4a43430b1d050985ecc454233c09350c2c741426080b1b6088a863f660dfd05fe8ec0269431ee51e20492863dca09f89c50c245460821f431c1087c543fd60c1b0439859cc1c96178b1dc048c86179617cb0fd9821cc3cd60bab0ff58c486608232209090c7bc4142a16e89710c2004680209889310c226c13753a2185ec82ce25443089b05a34c886163a0a131c1082ff44f8224410f894e086122a0b1d050982d0c3e860dfd1be0c32cc3e2527c1858e8284c17fa274099e0c2454163a0a130bd9831cc3ce61fb30539825cc3cd6081b04358c3026d830915058e8284c10160a0b070587ecc14e609730f3585eac143630c1982087c4c196624410fa189d0617060a5c9da0c26243ffe179f05a448d061b120e19058c820a26a83091506f482d4417a12941848a85fa4112217d09f20c210c3e852e418f6d8376c2e360a9b055385d1c44832c01048e4f10613120a1304a487c4a4883091506598240c11853041848a822cc3f061f4297c0c340c118537818fd9822aa4f03087304b54ee06117209f895c0c5c6c3fb53381852e85e0410d609730f394d6063d520d1c92c0c340c168539818b8d82a6c16360ddb0b60837c42d1136818f538b00459013a8186008326c1bb616c104f885a2259030d5b061d85d1c71030b31069883624123a0d1d0674836a4105127018b8d82c6a76031e6b05a14ac06122a0825067e85ce27a030c01064d8376c2d121e8904f88c40612e216c09080c24543dca1f830bfc4d806122a1f030532829e254030829056885b02440309150b8285ee25803300107094d0062f020b490639829cc141530018f59836cc3f25) (ReplayFast.packedGroup 6 0xa9d04ce8a2125eeb080111f885c243e1237b506d88e8e442aa0b83196485e0413420da10b508ada417462075193a87ecc1496347506fc4c9d6142616eb0bf18314c66713475850982e2c2fd608b9183ac7c0c3e25207586a1835ac14e621309bdac2004122a0a1310ea8e4d4796a3e851c3487c4c662a08231e4285f0410422c9505c5836ac117227c1155ac29e41a8622b593c08212a796b080104c482c746352292919248a62447520b4910ac822e43ee2178104dc8308443323d3593f4829741a8635e906d54e4d614262a191e1a8354c177233f105c587ecc2e9616eb0f32836142fc53c3584c482454163a0a131f428cb543f66080b05c58292c1b560d1b05a4822e414ba27c10b72859a412d21f030bfc87c4c3f7a083290eacd15451aa3e85196a87ecc612a09031f2a4cb56122a0a13066585bac1b2a17e30f7289dc251ab0801058e8284c1aa63e550fd987dac2dd617e306c285f742e4627e90fd88855465922dc90b5085e0242ab361511024f95613120b1d05098202c2fd6309505a487c4c3e3a16691a444d15610020989058e8ba5452520b490bb8859a43ee2260912ca87ecc2f6630950bc087c741842385892cac284c2dd62e4905f185f8c1ca62c98974ac245414263e851c3487c4c662a0823184a8b2563f660ccb1724836542dca3c18984ac2624122a080b0525836ac169227c10b728b622662b09150bf185bac3dd609eb0fd9821cc14e6080b048d85b2c50520d949b0ac2004163a0a1304408320457ca0dfd05fe8344c1a861e6b06b587ecc14e60ceb05f9827ac2e123c6905f14af9610020b1d052e88fc41b560bab0b8487ecc10e609a1047885a842dd60e4b05758840444d12ae5840082c74454a1ed51fb2888142d321e9907278b7145f8a22649fb2c200413120b1d050985a0418220a110b4b87e2414ba23f11a44836ac2f561f090fd9829cc15e616eb040d85f8c3e261f8d15024899610020915058e8284c440a0a990b4c87a641c9e2dc51c1287b944c4a2da50bf18314c3e262049199c4b696142616eb0fd985fac534b17030f894c696142617e30b7587bac3f6608730bf58246c2ea61f129152c2004122a0b1d144282a642d321e990f338393c5b8a2fc51c1287b94664a2b258fd98d1a2664b0989050985fac3e262e250bf187bac4bd2087305948246c5df12e2585098314c4c4b3299122c4e89614f6167b0b8d8226c3fb60aa70b7d88d0448513825848a8365419961fb305258e0625f8b0989048a8284c1a2a0d290b3287c247c8a09f296e2c2624122a3cc50bf185bac17d61fb304b98202c14961ff305a485c242dca16690f7c4f3161312091505098b5143e1209f305f987ecc14e6080b052585fac2d960b490b72827e444520d9496a2c245414263c8511c2834541b0a3a451f22c7ecc149617eb11d8827e2748b09890509827cc2e961e6b0b8487994570a1f130ff58286c10e6097307258382c3df2166905a44ae163f06338584418350a470b091505098fa143e261ee50fc18365413f22c0906654fa16131209150bf58286c3f66097306658382c43f13c8585098308c1ca60a2311fc829c2510b080104c482c74142632050f4083044142216970fc48297447e2348906d585eac3e121fb3053982bcc2dd6081b0bf187c4c18462a058511829c2640b2ff91102c2004163a0a130bc085ecc64e21fb306fe82ff43cd60d4297fcc2004163a0dd50bef85c346df133f9866c85ce247f30989048a82bcc2de61fb304398202c159621f985a485b941b292ef98b8185d4a6df3091505098cde42fc616eb04f5837ac3f660a730b3985fac2d960d6b06c58230c3e8630410f898354c56f3342906ca4cde613120a13129c8aae478f21fb304f9879ac2dd61709182082f8c3e260a1b04b98382c16921f71164c4f1e61312091505098202c149617eb05a487c4c2dca1f831820825ac1ad60b6b0439829cc2ce61f4b05f98262c3d9617090f84836542cd20d8505fc85ce413721e64955cc2624122a0a13199c87ecc2fd61f130f728c1041ad60b6b0539859cc17e61ecb0f84834a41b29333984f987dac3e1217b105d885c8a4a730a1305298314c1186096b0439820ac15e936398400886842f013a39858e87c74113a0c9d054e85a7455d23b71193885c243e1222d90400826242e0208f110ac834a45db217e30b7587bac13d61fb30439829cc2fd6091b0b658a5c25db30b1d041185f747a323869164c82f8a45b3080104c485e0418220a110fc48d22456b2092307118a42414e217eb0fd982bca56b30a130bf185bac13d61fb3053985fac1ad61f1304818916242b308010b8085dc478313659858d8326c2e360a9b06a387a9c44813c5984f5829cc1ad6245984218350a70b3080104c482c7414263b710b8487c241b6208211e0c859a43ee221990bee8240c543239998bf18d22450913199902487c4a4333371904118f46417c62c990fc18350c65330d6b05398262c2e712c99850987c4c10c61feb043982baa61330b1d0bee820f467a217e29b8cc20042fc6311905f58208412e634189e8cc5bac13d61fb3053985fac1ad62888988cc5f8c127a1eeb0439829aa6c331fff050b82a34192d2a19858e85f74160636a89e0cc262468120b489a0cc7fcc3e1124198439820aa7033084304fc4a06610862f08980cc2bcc2dd620890bf14bfa64fd22dc9178449fa614261f8313e08cfa667421f1291f4c292c1b5627c105fc4d7a63f661e6a92f4c5bac17d61fb304b98202c3fe620e89774c262414260ca50b52827e255d3080104c4826043e6208b104a4832dc136e30c89474c8bc45be220e9937887c227ed30b1d061e87f744ed317e31db4cbf4411852b6985f1831f42dd61fb30b354b5a618023261054d8326c2d82179105988796c16b6171b0f4d82a9c3e8e3c609934c326c2d812269843182f8a78d308f104314b1a63f6609f29a34c5a2c2e7124698f50827e270d309150f7287e0c1a861e6b05b587ecc2ce6080b0f6589bc41b2923a9850982e2c2f161fb30b39879ac1836)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbd052e4848e14261e6b06b587ecc14e617eb04f58df443e252223911682f4278470db3042a825542eaa08d50f598df0a60471e6b1604837e27f8716eb1998827aa6f870c0106c48384c3d7e3ac3055f87e4c154e171b0f2d87b6c1a620b3105b48b20a7d87318305c88256c4c420b789d61c2afc18020d890b8e8384c3f263a25055387a9c2e360a9b0f2d85d6c3db60a27064d834c415a20b69044482dc43ebe16c106cc87e6416ba16a307224850e1b122311054d8376c2d121f690bb48247415aa08c706cd837ea688709fb0f4d82d6a7087171d063a859f412e92043859f824b42e7d2f8385ec85f644409278386c482c6c1936171b054d87b6c1a8e0c3b0f448b4f41a392983855e82a0a63070b9105984860e3d122a9119304ba0e18021ead0f4485a24123a0b2107048373418e92c8387108222269070c0106c48384c1c8628030b6082e4416621e5b04ad85c6c11361fdb065d8980c137617c7041485ae41126097905bc859c42db2372905414980e1b120e130fed82a9c6b5a08290fc982cc42ce20b6d19544a00e1b120b1b064d85c6c15361e5b061d82cc43f22082899fec36241c260c9b1b2c82a6c3dda0c3b0f538c984455a08289f7ec32142fed2efd8642820ba6dfb0c850bb349bf6190a17569d7ec3214139d2afd84c482454142608a505598365269fb080105b087d842f0128fd92ce8897261fb371d0bc0483f611060c789fbec381c1a0e0b070b8d82a6c3d360cc7055385d1c114e2edc9abec202c14161fb3053985a2c2f56225d0b9c4b9f63e061fb89b3ec206c6bd9267d9af68365274fb0b1d0bd9831cc3ce61fb30539825cc2d161e6b040d821ac2e7235ed052e820f4118527bd8bd9831cc3ce61fb30539825cc3cd6081b04358d7b4412129bd858e823cc763a1fb306818a8c26d7b171d04cd8d4f41b3616fd057e85b1c13b92cbd86c48c07415520b309c5ec2be41cb21fb8985ec2c7414261f130f8187ee41a860e59159ec360c14b9333d844188cf62e1a08c29e9ec29941b292d3d8f54820a26a7b0b1b064d8d9642e360a9b0b9387a9c40da32609b1ec2214190a0ace9d1ec221414ed2a3d841487bb44559223d848a8284c2f660c730fd9829cc19961e6b05058206c4de235ed166e49f763ce617809deec221410dd2bdd844285eba67bb0885055748f7671ba08009eeecb0242d152ddd84f98c0c446b925dd86d58b1743f6617b11d664877610fa0c389f6ec258c4c612edd8b8e85ab41a3a091d10368cb7615fa16fd04ee4f376194609dc966ec36541a860a6511d84e3762f66202d0bc04c3761312235d184e8bd7610160a0b0fd9829cc2d160c7314ae48d7613e617f30fd9859cc2f660d8b14aec2ce410020b1d0bec8e88414ba3ecd0bc04e9762e121f090fb8893b244bb0b1d0bbe8b87258bb098906d585eac3f660a7304f98282c61393f9d840082c742ec208e10bc08d8e43ce6177d047e8b67612e6086b052e4967612e6086a9ccec284c1b5617ab0fd9829cc3cd6081b18208c1d440c12a9d852c85e02653b083d052e48a7615aa0afb04fd85c6c3d3635ad05ad82cc2613b0b49137887dc42e112f1d8fe2824526e3b095105a449c76108608ae9d8ec23cc19e61fb304b985fac2ed6361c9a8ec2a343ebd251d8fd98202a723b0b6d108e4a4766bd2080a988ec36442f51211d8ff6838727c3b0d8d0be64b87611fa0a5c9b0ecd7b41185261d854d87a9a743b0aa70fc94a876135a16ad0fbb488762db60b7b050482712683b0a4b0bf5884043e25281d850483312603b0c010b8e836643f320a449bf6c36241c2608290674837b414621f9304b6829426bdb09150509822cc6f8129ed8bf58206c3f660a730b45884c414b217389d76c7ecc1a352aed86c4820a41076089b052d8274269db17b10f84493b611e21fb117104a3b618860c049876c20a43da20d309fb6cab3416b52f6d9b40831d415360d069db6c2bec13f60dfb0b8d87a6c1b361fdb05ad8231c7101296d86c485d243da20d3105ad8b0443d363bac9d36c7bb43f252a6d9a3682b54451a08c5045187f8a68db0e1305b2831143f2616630ff1481b61c260c1304098234c1c661f929dd6c27ec16ca0ad499d6c27ac17c523ad8f448aa446d012dad8559824526b5b0c0106c482c6c3fb631ad8b608364410513ead860087c6c2cf616c1049083884148932ad871182972455b0b6d0fc94f2b61b121ed105f2820a41aca0ad49456c7cac14e60c2a9056c2624142616a511008273a4e5b093d0635829ac3f6608730bf5825ac6761352d9e9a82c724a5b0d890709836b4175a09df040f85dbc143a0e2510708f402545b1ead059f4c8b613a20a309116c2624122a17e906f482d22485b1edb0b8d825ea505b2e410b444c0b6479a08009016c2004163a0a130525836ac14ba27c10ffe88f3648d20bf89ee6c2c7414260dfd05fe8350a739b1f8d049a4a73661323c591766487361c460e4c9f66c2d642e712ecd858e85f8c147a26249d66c27cc3e112acd8f4d87d1a659b0d6d10e848b362d160b389e66c5e442d812ccd840082624122a0b1d05098f4342e2a0a951f868ae343d0208110608828442d2e0e011d268c5343e3a17dd04818e662629b0a1311f487ecc2dd617e306298bfa2749b2f8d11f487ecc3e16168b0fc5879ac2dd60c7906a185f8c4fd20a2319fc4be36163a1f1d140c49e361a3a3b8d92d087e4a571b26f104058382c3f6609730f3585bac143617e3058e8284c48b20dfd062987c4c2e1a30409546c247413da08289146c36241c2617e50ff2820a43f260e3b06cd8369a411b171b05534fc3610020b1d0b4c87a643cce26f104218ee8418153d0d840082c74421a0d01044085a741b3a2ae49086c2c74142634f518fa89fd45eea0bfd0ffe822743d3a0d4310aa879ac1ad61fb3053982fcc2e121f0906d88c2524feb080104c48304414221697070085c0474722ae505c18ff445b9131f5840082624163a0a1306fe8bdd418220a11070085c04747227c915724d3d610020b1d0f6a82c041902) (ReplayFast.packedGroup 6 0xad5126d8a76e65b60b470fa38226c3d361f7b05ad8339413520b30996dc36241a3a091d05d4837b4685524db8600836242e3a0e13106dca5b41aca0829160887f6c1076171b044d87e1c1a8e17bb068e824741a66176d1c4982e642f320c04972dc30041c26085314f58a86c6fe60d1d0fd682b4c5be608d305b682b543fb60be50b8d87a143f361e5b059887c4414a20e21049083514475a0cfd10cd87f3c665616ce90cdc24542e0a0915058e8284c14de17a505598e26c13860df7043f831646c25389b848a82acc46360b1f0bef8237c1a460c5904418aad42f0631a4918dcd46c2d3e17bf10f94d46e1a4617e30f75827ac10e60a730425835ac7b9a21f3062c882b254370c01048a85c741b321f990f8782a3c1a9e08cf0ffb85c1415660cfd0b868220c491608c30bf1879ac3f861fb31e398383c16ca0e4494f5c362412da0d1d06a387d1c2e361e9b0fed82d6c1a620b310f688d82259d70c010b8e8384c4e963ecb0fb2836642f321f991ce5839143ea608d31d08835e246d70c010b8e8390c10aa1eb3160085a9c5216216b844d82e642f320cdd0bdd8209c51d92a6b8600836242e3a0e131db68a62c6656272b1d558224c7d961f6506cc85e6414820b5d066e87a3c62260ad505f28f12c4b570e13068e8247412da08d30f9a87f8c5eda09cd04714eaae1802171d070987e4c182a0ad50bb28b044166235130b3c82e6416ba3a8b04d187f8a4e571ff70be78dfcc5db9332b86c4824541c2639cb05e7838bc1a5e1ff70be782acc1a4637f3068e8247448561f93060a837b415aa0ba91a15cac2c1051242b8600824545be6096d05b687f6c2e36170d0fcd8796c16620a510690825d41afa17e30f828922a7397274b0fb28fb2c55961e8e9f65cdfcc6a260d1d0f2d8ae045be52acb860085c741c860a4105ae833743d461efd04ba87cd412da39d1068e8a8842f4d274b8b8e8384c1c861f931fc58305415aa17651608834c41662351318c185b4418a20b5d066e87a3c3e6a1efd0bda829d278970d4705a385c6c11361fdb04dd820a43f2209789fc5c36241c261f93060a87bb415aa091d0bb28351c5822171b069887f6c5745298b85538369c2e360d9b0f2d8351c1c7638809d45c384c182a0a33071983014123a39a105dd4922e163a16eb04f587ecc14e60dab06b58dc2e11861f4306818acf256171fdb067285c6c2ef53d0b858e87df416fa0a5c9285c974c18ad390b95a9826fa52170aa70f538369c2e360a9b06cd8796c19360e3b14d14c82e1002098906088284417f1340b90f98288c2fc609eb0539835ac2e06233c97f9c226c2f4d37f386a387d1c2e361e9b0fed82d6c53453df386a3834725be70d89070982db415a6311304144c7ce11ca3f9290f9c284c5ae63cf3049185f8c2dd62af38fd985fac45e717830f894f3ce163a0a1313b987c4c2fd6081b0fd9829cc2dd617ab189182f8a4ee70b1d05098260c13a60a5d13d982f8a5ae72a731e3987ecc3cd632d294b9c21b42ea53173848a8284c149617eb0f8987e0c3dca0bf89539c27ac14e60d6b19694f1ce14260dab0bf58b34a48e717e31ad185e1250e70b5b06984c1ce3d522f2305984fece17461f1297d9c9cb4142537b39a0e8284a4f6735d106d54eece653a0d4295d9c262414261fff06528212414920819157e4e6ce13120a13055282a1243670cf104c48245410d231489359c2c743fe62df104b9836f417d60be29659c2c7466660be30b75837ac3f6616730645836ac1b160a5d1e8c830e449a53333858e8284c13a63a330fd982cac3cd61f6b0fa18350c2fba17231b19c23d43eea0c4c9d19c2c741b560a5d0711838da78670b1d0509827cc17e61ff30fd9829cc12e60dab06b582fac51a60be29de9c7d1c12392bd39c498256c43a2089b06b68214446c525d38400826243e6208b106844874e3dce0a2505734bb4e13da2a3c9b69c2c7414260dab0bf58c94a65a7170d0fa148b4e3cda09350b7a4b34e44a61f129a69ce6843fb524d3848a87c141a7128d384e982e8c72120d429fa9c2c7414260c5304118c48c1a852b53845682cfa66a70e13055387e9c60252d5399fe827b46cb1255396408b0a46a25295385ad8d44a62a70b1d05098282c1c160a7304b985eac143632539e588297244a70b1d0bf182f8c12460ba3052e4e14e10020b1d0b4c8393c63c53f9385b685b4a5f27249314498203a4f270d89057d837ec2e360d9b0fed8231c55193593998882bea4b270a1304058382c3f6609730f3585bac143632890fa14ea4e43c60a129549c284c1aa60e5313b44f24e17c62fd10fa14d24e3da61f929249c2f94121d389397898300251270a13052585fac61453f13844188c4a5e270d31059885b4479993b138bf58ac4e6bd21f429989c29f413b92313846188ad43f712d1384c5834e26a270c0106988c60c2da216c09889c20543da20ad51a21834c26c270d2304388f68a74270a1304058382c3f6609730b758286c2fc60be306118804a602717330fc94804e2f461f129ff1c245414263efd069c85a2c3d161fb304398292c2fd6084b105187c4c14ca2e7c98f1ce8c44dc521e38f3585bac11860c530bf149b8e2e1a22e29d71c7a9c55c722ad19304cb8e17520ad49171c34e479c70a130b458262c1b161fb30539859cc2fd60d6b06f587d0c118617e305f18274c4ee12363849d85ea27ac7084b13c08230a6ac70d89070982ea411ca3a6d070e4858e3da216e89f31c245413621e71050785f1447452a6386008384c195a33fd0b60859c43d1221830f6d8b90416da171b0f768e8726f470d8906ad830ec61d92ba38f68820a267470965056a48e8e1a463da38bf187e146b471eeb04398352a7347170304614a68e18020d89069882cc42da21ed118d649a8e2d121e891551c30041a620b310430838842d8134a3848a85f141446086505c24c28e3e2620a3848a87e0c49412f2385ad8ab341a3927238f568207478452b23860085a243d120af118804b48e104a09149a91c35ac42460a730bd18ceb26247))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9151617c209476ad342f8b44890b43d89382f86c48284c1c261fff072189e3c183e374f0b4487b6c1bb6171b054d87f6c1676087b04bd87f1c154e1efb1533826f43f460ba30b3f87c4c10a61f930ff285b1415aa168506b2820a417da21211e568290c66a5374f86c4824543ffe16f105f8859fc3f463b570be287dbc7a020a9b061d87bec3d4e0829048a82c7414260e130fff829744eae0dab0be287ecc3ede1e6b06b287d0c15aa09d30ff28b03a4f1f338f15334ee3e1c2608931c8e4ce3e137a0a130fd182e8c3e26085315478da3c5d1e25f7054688c3a5d1f268f0b444da3e3d12268f86ed82a6c4bed2a8f86008384c17de173f05f885a243db6171b04bd8201c1b0e0aa70fc987bb43fca0a2d04e2879841769230f93a38b04415360c9b15514943e1c261efb0ba387a9c15aa2ae1070e4b83e144217389b07c7a24541e16889d07c5bc461ed2a0f8600836241be238f69e07c2ccc3fd92c0f98d087c4a681f0ad30bb64903e163a17eb040d87ecc14e61e6b0bd58c48c3e8527f78b8e82c6c1336171b06cd85c9c2d8e32dd0409497de151a36809cfbc7c9c4a2e0afd0409487de18020d89055387a9c1b4e171b054d8366c3db60c9b071d87a242d1238f78b6087bc461ef16710414483de163a0a1306e2838941a4a2177052e836ac2f561fb30539879ac10363977846187d0c13a62de690bbc2c741b7a1f430f35835ac3f660a730bf5827ac14260ba30bf18b2a414dd38778400826243ffe1f31065882ac41c920957059b87cdc156e0db7048087c042f120c49061b8fcdc426e0dc5175b4fade1c4a16d6975bc2c74616e275706de87d0c1ad60a7304f585b5c144a0ad71e538288c2fc530b79d738eda417c53f37848a822b43d5a0937071b8315c184a27571e538ed5c6a460be3046187bac4ba239e6909bccd5c58020aa70f5385c6c15361edb13eb85a24706e27571feb890de784e0be29c1bc24542f8a16d71e8082b5a7faf1fa30b6b82fc4126d27d7848a82c7414260c5706128f09c2fc60be31dab89d5c4d663ca706de85ef43f7a0ba317738ea4c18a61f430fd9825ac1ad61f730525828ac13560873053985dcc1b96082b1a4b49d5e79ce0a129dabc7e8c2f46306699abc2c74502e1f430f35825ac1ad61fb30439829cc3ee60b8b0525828ac13560dab0bf585dcc1b96082b05f9827ac14ba3797102b4a15e151a0a9b16404815e122a082505f14be5e1be216c09bcbc2c7414261fff0bde87ef44d2e0a8d05d187e8c3e2616ed0429834341ca20d3111d689d1c58212697862b8bb9c14262e1705d187c4c3f463497848a8284c3ffe16ed068683094424617e31285824d414a61fe906fa8264419a22d1306dc8e0624a2f171d056387c9c13ba0813059e87f8a5c2f0915050985c0c3e260dd306868220c117209f9066887fa45e3a250a940bc2c744fce08c30f3587ecc1b562b3c93f3c2c742f062de7040d829cc2f562b3c96f3ca694142535e78b3085b024bcf35a704614e79e1426095306298293243cf0d871f73c5c6c3db52ee7848a82c542e2a250a9d73c284c1b8a3ce31a738f39e60ce091314b34d39e163a0a131e538aa4c3e060c530bf187bac13d6087305398222c1a960d6b0bc287d0c19b20bbd069c4e59e2fba316694b3cb29c163931679e1385f8a42cf082505098c19c17c609d306e98243254cf09151933c2c7414ba0dab0fd9879ac3e8608251d498f3ca60cf2d2710534819e10361f129fd3c2594570d2fa78711824f26f4f17b3063987ecc14e61e6b1b3e8230a7b4f081b04358d71a6b4f1f4305098e69e2e0622f294d3c5ecc18e61fb30539879ac103622a69353c29742f562aa785398206c45e522a79af687d0a794f3f891a234b29e14ba3cf31589836aa714f09890fff822a43cd920a7858e8284c3e263a930fd9836ac6da60a5d0bf18bf4448812d27858e85fac10361fb30539879ac2dd617ab12848230a6c4f2c81154885a22744f0c530b914a89e1b0617831fe387c4a784f16eb04f58d09e3f660a7306d585fac604f0d6b16e34809e1b061f429fe3c2c742fd6081b0fd9829cc3cd617ab104848f1e14ba09830fa14b71e3e8635c7858e8284c2f060d830f898910414b93ec78b8e8ab1c1c2536c786c485c9c458e33109563c370c17861fe29163c36243e4e0ca7054d8366c2e8e17db048e87da42d113f479cd187c4a5e8f35810f444dd1e16d2082893a3c36241552307295a3c5c6c3cb62aa291a3c2dd42ed93d4786c488eb42d1216a915518384c16b62c110f4d82b4c4da13647858d87f6c54013a47858e8220c462608c3051e8a0c43cd534479e7987d0a488f0915058e8284c158616c306f182acc76d13787848a82acc424608c295c3cc44c15aa229d04fd85b443d36287292c3c351c4e0237f294c3c30042e3a0e131b408edb453160a9b064d8376c18f61e7b0ffd8281c1a0e0ac704e38249c164e1f2715ed8c81c3d722e0704498fb2c3eca0a4105ae833743d1e0ad505f28363c4b562efb15358383a5c0f0e130fc98305415aa09651d554c81e18020d89048a85c741c26272b0b828cbec6ff61f93060a8836c15a937fb8b8e8384c11260b65045182b5418260be5177d8347416da233b163087a143e7a0e44977dc7d1c6fe61e9b119d82d6c597932fb86c4824542e3a0e1307218ff6c112629eb1c3d82d741c1e0d8f119d831642f4a088305b683474168e1f47044d87a6c2f8e17a705ad87a0c63e60b310fe187c4415520a7911d68312c10ee0a73043882d2c1089387b848a85c741c2637f3176e83474123a0a17061b85afc1ade0c9f065f881b415a62df3046985e9411060ad50fed87f8c15ca0be50b8d829f418b208e30f2d82f34166216890f8887ddc14f21f8b042587ecc10e6080b0bf582b2c4de2267c919dc30041b12171d05cc85e6414820b5d066e87a3c44763113056a820a417ca1fdb1cd0896aa44770e13072182e5415a60d1d06a385c6c17761fc714764ff6e1b120e130fc98305453b60ad495edc36241c262ceb172d87e4c182a) (ReplayFast.packedGroup 6 0xac30b6187b8afcc30989050982294154a166f069185e12ccc30801058e9a9842d322f92b530c2c7414ba0e230b6b829bc150a7420be30c2004163a0a1304ea83754163e17df051f88bcc141958618b8e894c42cea0b3d069e8c7cac0c30cbf064f85afc2ebe09150b4787c14122a5ea10f518c7cc1c0608c30f35825ac3f6608732d508352c14d649a11ce88b48c167e0d6f0be78388c2eb217a50422526861c861e8315df821642fde7ea1861a8be9abd430ddd058e8284cb5421fb30f3587d0c1b0626a6ad50c2c7414260dab0bf5829743e26098323405f2861c2609332a505b28618020afb1cc087beaa9430e132f9085a243db60ddb0b8d82a6c2d0e0d870f7d82b54fe430b331af757c8618020d890fff837c417e216c1058d85c6cfa421edb06a3837343d121ea9070e8307afa430c010709978842e361edb057d85a2415aa0df1059985b043e36169b044d87a6c170e09871f0e5788618020b1b0b438361c2d820d8d06f8830b2f4430cc7056385b1c2e360a9b06cd87b6c1876099b1b075708616da311cb610c9ef416394c218546830dae8430d590fc25508613a20c30b210c23b46c7d44218b608387473420b1ab410c7ecc3cd62cbf0fa154086151a168eb010c284c18e62aa714d357f063e4616fd060953f068a021e890f6d8276c1bb6171b044d82a6c1976087b0553824ec1376167b0bd38356c3df60ad5169182004163a61c1054c85a64161e0e4f0ba78c78ac3831fff3da085bfc13fe179f06ef8e8c42e1a0e130fff94a043ede68c10fc98214c697e3f693c609c30411a60baf05df82d141c460d03042c8becaf18317a90f889fe02d1831fff2460c7f94183d70c187098305417ca1f930f428234c12896f418b8e8384c1c860b7904bc8334c53057b41848a8e2fc161a1f05040082c74ea821ed506ea82c7c2fbe0a3f25c05d506b282244707018220ca3020d2eaca0df10413120a13045285a9410be72410bd48943c491617e30fe199a042da6166f05a2821643cf23f1304e75c9061c260b6d0fc987f943ddd7c41b620897dc197d6c41858e8384cd0820b6d0fc987b4c60ce1f1d1b3f5a1062f52250f0f888214c697e3f693fc0c7ffc1a0608c304b5821cc784e082b0f5585f8c1bea0e230f3652e061c26558105b687e4c11be1ed31bc38380c1106418105e7556062f521f1134c08220c3f220bceb4c0c230c3dea241904b55460683021f910bd4506061b120e1305b6836a43f260b79060a85ae2cd030d230b4f51a06163a0a1306d585fac1a363949052e54a06122a0e130fff85bfc13fe1f370bcf8377cbe020b050b8282ebc145e0c150fc8830c43f2617a90ffc8334c16f15f01a68085bac13d61fb30539836ac1ad608c30fa18340c1c261fff1a5f89f0410a62be105d757406144609231a5f534062fc60be3049189f7aca036a01048a51406122a1fff04d8879c4d80216ff04ff8313c2f3e0ddf0fb782efc2f8a0d230bf1827ac14e60d6b0b8698802d40308651924823d43eea0d4cb100df00474622f80be00ce8c4b80339a31a5f5b00610020915058e8edfc5efe17c5197f8bffc5afe1ed505ea8237c1a4640018bf18b7441c992fff848a82c7414260ac30f618270c10fe17e30f75827ac10e60a7306a585cac1ad61785072682934192a1775067a8230a65ff0b1d0509837f417fa17bf069185f8c13d60a7306b58eefc12852f7f8577823bc12de2d7e9dbfc2004163a0a9904cc8f98c131d2d7f848a85c344e8e0a8d10bf85f141add217f9a3f8e9fc7462367f9c3b89f7c486d3a7f848a87c1478fe092318b34f1fe16de0e2318b34d1fe13120a13045282a942d3e166f0691891ca5f7f0b3f0b9f8d48c5f013bbf858689d1a577f0d5b06dd87bec186209790ffc82b524b7f098905098b2fc3e861e6b0fd98202c2fd60d1b05a48c4fc3e2532bf8fa18d8fc63321e6a965fca89c142534bf9e5389d5a497f08d30ff14e2fe1c261edb06ed8b9042e360a9b059982a9c55c53b3f86c487bec1bf60a9b06cd8376c118e2f46929fc36242d520ba910c14c4fe122a09e51f1fc2bb410652e3f85918a5ca6c7f1f4304198ebb43cd52a3f84c487c0c11861e6b04b587ecc10e6080b048d82d2414da17529fefc2c6c3fb62b23041449f7e2e3a0e130fff8368c41ee240f1bcf8200c14060b930f7f8b37c1c3d21df86c485a243db6171b0fed85a1c1b0e082906c6827b410592cdf902f8dd7c157e2a670fd1825fc17e21689142b8376a6ebf0915058e8284c12aa2a6706de87ef43f460ba30fa1825fc3e260d6b05f8829cc2d12098b04ed8226c1376245f049787c0c104a37870fdf4917e122a0d79042c820941a71205f848a832b4585e097e9bcfcc3bc10aa31ef11cf4ae7e3d123a1f0b4448e7e1b120e131d4f82eb42f5a32af040f8a99c3f460a7f05f88da7e2d1221e704164ea7e1802171d0fff8fc7c17321f9905278b0042d4e089b0687835ec15893f1f9cd78a87c58020aa70f538369c2e360a9b06cd87b6c19360e3b0f4485a24541e3a1f1b0f4f87e56461e7104144d87e54ce1fa30ff74e87e4bde0d88950fc24543ffe0c1f19338b07e14260e130fff87e8c1746167f0f8982fc410a616890f6d85c6c2d0e0d87055387e4c186635ef86c6820b24bdf3a0f1d404e7be3d5a0cad0b9f4c7be122a171d070987ffc2f860dff068f8f3bc195a2c2f05bf4f3be54ce1fa305bf82fc42d12242d0b624c3be163a171d05098384c3ffe25af0be18264c2f2e0dff1ad78c5bc14ba0dab0fd9879ac72ed316f84c483624163a0dbd0fde87d0c3cd61fb304058292c3f460d1f05bf82fc42d121edb0b8d87f6c12f616c5057285f9417ca08290637830a42ff208d105a44d6be3d5a1ebe92d7c92bc735f36af0fff8a99c3f46167f0556822fa6d5f09150f56832b4585e173e9957c24543ffe177f06568b0bc14fd24af86c48384c3ffe212f06d682eb4109e177f070e85d1c15360ddb0b448207c17e23d01053f85dbc122a17c51dab484be1802171d1c1782e643f320d0f1a1782fc42f1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3516d6965228a931ee105f085b02b2930e23212485f8a92930a9b38a4c2b1c3e4e5f88b0a4c36241c260cc7056385c6c15360d47061d87a9c64c2091d2d24c35b412da276104145c9261cb20b03049e589266a462458a124cb74443997c498f358ce12b8931f03063c5b126142617130b4b832dc7b9a291d13785e126180236bd3424c5b8490930de10b605c12669da3a5ca824c25641ab217810fec82972bf13171d2dc48e7dcef130c130f3a825d43cfa16bd04ee56e2665ba171cb5c4c2c7417c617e30fd18cab2c71308010bb0823842f015d89b01085c0c6f4d4d898400821ac4bba09730bb0823844fb959898b8e8384c12c6166328c4c27743e461f92a0c4dba2411ee0b2d04df5ba26125a172d067b5da26151a3b6cab44d6fc4f1120b0d118882a6c19360ddb0f4485a2499120d891ea382b5442863592a644c36242ed2082915a387f6a891317d9063e5e226122a0ab325845a22616d61f42a444ca7441ad570898461942263e861703165f5022614261e6b04b587ecc10e617eb048d87c4c2e065750bd84c5c2c3d962bb2b584d23c415a94b098b5f8b48c2d1e09150f8297422fa1317a319f457426193e5109102185d7c8a12173eb284ced5c486d4509859f832fc6a462fbf2e00524262e0634beb884c377413b95109b70485c6c3db6168905f882fbadc130d890fed82cec10520c010b8e87bc413da168910ef87b6c2e3608070b438361c1a4e0d8d0fe6879f488120a6105da510262dd221213878560261b120a8d12fb88eb46c4e0a9b064d8376c55463d470f2d8850c662157f1849b9f74476ae0be2bdf8dfbc45f2d5bf1854688c4415360c9b0b6d8376c3ff60a07068387a242d1249f110e88aa8acbe31f431af491a02f3e317ef0ff79a7c6125a3522a4f8dfbc4e3e30c010b8e85b042cc27830bf78c30043f020b211c21831d42f6a1ef105f88a83c69a62e82b578c7ffcad621f2cb978cff7c1b1152f1840082c743daa0bd5056f8237c12de0d23049690002c9e3091504cf85a7c1566092d1a3f523c6781e0e12b878c5f943ec550f19a078384ac1e30a130f8985fac7f8e1fb30f358809aeee3092d05f185f8c3f460d231d23859bc12ca09ceb9b8c3624122a1749061482acc1b120915070987ffc92620ba50b54835942eca08e504d487a243db60ddb0b8d82a6c154e0d5b054385d1c3f261ed32b98929c42e0a5bb10517529c6a4e20b0d0598549c6a0e27bb1048a87ffc161e0b1f0bcf8217c2cde35630be28267c4916169f0691824b42fc55071848a87ffc13fe0d2f05778d58c1afe0883043f85f14125a2446bdd8daec4b7630a8d129f5aec63ffe16ff0f9b8313c1bbe0a2f0fb7824543ffe3c270be293404dba20b4d2b58926c43e5969b1864682cc293630a1304418230c3cd6096b0fd9821cc2fd6091b171f87c4aad630aab1a1385aaa8d63080104c482454163a0a13119089a8410860b490fa185b9411a21e6b05b587ecc2ce60a4b051585fac3d9617f90f898365414460a690f71834343f7a08cd05d082ad2ae636b311ab18390c16620b750b465acc63ffe08bf048a894fc161a20430f8285d7c193e16bf0b4782454186e0cbf06b78922c2f8a4d00a498d3f0419c665d136e88810c1b126a310f5487a243db60ddb0b8d82a6c154e1efb2e185a8c6151a3b3f068e82b541a8e171b05539b0c2b8630ad53618d50443d12167123e895f42c8630917049682c5af0631e75063a85cf43e6948318400830d41a066c21046185e0412d608d90439829ac5f4d57d18ff7824b42fdd47d187098ea043fca0a9b0fc98251c2e8e3b8eb1e8c79fc125a17bebee8c38dc125a0936b6e8c7ffc2cfe75d1849682efaaba335d10f71597463ffe0b4d3d109a244faa20df105f89734415aa0ae5060f9cb442ce21e8904ed8226c127664d107099a344b84209330fc95cb461c267ca1208887e4c16da5b10ae68c7becd9420a9b0b388376c3d1164d185468a98a89a30a130f8989fa4762568d1b3a883054f94216710f4487b6c1bb6171b054d8316c1ab65690aba8c288c2ea56751870987ffc3f2641110b3887a2413b6089b049d97084117d7d51870985a243db609db06ed85c6c11360a9b058d85e6c11f6168706c38291c1a4e093b071385e9c3df61747056a82b94e32238bf058690944c4a21f93208882db4b0a16251bf908384a84a30e1306d1824cc3f26085305b6838743eda09cd3428961462ce2311cb428c30042d82771105098327c197e16bf3ac8879c497221ea30b698380c74624d9104618abcc3cd54b91848a85c742cba1f6305f285abc160a084326c8ccafc142575918b8e85ea49322165d0fb187d143fa20960a4c8d02442e3971918fff85bfc13fe0c970f9b8313c2f3e0ddf3348822faad230d912a1059a46d5221fff246085fb46bdd6a91848a8384c3ffe0da3049987e4c10a60d8d2c4885ad43ec6170d12df82f94160a0baeac48c5fb43f9968918553887dc2e360df13048c7b6c2d11409184ee85d8c12fa0e150b6882582ee230b6d2d8885a2413b62ff3398856c4618020df105e691082e6230c010b8e87b6c13b60bdb1c5f85c6c11361e9b044682c6c2ff60b070b6087ad4b0c209dd0f9a829f42ce9411186008384c9bc216890f6d8276c1bb6171b044d82a6c16360cbb05dd821ec11f61fc70553859ec2f4e0d5b0b60990443f25541185468e2fac8231fff36f0822fc18020b6d30089788414c20c30b008c30041b12171d072182aa43f220ab92f10836d414c21e6104ee8310c140a0e151a1785a14154616d3055e82d12dbc31eb52f105378618020d89070987ffc1be20bf10b60887dc16361f1b064d87e4c2e36089b054d8214c3db6173b0f5d8381c1a8e0bc7051382e9c19f61e89070a826c43ce21ea905548307c2e3a1fff07218387464c21f6d06e682c34c0c2088d16919618413ba1ea304ec826f463e63a31070187a0c118609790f35825ac1ad61f390fd9821cc14e6094b0515836ac2fd60d4b0b55827ac3e5a7c613f309c584143e6660b8b0c2c741426) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29a4a7dcde9a4462177b9842183832af73080104c482f442fa20c9105488c3f29773638931dc82ce2a773092504f358ee6b3721738a1dcc2c742fb2084312c0829729b7317f90f7c89f041cb208b8a2dcc2a34b53179b98bf09dd62b37308010b8487c24134208210bc0586e610027ea9058e5fae614261703052982bd29d73261d16005dae61a8e17470fa385c6c15361e9b058d8376c16b626a2a95cc30041b120b31069882b4410c20829055482222a9730d032484592e6411a1e5aa25cdc2e4125d78b986c48384c3d4a09a5056a5c2e61b7652690bb2919a281730d890ba485d94d6116f3984008262411e23588ab9cc7f04127967399bd385c0c14260c7336108a69c14e60983103358ce611860d033e1c5f4e6e6e25688ae9cc31b42de96d39840082624122a1fff0b4087a043fc208110608828441c220d4904338259c17ce1fe70f8b8325c3d2e1797070087e243e0a7438ad1cdcdc4f1116a399a89834c43da22802a91cc210c5b92348918335f0e614ba098314d25b0e62e0673a90f895d0e6a0b20d61206c82264122a4039071682acc104a27572a148245a80730915055991f6411aa2c011b0c82c74521673d8a3ecd4764142e0915041293764f3b173d984739f764c7b30a5d37ac836aafbb317d905c18c08c3e854dd984428dbf411ce68d92ed491342f3b371d9316c9cb644ead49d99a0582b9ae3b37759053354766163a0a1306e29ab6414ba0dab0bd587ecc14e61e6b040d9eb66118639a70fa15ab66c1b20a67396cd0b64794e62d98b968245a85b30a13048985c0cd30208c304b5821cc1b96082b300c8de1c126968d9848a82994b8921f031eb1583661c4a1ee6a06cc2c743e3a0ddd2bac5bd663f661e6b1f205dd66e6e25bf0abacc2454163a08992aac838b4156608251cb38230c3cd60d6b0fd9829cc145609eb10b382452aab3171d06818d864ccb208c304b5821cc1096082b2b2c8dbf46d020a9b068382b1cd0b209dcab2cc396410f16659848a85a546bda62590bf58dbf43f661f8b063c58966122a171d1b4082a6c1a0e0ac704ee82acc1186096b0439820acd0b30a171c21820d43de95059848a82094bf314059854d8326cb5d15f99858e956646bda17eb0ff58206c3f660873053985a2c3f960e2b0bd582ce42e724d992b7482972db3316ad2d4c53666163a083d2ef455666142e08991b0c91fa4163a4119394c9da642d16098b0fd9829cc1b560d6b101382972ed330b392b4cc2c744eae0bbd0fde8f24ab53378491fbe925245901729987169c0641c064f1904aa8b004154e09a72ff485c6c3d3608e70f5d85aecfed2399d0b5c836ac2ece1fb306bc85a2c10b21738a78ccd86482324e192d8c87ecc3cd65088ad8cc2c741b5617eb052e9f46413160a7318135f466163a1fff059c82ef43e861ee704b58389410e60a670b818372c10561eab0b9688b4a823336fd04428239c733a7f68a70cc220c2e06176734108284c1c2617eb18b987c4c11ce1ed32ff487b9c3f260be50fb282b54f2d22793321859066180217650fb28fd8458220a9b36f45c066163a71e904615806613ea698105c6824d2bfd30c010f538a42c15360de10b708c9a28fd30b1d32f48230c12d60d6b0439829cc1056098b0b9c977a61c7a1ef4b6f4c326c12620b310bd092122cbd30b1d041e85ce4b3d3168b1a138262a93d34f29048e5c7a63cd60d6b0fd9829cc14560dab04c582974167256e9843e82ef41c1946e98b8d8221c2fe95ae9860082b8413c216c0b974c2c743cd628310400879ac1ad61fb3053985ecc13160b390b9c87f64553958e984c58fb34426148e98581839645e2150e9846187d0c160627c0bfb4c2c744f820a5d0fa185f6491115769bd34820a2ced308132db48304af6d30883057a56da62e3a0e1305318798ca311536984ee8318c3f25436984c4824541b5617ab0fd9829cc19960a0b1378887e2f2d36169056a836241c2608e505d489e32c2d30e13057d837ec2e360d9b05538231c3f260b6d068e519a63f220b78bd34ceb8c1c255a6986b6821445e4669b0b934c9d1c4759526986c4830ec3f760829040a87b441c094c69b4488b002e8d30c7b0f3d87a141c89446984059baa43f667f28b434c5e0cc8414869840082624163a09d506ea82f5c2f061f430f3587ecc10160a2b05a482bb414195ba9a5d487a22d75308850b9752ea67c3e0d88b9d4c33cc537a097304c185dac3e855da998208d7a462e54da984008bbf42fb224d3059c8decc14b208a10670526a6163a0aed1f1f823442f7a0d0cbf54c2a642d320d38b754c2c7410160a0b0fd9829cc3cd617ab11e356aa62e5a0e36b554c348c3dc54aa98476832d43d9952a986c48a0b464c209ed05b6820a2d9530b1d05099a2a4488208c30f8985f74aba217eab454c79ac1ad61fb305398db4c13d61ee2bf94c79ac5f015f29848a87c14ae514f2986c4969241c255729848a93084104a6b28bd94c20a415e216c0b594d4ca41c6d4b2984da85b02e6535b89060954ca6122a5549044c900a4156651293014830dcea92365916a987db4126e1fa334e48de042d995129a094908a4186d4129858e835541a4a3877056b8348c2fc616eb0f7587ecc10e60dab06a585cac14ba65010bc2508a6c05269c90fd98292c2fd60d832214550a6794e3c271be8510a6122a4bc92ce489bf4110a55c91a508235ac053170d13ab500a618ae68c9286483584186e54c92b6489acc5dce69c90fd98292c97930d832ce489bf4110a08d70bec85fe4ab9234bf060691a02ab930a13048987c0c42460d42ace4c5c34426d69c9858e87c2c2d1616eb0bf182f8c1a461fbd06de8934cf8920cd8ab64c2c7414ba0dab0bd587ecc14e61f0b0b758206c2fc60d2306118f10479e67c49066c8b2caa993170d175b593262d6a1eb504ee85cd42d8168c9848a82654da9235eca864c2c74161209f306f982fcc2fe61fb30439829cc2ce60dab0bf585cac1ad60d8b052e8d7b416720bbd06a18d8cc3e856d498bf58b1a44a157549a2a483002aa93) (ReplayFast.packedGroup 6 0x4114a9cac200413120d433624879ac1ad61fb3053985ecc10160bf3334a5e65610020989048a826546bda17eb040d8286c3f660a7304b9827cc18e60e0b334ac7c24b52a1708bd4ac7b4480f15a958fd885ec442914a95b79c85c22e52b5d010bf154a5615720804b14ac2454142617eb101891a02d92b0a85263253256163a1f850bc283564ca020a5cbc4ad0054eff15895869287a242d1209710f389cbc42e361e5b0bad82fec1c0e0d47398a82a6c19362aa338f89ac5611aa0a5522625cc5618761ea725428b004c2897d158fff9b4e4b22a7ce51021824b4151a167ea28ac88b469fa57b8ac8ac7ffce22a45450b3f5c456dc2a7e153cf2584564de24bb8a08ac9bc4e0917e15902185f84dd116e15ab0a998548a8a0d36ab0ad15142e2d6615bbf28ff0c43424d453aa295fc44086092d374485e3c2dbe097f053f82dfc1b3e1f1906e8935944bee0a9b064d8376c1a0e4015349296d92802b1755160088eb42d122b4705535df96cfca45450b6f59f96f7ca45450bc75ef96beca089939f2915141b3d73e5a8f29151416fd63e5858e8284c2dd609eb0fd9829cc1b5617eb06b598ce43e8579e5baa2827ac14e60d6b2a5c8230aa3cb7ee531729151412fd7ee586c48384c1b5a0bad053f836bc143a774506a387d1c185e171b0f4d82c6c52a562e5ae728810cf9cb3c273aa257396e9ca2c012ff491d92e9cb48e504618340c2e0634bf0b969dd94dd1148e586b59a7c414e609eb26a29dd9419ed5f6584428d8f4ee8a09aebbb2dcfe41c4a79f1384451d96135e69f1384456d963ef23fc310d09d514125a44653ee893594e7f20e250ff753596122a0b1d177e8220c733a63450461879ac12d60d6b0fd9821cc14e60a6b048d835cc13164a65069c8396414ba4da92d32c308c14ca2972a532c2004163a0bd90bec85e0414ba0bc107119c92298cb0915069185e9418b20b84a232c30041b1275a506aa92196d1226ba506f887bc42d822a63041487f6c1076171b044d87b6c15b60c073f7887a22d74b0e130b448a0b43db60ddb0f7685c6c15361f930fed94aa2eb4b73f91b40831541c4a0d25054d87fec3d0e1787056383634ed4a7ea5860085c7412ea64c90f3a5da96f54a08c3182085c0cc1e17aa5860082c742e3a1e6b04b5835ac3f6608730539836ac2cd60a6b04c591c9413ba09bd1c21859f414fa0a5d041a87cd42f9a0e23068187e0413da7249049e8d20c1ab216cea392c2004163a171d06ee85cf414ba7f6913e0831d42fb208b5069c831f41b820ba30537983c44952086d20445a496ab8a3fc33aa2824b4c04a6a45252298524f58a77f9054d838941a4a1e870bc38363414de0989048a82c741a466aa90f6787fbc2f4a58250f8e82e8c8d6244d105c48a8fab04b0b1d0b8e9fb1413ba0ddd31ec5809618020d890b8e8384c1b5a17ad053f834741a8e1f470b8d87a6c1b0e0cc705ad94a14d3627ec50bc8827742d820d350f5a831d2ab8b0d8907099c7141b5a0daf068e8fdb4712571c5bbfc831541c4a62c50f975fb161802171d1c21859f414fa0b3517cb830b28d8b3f9d32625eb161b120c5106429a6c4c8326cc510e858b1671262bd313a388742b98b088514c35b3162e9227471b945d316f7e20c00aa62c7cf43db164c59cce98d12898b0c010b4487a2475a208510bc885b0416e216613978831d42e360bf51ef95dd16d3e2092d046187c0c160634beada2c7fcc97716b45991889a84a88a5f85111158d1653da35ed24749fda2ba8b0d3136a2c29842d814d458b969d5162fc60c2307118d2fa8a8b092d32845e5163d125e451507828ec3d361f0706ba585161b12091d0fb489e0abc8b16890f44830041be22a0f0b6087f6c166a0e2123745a9163d4e7444a522de6149d0a2c01055387a9c2e360a9b070382b1ca509744596009e212a88b34fd0f398a3f4434178458bda879d2b08b171d056387c9c73ee5b8904b18f37418257f85baa495612bf0b09891aa083544970a225d17ae8d8e452820b48adc2c23e41b296b859abe82d22970b080104c485eac10d60a7304b98282c3ce60b4914a085e02ab0b0d0738a4596163dda09ed2bb45e616111a61493c4293a1415360d072942586161c2609b30b5987e4abd0b0d1d13d0820329d0b0c9b1b2c82a6c18761ea727948c982b50b0b7707129dd62950b0d252dd45ca1618b21fb8a942c30042e3a09750f3a834d4166a4b2904ee5d2163d6a16c0aa42c202c4b261fb31d495e216187617470f53927a464c17085867e94216122a7b0527fc89bc417d2080b070587ecc12e61e6b050d9fee2f60b098906428cf74179e088334c08230c1c5242050f355741613126ff92b028d7b42fd61feb050d87ecc10e609730fe5838ac1c160c8519ee82f3c11067b690f7a87ca4d809560584c48321467ba0bcf0441833f4118669810f3587a44840b1fb30405828acd80b0b492602c210c11a20e0caa02c2454190a0bcf0baf8237c11061ead045682ddc19fa0adf0fe282acc84f16ff9b2fc93fe6cff20b76bbfcc2a34e4d25808b3fcd4fe419fa4bf939fc85f842ebd4bf98f5685d7ae7f377592d1c54fe6135a45b90baf50fe614260a2b071587ecc10e61e6b0ff59eb62cbf359f90baf517e62f620c6d0626567e6122a0a8d36cc82acc184a7ef920fcc5cb411bd7ef9a57c85c0c19fa08c304b5835ac10e60a730415827acfd7217e2a57cdcde415be08ad16a9963e46d020a9b063d879ec3ff60a0706838271c124e68f8ac7cda124180168f985098edb453160cfd25bc8210c3e861e6b06b587ecc14e60a2b0bf5827ac141a1f1306e982f8a96f32bdb05575cde6a8f217eb0fd9879ac19fa08c304418237c13120915050987c2c2d16174b066587f2c3cd616eb067e87d0c2fc60be306918274c19b21f13126987fac10e60a8b061c85be41b2a1e650b94974e284f3352304615f1e62cda1752ae3cc21b418465079145682132a8f30a130f8985e8c11da7c610566824ac14e60caaa83cc5c0c10da0af4a03cc5d9410517fb985098230c90d2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd89070993ee446220b33197153eb62dd60deb05f587ecc2ce609730bd98362cb6894bad848a82accf3c953ad84f987fcc4d661fb304b982fac2fc63c331b69556b613120b1d0f8485c242f62177105a48202c3f6616eb180c82f8c14ba0dbd117853ab6142657b9361c8ec72cd5b0ca3045194da2f55b0c010b8e83744cc5a0ac105cc87e6412ae1f0f06a78233c14820b4105ae833743d1e0a8d1691824543e0a70d5043b85f84ca5a768912fb8a62c153608db05038341c138e1f272596838941a1d4b2d91d68d89c4e8e0b7104c28390c1c1e0d0f05f88a9b43dfa7844b296c3554b259452d8b44890b41989592d848a82accbaaa0d6b0539827ac17c60da306878d0bc17e2178f311a8363acc5b09892e16825242fae0cb704db830dc151a2d23048a87c149a695c2d8600824542e3a697534e685f543faa171f041f839046a3a1f5f37e685ddc3f8a09150f829c352df9b0d890bf0831d45eda0e0704838341c160e0d55064285c6c11360a9b0f4d87f6c154e085b06ad85d1c64c20bdb048e87a243d5237ecb4e6d1d341b8a2dad20669fb34e59941cdb6468f902fd9b1eef048a828942cde1f05336655b3610e2347eb366c5c34491666810bf156b36115e271d364687d0ae59b50cd048a87c14d99942cd848a85c0c10ca2e3eb666c5c34c7ca72953c66879dc144a1676bc66c38941a4a0a6eb466c3004ba6a4d752e2a54336122a1f05306a5033614261713048a87c147b9a6db52eda87bdace9b0e2505f751d36122a2d230f8298932d69b0dab0bd587ecc14e609f30b458282cc2295d4daeaa88684ec994d4d8bd58a572ea9b0d4331c487e0c8a9b09150bd9831cc3ce6223d0fd9829cc12e60d15057c87e2c1036086b185e5d9363cd60d6b0fd9829cc1b56098b14ae5a936100208a1055083432a49b48e9397458936122a684d064f832fcd7a96c4d8b7285bb2989b080105e0827041be9644d858e85ce416720a3d2b4c5a136151a468d06b085f84b1f20b1b0f8d8326c6cb22d530b8d8226c15360afb072393634122a0b1d0509837f417fa17130bdf87bdc15665394a6c6d16345b5a60d532c6dcf5411ed458d84c482454142608a50b528267c1566170d124585f8c17c61fa31d238273c75fa40b9118851a36122a608d042f82acca51a5cc5045754a363ef2688d364689c7465a55c8db0da9acd2d91b1e6b06b59d2363f660a730bd9836ac1316588db1c48a572d11b7b090b3989c7416d632d2b046c245415665b0cbf86c2c74142608830b818340c11721f13052e85f6441455b0d858e8284cb81a0bfd0bfe8f7343cd6096b06b59b6d43f660873053987bdc1456082b04f59dd642fc60c850bdf8348c1c5e08ef0b868287cb12a3d0105ed8b90415361e9b0fb68c984160e0a0d0fd6822d4f6d20835063a57036986a7bf4b606c5c74123a082d0be68351c168e0c090404859f43f6a171b044d8d6b413ba1707064389f42dfeb4e85352282a6c11b60ddb06839ac52f7eb5d7520fa90fd41212775904429cf543d5d43f5ae629835414ed5df5840085c34baaa3ce331f295a6412d624d3059c821cc1b82088b06e5820ac91e941f584008284c2e1a73d52eaa8f38cba0263e52a5c879ac12d60b6b0fd9821cc2ce60dab04458372c10561eab0f658a574beea0823052995a6449a60dc1247ac5e0419b209350450837d41b725238afbac200413120915058e9e5d4c1e20c3d051e87b941a722f8304e09fe041bea09291c5383652baeb17e30b8698f929aeb0d6d05fa85e4443a25d45063a5e5d66492352cacbacd24c3e256975848a82c7414260ac30b6182c4c127e16bf293a87c14ff6a0c85069782454156616e304f5829cc1ad6333ca93ac24541b8a1f05048a82acc2dc616eb06f582fac3f66167304b985ecc10160d8b0ff9984541bee0e25048f5fed6122a0ab30b71820942dd60deb05f587ecc2ce609730bd98202c1b161ff3308a9e6e41bed7db58bf885b02bb6b0e25050f5b6d63cd60d6b0fd9829cc2f665754a2dac2454936a2131058a88f72936b0915052c8fc44ef2961b5858e85f6417b20a5d27ea8ac941b5576b58bf182f8c956a3f530bee87c4c13a60d42a55ac2c741426168b04c587ecc14e60dab06b58fd4c7f660a5caa5ac796c16b6171b0f4d82a9c13f648b5b0c282b52e16b0925060f542d61b120d19050c820a2fe6b0d8906a387d1c2e361e9b0fed82d6cf4aa0828bd9ac300410c23090b59ac2ce47bba2ee8b99ad6ba46c1d5335859c85ce4744217d927ea574d6166232cd2e2a534d6100209890f98822c419620ab1055b836dc12021f010bc483124d65141358400836ac10d61fb304b985a2c3ce63630b31ac2c742dd60deb0fd9859cc1b560d8b366a82972c46b0a130bf182f8cd7120c233e84530d6886a0b1d0f398cb245b394435858e85ecc3ce61fb304b9879ac2dd6086b05f185f8c7ea617dd14c453f5610020b1d052c83964670147d584428ff8c101d5bd58b8d98f52d7ab0ab3059f9cf562e1a248b3aa258f561802364706c45f75689aa45d4aeeac2454132a26f1148e97552abab0cbb05dd94a528bab0989048a82c7442622ddd05398282c2d960d6b137885c243e121f71379c82d242f661e73069487ecc12e60d950b45821ac167217390bec85be477656cd58fec82ce299ab08d51600992e4126164d596d69835289ab09152d2a82a5417d24369186e5c356122a7b55306ac5c34ce7270890f35835ac3f660a732baac202c17e6098b308a5ed56132a35ed0bf58206c3f660a7304f985a2c18e64bb8aeaac5c34e1116d558b86994229aab1efd043a5d5561802171d072185a9c42d65fe8acaac7ec44bd26e55058e85f8c1c460c23052e8f3cc51d16e5586d585eac3f660a7304f98282c41d17a558428828c2b4ab080104c48b7742e121f090fb8820841b626b84ae2ac36241a3a2d6906a387d1c2e361e9b0fed82d6c1a620b3105688d822a0ab080104c4826842ee20b3905a4894742d1577958400831e43f821fb8a3cac5ecc18e61fb30539827cc1416) (ReplayFast.packedGroup 6 0x514305ce837f42ffa1ffd065b822743d3a3dcd0f35825ac1ad61fb30439829cc2f66084b06e5820ac13160a8d25a19430c5aa663d0a861d1d0c1aaa2bdd0642838bc8b6a63890f7b98f44c9fa69dca3a1dad0c3dee5db53bfc5ad0e2e5a17bea5a1c200411aa2c0112fb82a9c1536171b064d8376c3cb6170d200a82cc43dee1f1131c4980645c1e1ef4a8a1c3744d08671610546827ac14e60d6b0b8687d0c11860d8907098210c10de3bdd11b58961cbfd20d1d048e8220c1a5e2553043f8796c125a171b06bf87f6c5da56843a2ae9100c2eaa08d5160082a9c3d4e171b054d8796c3db60c9b0b8692e0a8f0708c318208340c2e0644d0a5c1c922ca2ba5d83054697fa4b59a65fcaec1c2004163a5d5521fc95ac43cd6096b06b587ecc10e60a73064582e2c149609ab06d5859ac19d617eb068d8222c10560a6b0475835cc13167b033781824b4fa2a6891054697fa41a620a7707288210cfe1a295d2cde8328412724a650bec85e0411720a5d071a8a42412796f038fff87cb4b3fa0a8d2ff49187414ed7b0384008284c165a172d31c490734a49a0b390b9c9d7f49c0609130b819a40c14021fd9066c8218cd951690384008284c2f020c39051087f04c8da0df5052987b8a9c07080105098b2fc3e2652030bc0830e416b20ba30b9187b8aa4070801058e8284c14021ea105d0833641a1a0a3d06e987b8a8807170d05469200ab0075a65048a5a00e10da3130a401d8bf42e5a169f393698e24baaa1e6b06b59b234a49a1fb305398d8f41b56098b1db682ce42e7275fd0f5785fbc3f9e0b6f05f282894674575fd840094124163965fdbd8489c742ce66888acfec2004122a0b1d04219fc3452ba6afd352685e041b820bc1126985f6414ba093d05718a6846da56afd8ba6823b43e9a4489345458bf6e3ba7f7d064d8b54c1536418912fb835549cb964fd87038341c160e171b054d87a6c3fb625f705ed835546c1d7f7da8ae989f41c0e0d07058385c6c15361e9b0fed85d1c4bee326105ed82474110a0c850fd687db4d11a5d5521fc879ac12d60d6b0fd9821cc14e60b8b05258252c1b5617eb06a5820ac13165a7d0f57829dc159e4a85364a9aea2b4fb080114ae8210cfe1a6a4d325e589f64916747d3d84859cc3f560b6b30b65d1f6163a5d5521fc879ac12d60d6b05b587ecc10e60a730b398202c17160a4b04a5826ac1b5617eb06a5820ac14d6091b06b98262c2e161ecb385e8a57410867f0d275e82d34d5e259bd0bec824e4fd420a5cacdec2004122a1fff12698370419c208a13526936e442026c4ca75ec2004fa2a41893cf883894eeb20c850fe799fb4897a0b6f2c4a8f4045c820a9b0fb68c984d49a1fad325ed31342f0144bd848a831642f4a0d392dc288c4ae17b4f3d3e8a906243d5e08853bfc83894f3e14f3d8400836241c260b4d3578958f414ee3a3d2ff48961c1a3a091d0fb6827b43dda1f93042982db4597e08290fed85c6c3f361e5b0598834c44aa60e51063b829441a1a524d0f6082a8419c1563d85099a7741aaa0e25069287cbcf19a2587355490b34123a1f13165f87db417466a6105e9997c42f1a0d0306ac8be9ad07b6c8d06a196f743f0647dd22a687eccc712588d0fc582ce4826a0cf924da51f762f660dab2c4656f762d160d8b0fd9859cc17160a4b06d5833ac2fd60deb3f868350c4f821f8305c18a22410c61ee2b4eec300490ca0d88b8eec30042e3a6a45252293a14c2920a9b05cd8236c1a0e1e870bc39a3341b1a0a5506aa82214dfea4189206e8277470860a7d0b3e82cd4185a16c10ff882184fe6a0d1d04b6835b417ea2c110518503761802171d070982cf41a7a173d0f9e831d43d6a16c10bc897a142e42096d06b68b0441ae20a313a348abb413da6c0d048e82d8c7719455d85469a574b5520c56b4aecfadc9cba565cb8aec5d5498d1515d8bd9879cc3f6609730f35821acc2d94e5d864d93ae4b6d9565d86c490974e4ba0ddb172082a6ccb0a7dd0b92ec7a242d122a0f3ee8509763fb6083b071d85c6c11360d9b0f6d8381c15b60c0706d387a242d122c013a629f742c0bb7aad0f99821542eaa08d5160082ecc3d660aa70f538369c2e360a9b06cd87b6c1c0e1ec7064d838ec2e1a4d9cb6cec2aa46e8d4d9d848a82c7414264a9d056185b0c162609b70467824fc2dc616eb0fd98202c5a4616bf2c7c91874151a290b06fb821bc4de20b0527d652a7610020989344e87cc411620cb105588252412ae17d7065b824043e021789062497ca2d13b0b1d05099b4741bfa0bfd0b898353c107e09430f35835ac3f660a730bd98202c17e6098b048a832fcb1f2461d0f7b830943e0a6114b68ece8c4d83a651d1a8e90db2ca3b0915208e87a3c151a755506078ff0c104a754506c750476ec3a58f92d7487ddc5a46596cbb0ede87412126fed230ec2a34f1297a1dae0e87ddc151a755539368f09c14ee2d2320fa85f8ab83b2d23326a5b076122a1f0f0b8f9207412ee0c9f061282a34eaaa5acca40ed7fb43d1268912542903b4136264f0aff6dd524193d6fed8f4787ddc573e0beeabf6d45b4d5d967ed840082624122a0b1d0b8a82a54d3da17810fa885fe410720ba1052e8343414d20b49049487a441bea0e3d155a5a7b610020989058e87ffc2d222ab50fac8288414ba0df504948206414d20c690686821f42ff16aed848a99ce4a9da09951af685fac14361fb304b9823cc1c1657b8aa76c284c82da222d3c76c202c1c1644690fd9825cc3cd60a1b1fa3503b6122a17c50f778f4042cdd4f6d866587b2c3f66167306d582daca1d15b6d86c482c6c4f0636590b8d87da4c121436d860085c741c8617d50fea8357411ba4d550faf515b610360a732c74565b6986a3ce329d695214c229516db39c8d3f2c2db370b058e505b614266739353687ecc11e61e6b2bdc8230c1c1644690b818f222d4db080b0bf593ab2e4db17b30639879cc534e1fb30539825cc3cd63da6ba36c2b1c3e4e7328b236c2c741b7a1fbd244487d0ad0db1efb0ba38c984123a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f92abf9c2c6c2e361edb2b8985a24efa61e88a5f9c79ac12d60d6b0fd9821cc14e60c8b06d5833ac2fd6088b0415823ac131659f3bd8198352d3e71fff0b8c85bdca3e7170d39119835283e70b2d27d694eb4986a17e305f192ee42f461fa30b4587ecc6da56af38b4487a2412e21e713be98ad1cfb257cf3937882cb410161fb30b7585f8c17c617a30fd18c54ab1e70a73063998e2291e70ccb3a4685b2aa1e70d2d26c4583ce16363ee70b4487a24e8a608d53be95ddce143a0cd5060e59dce11326a45302e82a6c2e5a092d046d8376c3cf60d0704e38249c10ee178f0bf08390c3dfa09750f3a9d9cc12aa175506d987a242d1216a306e6839147b420d6d05b85d9cea4e60d55044285a241b9a1ef1048e8351ceb267f34a939d69a41b1221d134d882fd41a3a0d470b8d87f6c10521ef11b13832241a4a0b70a439c5cb4a75a4c35040082454c7126b4d2caa85e04ab5a0be904f489bc4a0aa080b106487ecc596173b3ad42837baa7670ba504b2971242ecd7db39cf787ddc115a0cf6a6d9c25bc10e252f0aad9c24543f6e0c251c295e6ce142608432ae487c4ce36709150bd187b94f16541b3ae8282654e5655eb386c485de4f52a0c30bb59c30041b1216b10f448295af567168b0fd985fac6bda59e8b959dc214ba0952b3844c8b54cb1f142b3bae198172f96717b30f3987ecc12e616eb04359ae22c9676b33054687afaf16708ed0419562ce1b120c19048c820a2e1670c0104ba879d4164235e6bf99c2004122a0b1d054c85a643d320b0f041291f52f667169705cb9b4e2d667171d07098330c1b860bc30be187a4c3e9e095f071f82ffc12ba1f5d064985a4c3d7e663305fb833f4c26551338b9692eb2c267091506128245418fe172d0b8687c149759563384928347acc677a3307128347af4670d89356982354176645d329e987a24efa62aa30f2d8256c16b6171b044d87a6c3fb60a47042387d1c541e7fd30ba487aa43fda0a1cbfe9c362410521f6911a382872efa70d89058d8326c2e360a9b0f2d830ec1a626d9d059854f4e1b121edb06ed85c6c15360d5b069882cc4f66a0b691ad65174e1c8616890f6d8376c17b6171b054d87a6c16367ed386ad82c1c1b8e0d31059887bf4cda70c0104ba879d41a426d44b569c2454b0a61fe3055985c3489a616891b1387b6c2f2a171b04bd85b141a3d44d387219d14cb6a61e8922a987f6c94a6171b0f2d82f1c18fe2aa30682832145a461683067e9e514fa295b53872187b6c1bb60bdb0b8d82a6c3d360a470ba382c1c1b8e091d0f7e9914c3ce94553848a87a24950a2a0f0b7782dfc2f8a7653068283214165e0cfd3ba2831faeca70d89155189d1c16b608290f4d87da477a54a538fed85c6c17f60e070fc38351ce3e20d1d0b3885db2e8a70b1b1cd098512c8a70d890fb4837343fd9585386c487c9c194e36c7054d8366c2e8e17db17a357e4e2e3a16890f6d82f6c2e361e9b058d85a1c1b0e0b073f528363418ea0c2d0b9e8cc4afb270c0106c482c6c3fb67b28bac9c27442e360c5ab2c9c7ffc3cb60d5b0b8d82a6c177e0b1b0fed8376c6c1e7d14bf49d75542e1a248b28ae879ac12d60d6b05b59970cad6243f90fd9821cc14e6167305858322c1a560dab067585fac1a36082b0b95829ac1236098b0f659ec4c86260b553666838b4ae266363057b9dc4e1c4a081eab89c7ffc2dee471387128307af6271f5529899cc4ce5465362b989c22141b5d53138fff82214175d4313848a87ffc86c60d9505d295f8ce54659130b8c822642ded5913860083624122a171d07099c78c175a17ad057b829fc8026081f05f885a246d3e1edb04ed8368c2ec6171b044d87b8c4b7e0b1b06c38331c2cf61fc320e187e943f9a09dd061785dbc15b20b4504b89d2143e7d401385098394c3dc60da31b4f82fc4103d57e3840082624122a0b1d05099b554e8c61f130b81859941ca60b5305a487b8c19da1fa30666835a414ba17510bc0828d4ae720df4b8f1c362414261fff25b197a8c175e167f34489e884183e0be505f885a243db60ddb0b8d82a6c3fb60b3b04bd87bec15aa6f63165f87c4c91c6083312df87db41852216304145238e163a171d06d18b07c138a0a5d051c9c422dec70a1307098244c10a60e530fc987b8c16c62c1f043152d8e3ffe16f729b1d8174c6c775c32c5150d8e122a1ee9054a9ca8c3ffe76a334b185dfc3e7e5ca305469dae2d2c70b1d050987ffcbd460baf393182f8c2fc627df0f8e8208c147a36d3165f8374cc89a0d393526830e2e4c71fff3ae89518ac4c7408905118d28c12b2166d063885e12e8c717a334345518e14261fff04c6859fc3e5a5ba3165f87c4c183e0be505f885a243db6171b0fed82cec2d0e0d87052383634d7455ba38b819a00ad7470989050987b4c122675a305a4896fc3f520da30bf6820b2eb47098906c4830a414520929041487b442dd21f6d26c8997c415c60c3504a657a8ec0ba75c327919cfe2ed471fff0b7b829dc15ee1f77054688dac9d865cc4b951c38b4ea8a7ca32151ca8b411ed7ca38fff82efab9470d89070987ffc1b5a0bad0bbf87cfc151a0a1cac51c30dcf4460c9f0b5f9fc8aa147764d23c15828e733a50e8a051dbf0c16397f23865f87ddcee464f23b8ae8810aee470ce333a69f4e4110a16af0b869ad1443420c850be78e674c68a50e90f35825ac1ad61fb30439829cc17160a4b0515826ac2cd617eb068d829ac1ae6098b0b5587ffc108659fd2cde929943e594623858697532f44716bf065f8327c2e1a7223b39c98f94baaa43f90f35825ac1ad61fb30439829cc19160dab067585fac1116082b04758262cf6056023856a82f943ddd7fc384419493411856fc38bd98a69c74fa1fb305de88b328f870b1d0b458262c3f660a7306d5835ac7b9a0a5ca1e1cc844b0897dc38b9c9d7f416716dc384108e7329b8726f133f65d70e19c63a3127615970ef1da0a12a2e1c2624122a0a13068a85b943dca0b493e3c87c4a8387091505098394c18ca25bea761c2c741426) (ReplayFast.packedGroup 6 0x1f6f05f28222c12ca54b521e198614136616b3055385a9c3d4e0da70b8d8226c15360d9b0f5d82f1c2f760d7b04138326c1c765a3b041487e4418625eb30b6882a0c2d820ddd0f6083362b4770c01072187b44120a0c31062182e44fb6a3edcae1dc7ffc1212435b05869970cce7263e50bf085c64baaa43f923e5879ac12d60d6b0fd9821cc14e60c8b046585fac1116082b048d8262c8bb6172528519ff0cfb860baf2989828bc183e1f6f05f28f40412ca485aa2edd5c4ccb26098906c48245414261fff28519ff0c2e720b393ee182ebca6267e9305178307c10b20dd90fb782b941a2a3d0104b282a6c18760d3b06dd87eec184e775b0414830a43f221e7105a497acc2f5209e5070187eb43e261753348187f646da5775b85098390c3f521ed106f2824143da617d306219480c137a0c38a1add456cd3e61fff238987ffc2fc2170d2ec49428cff86659305d794c4cd4720a2ea8adc5c94ccb60cd50fca839543eaa744b054d8326cff09665b8fff9f16c2fc2170d2ec49428c175e53132ff498614e6e17c5b8fff85f842e1a5d89285182ebca62637a32ff482a6cd0b761852ac25216e1536744ab82dc9bc4dbd5505b8fff822fac0b73a2706a15016e164a746d2f0d8e7dadf370ce3290d53e6ee8da59891cfb55e6e2e3a0e13058d8266c4fee171b06cd8258c2cc617270b6382774bf821f92b6cdc2a343d1d4d9b848a82a544de20be921b4889745eb9599b84e687cd410e9499ba87988972e3370989048a8284c110617430f35825ac16d61fb30439859cc10160b0b05e5828ac2fd60d1b06858212c1b96082b048d87b2cfe360d150532831943e260b490576926a411a20d69068685dc43ee20ab4bf8dc200413120915058e8284c1b2a16e50f729170c16921f1305ee87a442cda360106549b70c1be95d1b848a82654152a0be9270d90da444b9451b8bf58206c3f660a730f3585eac44ba0b4321dc8220c71415e1b8b8e99ab41c254e1ba0519fe2aec3709150f4a9e652cc3750a31af685fac10361fb3053985a2c9a99521bb375835848bd64c1b0b8f9d7ac193d4c1b848a82accf0360c8f3af585a3af037481b049f9d7ac2d7d481bb00d820fcebd60cbeb00ddcfac186e0a17067e824542ebe63cb061287c142e1a40a331f290fe497e65d54b9f5dd7ac6a3a686d054d8341c138e436cb6f5c2cb4952a1f08baf5c2a34b1f22c293436517ae122a0c9904b38255c3e1e0a8f06a78233c15661e8f1d188209419fa17e12b75d47cc10ed66eb860085c7489d60ac1064c836643f32096705478290416820b5d066e998aa99d70e430546897dc1536722aa275c2004122a0b1d23b582a64161e0c8f0ba782acc2d1e0cfd3bfc87edc5a4638530b968263a8ed77d6b0faf85d7c122a0ab3050b8e8c45a460cfd37e55f5ae84d66d6aaeb5deacc16716d6b848a82acc8ad6556b867e85c34f665456ba9359a5ac163e6daab4b5c2004122a0b1d36d587b5413aa0dd505ea82f5c2fbe0a3f058083204153a099d055782c1419fa170d2755549ae1802606b0b8e509ae122a746b06f382c7c2e3e5daaba35c2004131209152435836041c9217d72ed5521ae1802171d2fd5981ae2faa1fd51a8e8bdb2bf570915058e99eac2f3a16972ed559eae122a52ab2b5598eac14ce0c25054698b64530d63ab848a936ac16ee5dab85599b6ae5a4672aaa6d5c2004122a0b1d0b869daac3daa09d506ea82f5416020c81054e8267415660cfd0f8293aaea10a5d04bb55daaac122956ab848a82c7410ba0b9706fb9aaae15660c253955c33f4856552ab84849a2aac5571f0d2ac5889741b5617ab043587ecc14e6097304798282c3ce64514b455d02ac19320c8f0fa79dfe42d1d40aba8159dcac2daa0a8f3bfc85d7aee57672b04b39ff2ace570c010b8e930ac15820d9905cc87e6414820b4105ae83374cc56652b068782fc41ac6342eb295c7a3c151a768912fb8a62cb0a6362711d682a6c4e8e08db0b6d82dc454da0e09040a8a5b2cc570e430f4782a344bee0a9b067e9c8ae3ff60d0704e387bf412ea0d8f33b987cd29857642b0671833f4fa71642b860085c742faa1fd50720920ae3ebe351d37e6540ae2e3a16dd0f6e992caff971fe73bfc8285adf9758a33d5653f2e1c1665c304b98286c6bd947cb86d585eac3f660a730f358206c6bda5d54b1e5c30dc142e1f77055f828dc3d1e1f5f0f5f82a7c1c2e0c9f0f8c824543e0a09152e6582354110a0c850b5785f3c104a5acb07169dc8cb5d20831392556b2ec0ba42a33ed9988d42dd61fb30bf58346cf3655ccb86c485c3496961755160082a9c2d4e1ea706d385c6c11360a9b06cd8796c3db60a5b064d838ecb5d26fed040e834c4521652b904e885d244e454b4bb3a68b48cf4960e2d39fc9492c1ac25ae923119028c163616af0b8d9ff0cbaaa0afb0be7879ac1ad61fb30539836ac13162b01059c82fbcebfa0be519d1835baf497605d21519f6cc784e6234b925cb54c4085524bbe9c90164d0d9424b861d82aec3f761efb1e5694a52e8970c3b0f7d87a9cb16648b4bc25c245414260d950f7287c4c3e060d431c5e89f02ff1726a113789be2e122a0a133b26923cc11861f43182082e0cc716244106a991f0c56f1638b850987c4c8ada44d0aec5c3354ab0a0a9b061d942d2ab171f0d2bf65962ef9e641f2a2c5c5c74b71261853bc489fda93171fff05a6947cc2dee730b0442832142e1a0baf051799ce48f064f6d1cce98d1411061e6b04b5835ac3f660873053982e2c14960a2b04d58212c10561eab0535835cc131616ab040082c743ffe08432cde83284127217d9253285e0414ba1f2d04e082f04e49236012fba5cc2eafe60801060082c742e3a1fff0b869755487f2726d0f35835ac3f660a7305c58292c13560dab06b98262cae267a2132c982cc4d0167ff30b5a87ad413ba16c106ee87b0463060d910710829742f020a2f0f448360c3fb27fc306ed966f4153637a305d75a02e1c0e0b070b8d87a6c3fb60bdb399a5ffce18020c75069085b04f66a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b12e1d879ac12d60d6b05b587ecc10e60a730b3987dcc19160b8b0525826ac2cd60d1b041587aac14d6091b06b98262c2e161ecb33cb9a25c175d6797840082c7414261fff04219fc34d52e69970f899c6ccb37a0bd9049c85f642f020a5d05e08be9c127a1f2d2fba5a65e122a0a1304899fa5c11724dc31e9e5fa5e10020b1d18168e0642f0209390bec82f0414ba36d3049e5aa5e122a0a13068a85b943dca45c31da087c4c6da65ba30b368208c2fb25a7d2efa9abf4b3796897840082454163a0a130fbc9fa4c1a2a73170f898b2fc13ca1fd3352685e0419a20dc10686887741a7173178fff96e8c177d63178bf58206c3f660a730f3585eac7a165d54aa8bc7ffc151a09fea28bc2454178a44bcac8bc24545a460ab30fff98aacb7ce16f72b0b833f4d3e6658b24c5859faac2f1fff385a90f9cd7ce77e72ec582cc41a62170d368398e24f9760d7d112e99b4c2f560e070583829cc2e361e9b05058331c154e08a713789861418266769040996624884d77e78fff83214110a0a2f24e382ebab7cf17192cf35af9e3cb60d5b0b8d82a6c154e685aa1f3c2c6c1936099b0b8d82a6c1b360e070b9387a9c2d8e458aacf3c7ffc19c60cfd24c5859fcc3cf75d136aa5079e122a59670f9f9d59c151a774706a385d1c3e8e171b054d87a6c16360ddb05ad8b6b4c55608990412833f4b04e0af70b869b41c9f9677130f4485a2455460c850442830bc1b5e08831cce93db48f061e6b04b5835ac16d61fb30439829cc2ce60a4b0515820ac1316170b042199fb4897a252cbab3c2a34ee8e0d470b8d82c6cb1f1596786c48384cc44e1ea504d28369419921ec9054982a7c2e1a4a66bb33c33f490e55667b6468350c3f06454d31c49366c998d4a67848a82acc122a0ce3067e82094a3e60d770f8c82dd4da0e0a8d0bf09a19c1c4a09eeb433d969c11aa0c8504428373c195e399d23c1879ac12d60d6b0fd9821cc14e60b8b0525828ac2fd6082b04c5827bca24e0a9b0ba3824741a3a75a78fb687eb4b4f965a7b75387de4180209ef289382a6c2cb60d5b06988274413e20c6122965ba9e195e5d550f35825ac3f66087305c58212c197263270f379929c15360c9b06ed87fec1a0e1e890b44825c4e3e164a7860085c741ab60c470ba3834c4166216d11f568226c13b609070f4485a241c422aa30f4f85db416367d153bb985c6c1b9a0bfb3c1858c9e130a09ef289382a6c1ab6652706e78220cde0d65279a898c60c1636171b0bad87b6c16e21e88a893c376c2d120bf13e8a87a7abc4f080123c19986c12d60d6b0439829cc10560d7304c59313419c20ca1069c5889e5b5a4c2705468b48cb04e4fc6a613da09ce84f09152a13c7f14b04d6427844c9b6aa884f17ef24cd87fbab04f0cfd28f95a09e11324fc736d5963e45aa60cfd302e85f8483116fc78b869ff0a9f8f0ce3067e98f2aaf8f0c010b8e87ffc2faa1fd5044f8277c17be0e410faf8b6b48b8e17770f8c8d474905617e1046a8bdb28b8f09150fe2833f490e60cdea4e3c220cfd8e26f13f5d963cc14157ec7a7639b234ea9a4cc6a763c897411fa0dab0bd587ecc14e6090b0fc58332c13961fcb0f358386c1416081b0b8693d1a998f091505099b23491e629ed299a8350c2d161e8b0fc187ecc10e61f1306d58212cde8f0a653c2553d1e860e0914bba3c36241c260dad05d69ddcaf68f0c010b8e87ffc15820d9905cc85e643f320b6705ab8223c109e0a4f05a78333c14820b4105ae83374122a6647067e82094122a0ab30f4787ab4115a087732c585e3acc8f6d9b2623837141aaa0b552923824941a1d5247848a82acc19fa1e8f2b7585f8499d54c47848a9961c3e66085504aa8235419aa0db30f598b004154e171b0f4787e6c3cb61ebb05e387c141b12091507218209419fa0b750541835e4eaaa0c0f2ac3821dc2fc223ad059882aa414a15587b64697552cb0f0915067182acc3d1e7f070412833f41132521b302e85e54190a08850ffb8303c11065a87043b82cb4d0795a878bf085c344342399d3051879ac12d60d6b0fd9821cc14e60b8b0525828ac2cd617eb068d829ac13160d0f229682fc4b3fa178ebf83c34141132521ab783c24542f4a7284bb83c36241c26095b05ad8226c3d3608470fa38347411a61ea90bb650c1e2e867f1b053289fa2da0f1e73147e99ce2ea0f41b3048a5541e18020d890b5887ac415120a56b483c30041b121fff343d824441a2217110be48359c102e0a9704208232417660a8d250385f842ccd4a07848a8284c1c2679fb06be96e24198e0ac70b8d82a6c3cb60d470b9387a9c113209310642824741a3a08850fb387db419ce29ed3f5d923cca66a6c8d1af685a2c3d161fb30439836ac1a36084b3c258345414ca1f130f6987e0c10661f9306d1892faf3f70e13068b929ecbef662fb066382b1c2e360a9b05fd8381c110e0d470b9387a9c10260a630fc98234c3e46577b2ccd9ddcac5f77cfb393d8e7daf9f7171d2db48798c154e09dd0b8d87c8c2d7a08bd07038221c3f0e0d47043a85fd4139a176d060e57dee2e2e0d2d3b0d91e54f6f5577b87098234c3ea61ff4bdbdc2454c2f61ee9137882fa49b36080b162e8339c110a1fb3112e824c42d161e5b06ad9f70c2e360a9b0b738331c154e405ab0bdd362444ba7dd504f38339c1132088504988796c1ab6171b054d82a9cb5754a7bba369c9ee1536089906ad824c4190a08850b8687d9c19ce46c52e8d8210ce336451b1af65a1ee1c261fff2bdd82ecc136616b30fcf87e4c3d4e0a9b064d963e2af770d89070999aecdd7609093b5d826941b4a1ec92c7c85b8411320b1b0f8d89fdc2e36089b057d82b6c11760d7b3c5c8221413de096306b1838e450397ebb848a826549b356ebbbb5d85f841aed76bb854682264f09166bb8fff87e7cd57658f8ad5dc2b1c9f356abb8fff8326c15361ea730c295e6c183d7cbb8600836243ffe0e4305ba977542e1a5d552ec491f2cbad67ab337c59ff0c12d60dd90b9c9f70c175e0a2f04398307c10b2) (ReplayFast.packedGroup 6 0x53ef848a82acc5a461f0532c6577be122a1f5f055f87cfc3d1e0a170f829659c1c5a0c9f1d18830dc197e0a172e0e82454543a0ab331e553bbe18021fff0fa0823043fc20c670bf382a5c132e1f97042b9fdbc1c5a0915070b822b43d5a17170b338345c15660c25311a8e84cf9660beb04b987fccc712705abfb7c24543e0a736f05868385c891e09150559820942fc216673b338345ae6df6739313754dbe122a596f060b85f5c106e0c3f069f87d7caf8e1ead0bbb9df3c19bd596f848a989bc2e620c6704eb82cdc156e0db7061b999bc3d5a0c573be7838daccdf698f293782a34113252b3302e82cb4126d526f8bf08315ac4df0d8916d698f94b0de0bc90f5b828dce84e0a572237c7ab42fc2698eac37c24542e3a0e13395782eccbb5e080306018280c1726179306cb82afc2d5a70af044c82a34875e57cf044287ebc3f8a752ea1d7c24543f8a552eaed7c3624122a51af0fe48215c1c2e532f0b569a63c1ac21fc529dc9a41aa35f5eaf057f87cfc2d5a41e6af57d2abc839e62273ce787afcb1f20b1b0b8d85c9cac663ec6a557c38b4e05d72afa6578385c157e1ebf0f9f9079ca25e63caa657dd09ca65e68af047f82bfcf15f0af70f569079ad15f70af0716900bae15f171d07099073cd65e08030501879742eba09f70f8c85f84151a62ab32c793b3ad65f62272597da63c2fc20bf6a997c36243f920d97042b8599c3d5a17e127475d4bec712661aaa97c3584b1f20c9b054d9986cff861faf1b1e912e2a25f0e2d2817584be3ffe1f37052782f7c122a0ab3282d98f94a84e1fff0b7b928bc2fc269cea517c24543ffe0e2d0556859fc177e7545058a82254e85f0a132eaa98c5ce8c6096b0f89821cc12365ba2b817d00bca05f0915061297f3a805f42a316919d512bf9f513305f18ed5c721577cf8612944caaf9f091505d98b20415361fc531c48326ca1467fc30fd7824bc6a261e5b0b8d82eec1c3e0be5060283764bad579cfa0f39a63c3d7d69cf8fff87bfc1bfe177f2747822fa839f1fff0fcf8597c16be65b6a767c27dcc1e66d0727a782354110a0c850fd7824bc122a0ce3067e82094fc9e47831cce82a6c3cd6096b06b585d1c3f660873053983474123a0b8b0525828ac2fd6082b04c59d69a9e9f0ce3067e9970ca71e09553f2782a6ccc9e1faf2eaa98c5c87f247cb3d278210c3cd6096b05b58387c3f6608730b3997e3c17160a4b041585c2c125e7f0d33f65f93e1c860ddb06838271c3d12558f0b445993e1ab60c3b14d15e93e1c8647830f35835ac16d61fb30539859cc17160a4b06d585fac13161ecb3f868387cbf1e092f228b833bcd5e63d0105ed82a6c3d367ed2afc7c30047d863a810b6082a6c13e20d5b0b4482cc41a621edb0fc896f52a71f0e4316408d89c153653d306838271c3d12558f8f7e9c2cacb1f0dc52c13827dc1c4a0e1eb4c7c384c3ffe4e8f06c98215c2f6e0dff054682264d6654e8f8fff9ff5ca51e1f2506f385f9c1bae0b0f058f97c3c2f3d528f858e87ffc891e085d062e82e5c3f2e0bb706af97c3c13fd448f858e87ffc9e1e179d0fce85a5c132e16b7052f85bfcbe1f091505599909a9e1f091505599ac3aae1f080104c482044142220fd0bb35ac3eb36e3a310600836243ffe79f70ba087f8412220d11058885f2418ce0d67040b82a5c10820941046485b249c1e0dc52c138599c1c4a09e6a707c2454a84e16670f8c82dd41c624cd50f2d8256c1ab60b5b0b8d8226c15361e9b066d87d6c3e7609bb0b3d85fec108e17c706ed8341c13f61f470f4485a241a3a091d39fb82dc4ee0e50f1056a9bd0497ee0e450ba29d1a297ef54c50b8e5cfde2e3a09750f3a837343e6a0b713b83943c41c121ebd056a85d141c8979f78fff955acc3ee1f37045b8313cee6d61f786008362496ee17310b5887ac41b920d570feb835043e920ac905ba82264122a74f70baa8b004154e171b0f6d9509caa0d74f7848a82094b04e0a57064487b6c13b60ddb0b8d8226c15360c5b04238356c3df63261069882744d6ee50f1056a82f943dad6b77871287b5a96ef091532db82264d2ee0cfd0412986e42d16098b0fd9829cc2fd60d6b0b868979ab2ef0b2d05c75a5de10020b1d36d587b5413aa0dd505ea82f5c16024bb737cd837141ba2170d067e90fe4e76641f904c495214f0ee0aaf0421930143e860b4904b5821cc2e5645f9046f5e1de4b0e08df048e83474b8f21f6d0fd69f184141a17eb0bc187ecc6f0e0b730fe582cac110616f522fc82642976f2c01067e82a9c2e361e5b1485834c4155e0e510b8690fe4ef7165b784eb85c3c3e3e41e6acdbc34143eaa08d506aa955ac18020d89048a982dc2e6209c906ab87f5c18820d410fa482b24104a0cfd04428321419ae1f5705ba8220cacce76b30f6d8276c1bb6171b044d82a6c18b6085b06ad82944645960b7ac1b97cdc19fa7f32af9bc7ffcce6e0a973b9bc7e7c1bbe5916b39bc30041b120915391b824441a220817315582214190a0a31067387d9c16b608830f4d87d1c104a0cfd048e83474acce1f6d0fd685c34da0e399d30519789c3cd6096b072c87ecc10e627c1314a8246cb0060d16b91bc2004163a41e70f6a827541baa0bd50f8f82c0419020a9d04ce85c34ea0d5837840087ffc13020d8106338275cdb561f36bfebc7ffc161a77d70546822daefaf0915067187c14f7ad47d78fff9af5af7af1fff25eb9af5e151a179ea5ebc24543ffe0dd12a8b82a342dfe0c97054b87cdc189e1f9f06ef82accc62e0825372b833f487f25d891e13975548f9656b1394a879ac12d60d6b05b587ecc10e60a730b3987bcc19160b8b05258252c1a5608ab04d5859ac19d60d1b0b798222c1a96082b0535823ac1ae6098b0f6582c743ffe7dc32cf98e6cca6ae7e930421967f4b37a1f2d05ec85f6490620a5ca9abc245414260d153aab87c4c8112086d31315d55e163a0a130fff85e0c3fa60bd3352687b8cd55221b3049187a343e5a4aa9052e5b95e3ffe58270b7b833f4da0e43f927e5975548f96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9f048a87c1415660cfd0412bba04121247d7044c90c7c133e0b2d0b4faba04f966638944c0be6041672173906ec87bbc144ac9812ff482f945802e5811fd3820041b1209cf052c839643dde178105f29092c3e426635054d82f8c16f60da304e28887416d20d311a5495753cb0358f9058d85c6c15f69180fcc0c5a2c1b161fb30b39836ac1bd66b88e4c0c5c34b59989819d7e82214115e29cd5f406460743026fc71d7e686062e1a5acd12459ddc4c045be81a99a97234170647c2f740d11bc12edae81ab66859bb9d0309157840b5a0412ce9f00eb40c36258d021fc9040ba84038d030c0106c4824543ffedc81066082f2410ce1fd7045b85adc176e0a370b5687ab414ae0ab3061287c1419fa533eee40c24543ffee0817a408330d720209fefa40c24543ffea4810b7f8377d0201a481848abf405d10209151d18ae8049dfe0bf6f440c7ab4197e1ebf067e977bbe103171d5a80a020415bae08184fe87f7c2ffee100c040efc04109ebe00df80c24555e029f0185478233ddc01af01860087ffd0e020cc10feb822dc176eae01052b911bc146d87018fffacc0413fe0ddf05efab8042dee1fff34e785f84117db3018600af40411821f974180911bc1c2d8301ec808599bfa030e3f5c806f4062e3a8d010b6e8330c3d7e446f7a80634067462ba00fa80f640417edb501848a87ffc3fc2086704b38325c3d2e17975c80c7c157401d901848a87ffd5c0208170feb82a3c3dbe0ddf0fef87c14bbfde101c0808245342030d97067e93bbb02030cfd0f829fbfb7c030915047f87c15cc01ee018f82a58035c033a314b00947fc13fa09970b5b967fb2c030d4f3da3798063ffe08970b9b85dfc15feba01d90082cdc3f1e1edf04ef87dfc19fe6eff048a6c8061002c20105c08393c2e9e51fee100c2c74142653ff042e82b0c2d860b9704db8357c127e16bf048a82acdc0020e2d0f56822b410fe0df706bf8309413c616eb05f587ecc12e617b3040587fccc7124114f000da63c1ac22d23067e87b8c2dd60beb0fd9825cc2f66080b0ff99affc88de0df6b5ffdc16c1afe0a8d218f54ffe10025dff0f4085a5ca3fd5dff858e9a7fc2f3a0cb7041f967fc3dee446f065f567fe9dfe0914b4ffc2004c3fe0d8128ffc33f4fdfd61ff867e97bfc12297effb37f96bfabdff08253b7f5bbfe1566733ea77fc2accebbd76ff848a82acccf7d66ff86c487f241ace6feead7fcb6b4122a1fff227f85cc42fae0b370f9b82adc186e0a8d22379e5fc3f8a0c56a27fc30041b121fff33bf833041792086706ab822dc3d6e0a3722378295c122a0c2533df59dfe1c261fff29bf82e4c3dfe0abf0546975faa6ff7d7f0fc78277ce67d7d7fb6bf975fe5a46797eb6bfc2c34f666657f23df984bacaff1fff28108313af2ff1fff373f929fc1cae0c8f06278253c2d1e446f3aef87edadcff08010fff82a043fce0c970f4b9d77c142e446f0533529fea4fe17d733df549fe122a1fff203f838b4a75a7bbf33df8275c3e6e0ab706db90c7c3d5a0937071b8942c5dce0a95320f501fe3ffe67bf04eb87cdc156e0db733379eefacf7f0ce335df51efece72536ebddfc338c186e6bbf840082c743ffe6f3f0b6a87b5413aa0dd505ea87f5c3e3e1edf06ef87f7c1c7e0b01064082a74133a08990baf911bc151a431f05bb82b7c165a4cbf06b08b334155e33dd2ff48b00411be3a1326d9837bc4de20a250b869bfe2997f4e8f046f837bc742669f126d989bc4144a50bf0b8695012a17f170d2e8287d0c46d6084305575bcfeb67e1fff041b82f7c187e1f5f3aef9107ab67f533f0b9b823fce67f75df36ef54cfe3ffe753f045b87adc146e446f2c138295aea7f1fff2c9f82afc117e75df31e5564fe3ffe7e3f32c591f7c13ee1eff0f569ffbafc7f0b1d0509940fc986a53ad2a1f930fc12fe08ad3ff798e2490e6475f137892ee4d69a6db527f793eb4ed694c3fbaef9f6cce7bd543f8fff87bfc1bfe1f9f0b3f9d77c2dee0aad3eef540fe3ffe0e2d20e795f7c3dfe0dff3eef9d77c2ded57df8b869d09ce15d47dfb1ef833f497be0e2d39ef52f7ea7be73dfa59797fbaa7bf1ead29f758f7e3ffe0cfd30f35f77ed31e0d612e1d5b77e15fe4c1f0f9f5d77e122a090906129c77c3e2e1f8f0fbf9d99c1b7d71df858e87ffcc9be1f9d0b4b8297c107e0bff044e87a742dfe0cbf067e8f734d89247c30f35835ac3f660a730bd982fcc97720b2d054690c7c3cfd64df840082c743ffe775f054c85c3c191e0c4f0fa785a3c19fa0a8d2ad990c7cb2ed775f8fff9997c192e5826a3afc2c741426080b06058282c6afa1fb30439829cc2d161e6b0fb585bac15d60c730bd582ce4fb867e5f0f8e828f4107a1ee306a18274c10c57e5f858e8284c14ba1fbd05de9816c3dc5665f867e9609c1002098904088304414220be70ff385e5c142e7b33058682264863e0b17059693e7c122e62350b7587bac3f66087304a5836ac1a96172b350f8874a9f3f429f048b9a7c4c46a16eb0f75827ac3f6608730539836ac2fd6084b048d85b2ce53e659f24ec9267c3dcd659f848a8dbf4110a08e737a38c5ca933f769f04738c5ccdd3e0a132e8f8354cc4916e9f848a83454b745769f85098384c52160be516008ae1c16ca53b32cba5ca7e122a1715054a9747a853f0d612c7c8b33416360c9b047385c6c15360885057d87a9c58020917311a85bac3dd60deb0fd9821cc2ce6094b06d58352c2e560d8b059c83764d43e0ae70f7382f946746424aa18fc22b4a566698eae8fd88d42dd61eeb0fd9821cc1496094b06d58212c1a96172b360f8239c110a5fe916009487cb1f20b1b0b8d82becd43e0ae72e0f9f07c15a96a1f84388348c73664c94a90fd2764b83e2b873e0fc2f943dcd5c1f84b295c3ad83f084319055307e3e2e0b3705cf9407ac83f170d3a175107e2daa0c17041b834fcaf8e1ead0bbb5407e3ffe17373c5785dfaffdf170d385757fbeaf8e41e6b7f7c365c9ddd4fef8bf58206c14361fb30539825cc13e6168b06398382cc229) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x989048a87ffd1882173104a48319c12ae1f37055b836dd72018c4184c48284c3ffece810f92822942d4a0de70bf38375c3e1e0b1f0b8f82e7c2f3e085f062f8797c12be) (ReplayFast.packedGroup 0 0x9150fffb890419320d6706ab82c3c189e094f0fa7ae403c483))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b36 : f 36 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 72, 77, 79, 90, 113, 121, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h72, h77, h79, h90, h113, h121, h145, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b36 b38 b39 b45 b56 b60 b72 b84 b96 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x81c1ffd07fe81ff06ff6001c1fed05fe83fb01fb70df605f680ff407d83bdb06f602f6827b43bf83ddbc1dd80dda1aed06fe0e76c19d809da08ed02fe07b6e076c1b6d05b680db075b60d6c056d0cfe04fef825b005b43cda066c1a6d829b071b418da046c086dc00d83f5a0fad03d60dd6c175803fa1efc03ade1dac0dad02d6826b006b61eac0ead035686ab02ab70e560256822b401583e5b0796039686cb03bf7e0b2c032d0e96834b014b6012c1e2d071681bf018b70d16051686bf41858105b07e6057e80f3405f83b9bc1b980b9a09cd00e60766c359839fa0acd01660e66e0ccc0cfd0466803307d360f4c074d0ea6027ef835301534129a014c0e4d823f003f40c9a1a4c0a4dc0498389a0c4d02260426c00983f1a0f8c078de1b8c038d06c6816302636018c1e8d074681a306a3705460146872340918111b00460f8687df03c37f03860d8682c3406183a1b06860486804343c181c1b818306834041a1c0c0c0d810303df40efa080c000de1ff40ff503fa86fd02fd603f41df506fa817d027d700fa0f7a86df41de80deb0d7a057a80bd073d7c19e816fa04f5047a01bec01e83eea1d7d07ba03bae1b740b7501ba875d035d60574097500ba0f3af06be02be839d40ce834eb053a013a871d418e808eb821d001d43f6a0fb407b586ed02ed407683b6bf06da02da826d4036812fb00be0f5a83ad40d68356b82ad00ad4196a04b408b5802d07cd41e6a07341b35e0b3403350e9a834d079f605340e7d049a804d078d7071a031a868d41468046b0e1a061a819f010d7c106834fa00350fea07eac0fa837aa0bd501ea053ee1dd40dd502ea827500756027c1c7d063e0f6af076a023e81b5435a815ab016a0e6a8335409a811ab803507d541eaa07541b5582d500d543aa81aabfc0aa83caa1a55052a012ac38a818aa0455042a002ae1f940f9503ca86e502e5603941d9506ca816502657806507a541d2a0694087d86a502a54052a1c940c95c0928112a00950f8a078ac0e28362a0b140315f003e0e8a87ef41f781a2b028a03de8245402283c2b86ef038540c2a1a140a158085070541828082bc1028002a1fe507f203f2c37c817ca03e50ef206f2e05e409e500f287b903b960bbc06e50d720572fc077805ca1dbd06de0e72c19c809ca08e500720fb2e0f6407650db282d9016f603641d6506b28159025978059079941cca0c6404658219001943f4a0fa407a5c3748174a09bd01d200dec3b481b4a05a409a5f00d20f5283a940d483d7b0552075e80a940d78194b812902294014a1abc1f2581c906c9406483a4bc0a48124a01250f120712c0c48344a0abd015e0612e04241cbd065e812f0209600241fc507e203e2fe1bc40bc5045e80f1077160dc405c504e2807107b170762036286b140178158b01620e62833140988118bc01881e8a07450da205a2c1a880a8a1f3d04a200a2e0f3c073d0d228291009161b3c1c4506220222f82cf02114008a1f840f8581e106e14170a1d840d85c0b08130a01850f420742c0d08350a02841c85e00841f05078281c106c16033c0b05018287410141704820f02838140c08340b05020102870103017e1d3c08050002834f07fe60ff807f90dfc82fe077e706fc02fc867e413f00a7b00fc049e804f078f7838f013e411f200f80f7981de06de416f203781d79c0c78347a0a3d0f3c073cc0cf014f202781c79f063c011e870f4187810f3021e01dc876e41b700b73806e07ae41d7206b81ab982ae00ae439701973c0970107a003d045c0feec3e701fba0f39039c0d9ce0b3803390e9c834e014e6093801390f1c071cff818e068e4147202381c39830e010e4107200381fd9c1fb00fb21bd903ee05ecc07b03bb205d900ec076cf0dee036c86b6417b807bb0eee06ee82b6405b00bbb87360336409b208d800d987d603d6413b803bbe1b580b5901ac8756035660558095900ac879603967032c0d2c8296418b008b3042c002c87e603e6787b703b740f321b980b998766036640b3209980199c3d300dba0e99034c0d4cc153009320f180719f86c602c6406321d180d1981460246435ba0adc1e19c1c3034320a19010c0e0cc183005ba0419040c000cf0ff40e6e83fa40fd037d301f406f4817a413d03dd383ba033740dd21ae80ae98137073a411b819d3e00dc1f5d07ae87da01da61b680b6901b4875a035a702b404b4805a43cd00ebb0dae073482d7019a780d7075741aba0c680469821a001a43f520fa807a9c37500aba1da906d402d4c035012ba1ea80ea9fc0d5035520aa901540654c095002ba1f2907940394e1b280b290194834a024a601280e290d14828a008a7870a030a4085200281fc983f201f2437920bc803c9c3cb81cba1dc906e402e4c0cb8139201c81ec9f07640d2e82b24059014bb0e6406648232401903e9383d201d2436920b4803498752035240a901293c02903c920e4903240d24c149004921c490624012ee1c5c0449062e81170212600480f8903c40dc4fc171007121d8906c402c4c131003121e8907440344e1a880a89014487220322604880889004487c203c2781c206c2406121d080d0981420242402121e080e09c0c1034120a0901040e04c1810081208080009f0ff807f881fc437e03be3042e02f8827c403e03de383bc01bc435e20af002f18017033c409e011e3c01e03ee20f710fce07cec0f380ee20b710dce06b8e0570097100b8879c039c60b9c06710d380538ff01380e38831c408e010e300380fd883ec40f60376382ec00ec43b620db005b1826c006c43d62039c0eb1e1d9c06b10d5880ac072c60cb004b10458802c07cc703980d9882cc406603a6306980498804c078c7c1b380b3a099d00ce0718c3d381d3a06310d180518e02301c310618810c020c600301fd1034e03e8f0de805e880f441ba00ba304e800e887b441da00da386b402b4405a21cd004d18234003443ea01ea3f03a80da882d4406a03aa306a802a88254402a01ca381940694414a202501c5183140114410a200501f91e0f90079105c8876403646099001910f4883a401a470d48054880a443920092304480f8886a703c47c0e20162203110e880688c0a20122201110f080308e1a100a1101088704030460410081101f00ef0f06f002f08278415383dc303700d7082b8405c0053b87270327439c20ce004e181270238401c01ec3f81d806d8416c203601d6183580227412c201601e61c01381cc21f1d078e0d30c14c004c21c61038e0d8ef0230043082c7400c03f4307d003d080c743a38374382e800e843b420da005a18268006843d401d43e06a01aa1055080a803476051c091d0e508328012870450005087c841e4036430590019087480047787870248402421e200e1d83880188434420a200221c384008420821030e0010c3f801f8207c01bc1f80f0077041b8205c009c1807007b041d8206c01ac1c158005821cc106600260c118001821f400f41e07401b4105a080d0068761d40054104a08790019070d200120871041880088304200020828707e07c1f000f02021d0dc001c0c3b000b0209810e0e00c0e1e800e81034086a0030760a8002810e40020ef06400240802043e001e0303800d8082c0406003a0383400140412020100060187000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf104a448f26185a2d489ee4c2f2412b635c98fb58346c2ea139c986d887a22539309330bd94c72615e217b11f104fb26125a3ac89764c7a0c13f136c985e482d4418613ac991c085ed419d60dfa9164c24144e120c309664c59ec1af60b7b05b585bac13d60e5b064d8361c5d01374984248352416a20c31064d8af842dd63b8896a4c7d8c1cb6175b05b5827ac2cf60a87045385d541bda08651d24c35b412252a499a2485d5463e20d4504118398a68931f63043282e1412260aa30731481263ec60b6306b185a4c4f130e5304894ee261af608650baa4ce262f123a9111c04f62617ca1763046982454112a0bff062f827fc2e5e16e3060182eac137217d30ff94ca261802084906b58396c691317410f8882f2271130c010bb585aec2e821fc10be085e126e130bad048949c2610920b51047282f243f4a17549e84cc20419d60b1b1284c226c721317510be84a4263f120be5047485da412912e098bcd82dac1b75260999a082e227413280904004a826100217ed0bb18282c17961f1d1c10833f4501324b1067c4c0262fda17630bbe87df4108537f18f8687f524fe30d99051c4efc613661e8895f8c5bac130d33f186728302412d13df18579830e25be30c910ba04d7c617da26a104894e7c61bda0b6d05e44c7c610921f63067282b94179209130bad827ac114d32f185b58349a45e308010bf683864123208671f1882a0c434208729078c200c2dc53f7184dc8210c6ee32241040549dc63ffa16e29db8c5f4c69612b71855d85aec16d61f6b072d8349c3cf637411b984a5c61806084298b8c2e4c1225217184a48359415292e7190988394419f12671979882a5274e30801195082a0264e317050fa2489c61ad608eb05b5833ac150e17271ca04a1c611560a830421481c6666216e29fd8c7ffc3fce0e0d0b8b49ec610660c4a9dd8c2a0c3ef12bb18bb18320c70422ea10b714b6c614160bcb1c10833e273630c09067283312636317d30b95486c63f121763049282c943ef126b19f1887a22756317d306954aac62ed61f6b06cd48ac611d617409e58c7d7414712cb18be9826ca69630af3051c492c63e421f789c58c5f4c1be528b185e485d544ac20e5a9f98c33ac11d52f3185bc830e26e632c010baa49cc67c6216889d98c2a0411e209489998c5f4c175523318540833c43d6209489a98c5b8c16660c6a9c98c2c14150929318b4882f22626317d30505484c611720e389f18c7e2417ca1f6905b48252274630c830b714a8c614661fca9918c7fb417ba1fdd05c94b0c62fa60bd30540490c610020c330f798d88415012031866c833127fa30a0505f24bf4617961f1c9be8c7c744fa317d305e54ef4610020c3305d982a0415e20a8896e8c7d8c1b062aa092e8c280c172539d1851987bcc187131d1864d8af842dd609ad1b68c261c17d926d1860088d441b5a286105f6833ac2d0e098704758216c3ed616eb046d8326c2d5216710ba0835842fa233518b5082e2246a30c0104248eb84120a265106b087d842e8208eb15488b94619d6365186ad82f224ca308491fc88cd041bda0b8905438261c16d616eb072d8326c60a30bc90fd485f427f230c0104248c64417920e5b04ad82dac3ed6171b0bcd8346c2fa20b890b5085d42632308490b34831a42fa20b89044d8ea4619d6085a9548c7d8c1ad608eb05b5833ac150e172718b08a18251231fed065e822f42ea53f118550830c25e231f63072d85d6c16d609eb0b3d82a1c114e175505f6837b4135a27609488cc9043e393111850a828e242230a3904a187bcc146608aa9308cd10417913a11842487d8c1ab6097b0f4385c9c50c20bc906f6879a42eda175506c98244a5fc30bed1310824ea4fc30ceb1df0c25ec2ea92be1842487d8c2e360c9b05b585bac1cb60d2704c382f241226176d06f64bb8619d6089a9b70cfe8419d628609d70c21243ec6396105f6837b4135a3b6105e48396c2eb60b6b04f5859ec114e175513b0c2d4c12253b61842487d8c2eda1e69048985d541a4e256185b5859ea72c32e6104244a58619d61e8698b0c37b4135a3e618bb68244a5cc30a8704c38361c16d616eb04f58396c19360b7b05e4820c414d217549430c7a1c2e4e2c0105f64fe863fda1f8705138397477430e63065e82d8a67431f8905f282a5417521f089ad0c2f942ec6264112108250a634326410b714868610660e0b0fbc4ba863f960a330fd549a861a4e3aa185b582a1a55430a9304814ca862fda176305e98c284404134a18bf685d8c3f6625c11850c5f4c2efa1f7d14404bc863fda0add06ee82d8a76430b650fbc4ac8617ca264107218a884182a17ab0435820cc12660e0b0bf98f1027c4308011a0087e226c430d59061c498863ed616869d10c7dac2d752a2185f285fb42ec60c43072185df448430cd30b714e0862fda17630fbe8e30240430be50bf685d8c17a60c33069985f4c14660b330b9587eac185622c092e0c2f942fda17630fd9831cc14e617d3051982ccc2e561fcb063588b064c8216e306698f9041c8638c18f8187c7251831f890f4f8252241831f890fff8327c12913741842487ba417d20bc895a0c2a0c1c8533418bcd8216c16d60ceb069387a1c72832c0106f64a5063f121763052485b8a7c830be50669837f41285264185f28234c19060e429920c2ff412852241841987caa78830e390fbc4b10614a20a809a20c2dac1cb524418f8e82a0418560b330699481063e520bec9fc0c2ff418852f8185b5833ac1ad6085b15c0c5d042fe20b8891c0c5c9c5802318096c0c300411d6085b0ba082fc417113181844d8356c3d0e2e818518830c410920ded05f6859a419520bc89e40c292c2fa6084a9a40c2a4419ca0bc89c40c2dac1ad528818b958310a61030c0104758216c1712178905f88ec0612e217409580c2f94100a17789180c2f9410060da504dc4d40610921f6306ad8336c12f61727160085d542dca1ee505e48244c15221e7105d685aa2580330010fb14d006150209490619828cc18e530018b698274c1225) (ReplayFast.packedGroup 6 0x17889d9ac30043fda1f63068c82c643e321f850ba28208c54b129358be48eb947fa209cd0596824b4185a375505c7890d443aa1eae9e1ac2a5410860da51d18490d610020be5068f87f9c1cbe0d8f071b85bdc1c7e0c6107308f88415020b6906b2833c41ca20a6d0fe989fe42f5121d584828bf927dab0bd3150482a026dab1f89126a8f79455ab1fb3063985f4c14660af306198bd5249ab09b30bd985f4c12660bd304f98bd5648aa0c389baac2f942fda0b8f0f9f82cfc1a3e1fe7072f8363c1c6e16f7071f827144e2a2f1517f28ab641a0a0905051e830bc3d5e1f1d11ca85a6476e12455840085fb416b236210f8e89fc415012f958f51839726f2b239516588ee562d121e8906788c722472b1f8905f285fb42ec61fb305d5879ac12923e311114833c41aca168905d9828cc131608ab054a836942dc6166d06418314c10860b231f8ac5ff43e392f158bf6831f45ff127158fc482f2c3f9617d30519826cc18e63de49a8ac20042fda0c61073082a0474e20d33063e829f416663a15861587c72542b0b3306154c8562ec60bcb0fe585f4c1466172b0fd58990441e235a0900ac2a6415013fe585ae87c725fcb17550b3d835ec16d616eb19448326c14613de584a48f8c419e2168892f2c271417c939e58bc88252253cb0a8304574c796196616b30be982ccc17560aab1dfc4eb96640a24e51972c383412bd22e584d1823b279cb09131672c2eb47f0934e584e885aa249cb08490ff687d8c5f0a21a506d6832a4175a1f29057688e945c8a2bf9067585c9c134e09130ba9889942f12179b052d82dac13d60b8704938397451220d629132c7fb460ca0e5d05c382dac128e082715924c1963fda289104de8358c104e0b6b0ffd8281c420a25d891d2c30043fda0b190f8c88de473d20b09168282aea434b0c010ff687d8c7a4a0d19058c87c64173a237905848b81419d617271a8282dac15760947041387e141046091305518ac961ac60d830706835f27a4b0c011f128209c184e0b6b0fb5835ac11b63bc49f12c30043fda1f6316228208c5c8a0d631e62833ac19b61e870b93827b412260d6d11e283974108e09eb0f758ef16458a174095e2cccc415e533c598d887eca478b0c010ff685af4458a174106b585dac16d61f6b0bcd8366c177617450662836142f1209089162c35c47c893cc5860087fb43ec608eb05cd85eec100e09070fc38c2042e820b0d072e835c42d7a0abd066282424119a0d6d04898349c16d61f5b1f22c7c442d512e458ff687d8c15461ea30489839742e4e0ceb0fc34b1167f420e63067582a8c13460c870f438fe1611da09ec97c2c7fb4113a1e9d06118b6141cc60aa31efc8da125b0b0c0104138309c16d61f6b06b585aec2e820d711bfc4da1618021fed0fb182d8c5e4209dd1b8285d041ae20a45055d87aec16d60ceb069385a9c62e137058fb1835ac11d60b6b06758329c2e4e31709682c2dac6a0b0dbb11f48e416134617449482c35c4132216a89082c2bb47c0b0b0d04664b816173617bb05a285d14134609089902c300410921fed117c82c643e323e6911bc83634161237e89ffcccbc43df52ff9853e87c726ff30c59052249fe610660d729dfcc88a412852bf98ff687e1c57720e5c9efcc7fb43ec60bad04898349c2e4e0b6b067582aec104e1f87072e8308c55312af9867585c9a65f30d27048948be6180235a91f748eba46bd21ea31fbc8a1e462f228609fbcc79c42f1233890bcd8241416d632891e8448de612ee1e710bc48e7a474421f9a9cbcc2cb4125a16f698bcc33ac11d6174106b887c442d521f5b046d82dac3ed6091b072d87c6c3cf63cb89c3cc2dac2ef528798424836b419520bad0f948d2e457720ceb1d5c4aee618021fed047585fac2f7608fb05138fe842e820d630b5e859f42e8a0e3504c28388275730b1b044d8356c12f63cb98be888b242ea134b98600824b4185a0ced12ec82dac1bd6171b0bbd8209c2fa20a31071a824144a720e2112cc85d024a731fed0fb18d0e412260b270b9387dac19d60d9b05dd8ff6412120985066285af414c5343993ec8298c130a3fd9067582c6c2ea13fd985cd85eec12121f4493ecc7fb42d7a289104d3833ac173617bb0484833124bb31fed0fb18266c1b760d270f5382424198a091306de85d4a55b30c010ff687d8c5832092d061682e3c64b20b6b06b58266c17b60dbb05c38349c651217410484839741ae20c590611829143d762b7106758241419b60ad90b5483314175a2a5985518244a64b30c01042487fb42e361f5b055d859ec104e0ca70baa8241476320e5d06118aa6473320a4506b882ca42e8217d112cccd7242ed53999860087fb43ec60c5904ee85f742e820a6305c98fc6255330c01042487fb43ec60bad0f948291418b209dd0ba08298c7e3308eb0551833ac2e4e09129d8cc30043ec617870fc38211c3ed60ceb04f58366c2fb60bbb0b9387bac12120ad90ba0833141ae21f1105518dc242d512c198600821243fda3ee91af482c643e323e6906c68dfa647d20b6b055d82a1c408239e891f4c266c1b762de9848482d126bd31fed1d748397273d30c010ff6834643e3217849f74c7e1c7f520ceb048288e0275d30c010ff68308c46d20b6b06b58ca242e820d71062c829142d7609bb0fb585bac184e1feb05b18cda63dba0e2091b4c21243fda0abb05438209c17da0b630f948277414893e698600821243fda0d19058c87c643f1e09a30ba2836ec2f760b6b067582aec50c21f290bc24fea610920b870bc387e1c16d61f6b067585c6c1a36312914304d6a6180208490ff687ffc2daa1ed5048f85b7c1bbe1fdf05c082104187e0dd31be483414120a095f049685ed43df609fb06fd82dac3ed60ceb048d8396c1a4e0a1b044d87a1c50c20ded10948352462530ca91c84484a610921f6305e4859a42eda17d10489826b41b21222985f285d8c11a624209a14c2eac3f5617d3051982bcc48620a99051c4bf262fa61e6a9be4cfb2412bd27c987318391410892bc99ee4821226793)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ec39d508396a6d870be50502820e2758729bd05b6889c265870bad05c948b0e3ec6097b0b938d30e5d0617549261c244c13ca17549461c21242cf60b7b05b5827ac1cb60d871cf84ed0e4c22167a95a1c2fe43df20dbd0f414f50e2f26091296a1cc50c180135438bb18282c175637fc94a1c300c4c8531438618828c41aa22df09721c2eac6c8731b107214990e12863771055c4a90e2fa608330b4582a2c3eca0a949a21c7bcc107124438600830c454fa0d510ba04810e2dca0b510baa883f41861278385f285d8c457a0839057985bcc2fa60833050582eac101627fd0b718369447b92e8385328244a6d0717271341cdc2450c13a838424835ac11d60b6b0675859ec50c22483855485d527107080b11208250a610708490fb182aa42cca37039d24827b24e070c010fb1828b4537a17410b3885e2464fa179b19a082eb416d60d6d197c4f80e1092089b06ad8db224c070b5105e44e80e2f4a17549501c220c1c8532038ffe8250a44070c010424830c414620d5105a88d22250070c010618828c42d4217c10ba04dff62dc627fd85f28320c76412bfd864d8afc417d923fd860082e242f121ef11d80497f61c7a1f1c9cfecba843e3929fd84ee8397263fb1f210468487f62f4a1e6e9f7ec5cac626208f89b7ecbc844dfb09231fd04ebf610923a1106758216c17120c690434837b42eaa28fd86c3827ac16f520fd86bd85bac19352f7d85e28207a6efb08690baa49df617ca16c505b74adf618d20dec99bec7fb42f6a0abd053a4b5f67f7a0c009abec21241ad608eb05b5833ac2f360a8706ad85e245f5a0bec9d3ec5f741c052a7d8448828c264fb17891d488a18278fb0c01069685e2417120ded0510834242e9a17b49fdec5f0418420bb89bdec7d8c1cb6095b05b587dac2cf60a87053d85d541bda0b5306f24a6f610921f630475889c419d60d6d06ad85c9c50c2370905e448af61a0a0a0e9e5ec34143ccd2cbd868282d5a697b0d0505e7492f610020861053082a02617b260d1dce482f6542a2f149f9ec9f445e292f3d8f8285e126e7b179b042d8296c16d60ceb04f582e1c1a4e1e8704938d2d2727b39e505404a4f618061eb8989ec5fb45e2a0a3918f28390c18720b5d151ec24f43e39323d8f7d837ec17f60b6b067585bac170e0d270f438389c69693fdd8fd9831cc2fa60a33057987f2c5e2a0a3891eec200c15713ddd8fd5888a25bbb2229054a4d77610920e050baa8adc43cf639e90fb585a6c12760b71059482ee255bb17ed05e9830cc1a6617d3051982ccc15e6172b0fd5830ac147222291baec7c7416ba09429daec2f4c18660d330be9828cc1666172b0fd5830ac4452291098aec59ec12f60b7b05b5833ac13d60b8706938289c1b0e34b49e2ec5fb4196631e50be982ff45fa1285d8ff687bac4f5a09eb0f3e859f44f3b0847072e4ee761092269d0baa8adc42cf60d7b05b585bac1cb60c9b05e48bf947d3b08491cf482ca41461269d85f287fe44eda27ed04e28398418c2170f0bf785b5c3ece080105f2837bc2ede08ef0540824141a0a0bd30619834cc3e5e0dcf0be9828cc16661ff30b9587eac18562229178a8300c1086362d1c1085f94583b0d791a0ec5a641571241d8bf685d8c2dc60803055c8210c2d3237ed8b8187c724fdb2ded0bbb899b4165a373515c68ec325bdb0c01042487fb43ec60d190f8c825dc165a237905e48396c12b6175b05b587dac13d6179b055d82a1c1b3608a705c487e141bda0d0904118e9224edb25ad060087c3c2e820d6b047587bac16d60ceb04f582a1c104e172704238d2d415dd366d852c85e124cdb0c010f8785ddc2e820b2d0424835ac11d60b6b067585e6c1ab628610bc48beb63e520bc89bd6c81241bd927ad86b5823ac44e20b6b06758209c2e4e20491430496b618020d810fa08eab2635b090506828273a7d5b090505bb4bab610020a81185687f4a755b3e8d1d86832b47e5a16ee9e56c2f4c186617d30519826cc18e627309856c20cc1c163bb09f96c5dbc6e592f2d8b4c8e0826e5b202d1e96824144a5a0b769996c2f241ada37089e96c59e44a5a17769a96c5f4c1595252d9b9a85e6c10b60b6b06758246c651225089b16c2f942ec60bd3061985f4c1466168b0b95831cc3f563e3111148f0d2605b0cb5063a480b617ca09c51526829f43ece16d7040082f941bde17ef0b87823bc5e2a0905068282f2c2f961fcb061587cbc1b9e17d30419828cc16661673057985a2c1c160c730fd5834cc7c6222290540835643fb22d4d054a836943e722bb11d044b5363f120be50bf28359412920db10b88834a27c9b0d3305404b936120a1fae9b26c2414175d264d848282aba749b3ed504004a9363ece16d70b87823bc120a0d050bf7837bc3e5e0dcf12188d0a418060a3311148a1c2771b0bd5066e4ae361092179b042d82dac19d6091b072d8226c17920ca9165a486361a0a0d769f46c2734125a0c2d15468e5e2751b0af10f774aa3617ca09c5068f8397c1b1e0e37051f87f9c120a0d050f9f82cfc1c7e0c2f1cba87aba761b0849143082fb419d60a870b43832ec16d61f6b0f828396c11b6388905e4835c42d51260d860082124526a0bc9072d8256c1ab6175b05b587dac19d609eb0bcd82aec2cf60d0705438311c104e0d9b0bed82eec110e08eb0fc38229c2eaa1ff91d9a85d043e8237351a5a8e1d417da09cd06168d3d279eb09b313e88935269eb0be50f9f82cfc1a3e1fe7072f8363c1c6e16f7051f838fc120a0d0504e287abc185e397512bac5fd46a29397585f28b9d45e2a27150fb48f1d25ceb24310519831cc7c623c75126a8e7246f293c7585e589c542fa60db11df84e1d63ec616750fd687b8c1046099304828aed4456a0dec95dac7fb4185a09091cda8298c198a16bd056c4e6d618021fed0f518218c1cba0c5905228288418793ab58f448a72413e532b58f51880c2456b22e507314f2d616720c78965ac2414721134b58ff6824b417da0ded1024882d62cfa1e7d072e4bcd618460e5c9b9ac2cb412e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32db8bf885d0245b71789143087ca4742134db8626829dc10da20db14b0837b241b71fed0fc38289c6eb70e5d06b185b741cc52b5b872e82dac170d235b8bf68a56c1286172b0be982f2c6fd9295b8bf68220c4cb61fab051987f2c6fd9265b93b885d8a74b717630f8982c4c1519225b8be285b5a78b7285b0b6b4b16e3d9a0b89050382dac2f35285b8ff687cf41c9a09590b9b8268c3fe20b890bcd8296c16d609eb045d836ec170e09270462839741cc60c230b824ba6e2f2616e29b4dc7eac2dc5269b8bb182c4c3e26098c994dc2f4c186617d3051985cac7bba09429c4dc7eac185621ea984dc7e2412520c2904c64bc6e3ffa23229b8dc2f4c56360c329d8dcdfb418852b1b8be9828cc2e561fab128d4b46e14661fab11914946e44520e429c8dc34841501291b8f8e82f2c2fa6172b15014b86e63023a9105c44986e2e060883190d4a86e2f520948990dcc06c2dc5221b85f282714181d2c1b8be9828cc17960bab04558c7aa603717ed05d587eac2fa60a330b9587f2c52212beb842487fb41b06176d0b3488b0c1a722b429cf5c7c7416060e4298f5c390c43d717ed0bb18220c2e0616e31f2087c7255d71fed1a7587d8a45d7084904138e3ac4c2134eb84618330c1cc538eb84248289c124e0ceb04f587a1c14b60ded063482e2256d70c01042487fb43ec63a11067587a6c10b61fdb06e38289c6dfa0b890bc487bc418d209f10fd485dc41bda0c21054385a1c16d61f6b041d82cec1a4e093b048987ee416722dab19d5c398c1ac616dd04914b6ae3ec608a3052985b642ff129ab990185b8a635717a30731486ae6efa0b889f55c81042f112eab842482ca41952178905f68a58410b522ab96558f2ae5efa0c0e9655c5f14184a17769255c33ac144d38ab842487fb43f3a085d06ff85fdc1ba60b2d18c0833ac11d6085b05c485e245006322b0b8d8326c16d616eb072d8261c56fa0bc89315c7ea417913a2b86168268c2d99322b842482ca458453c2b85b585c6c5005342b8b3a87eb24857084919c482e242e522fcb14014ff2e5492177097e5c7d8c19362be10b758364c6da133cb860188f2e10021f8904dc82ae43dc209389ce5c810c2eaa2fe506bd835442dd63c229b65c2a1c71023aa29d65c7dac2ed52acb860087fb43ec6238116648d98c19d608eb042d832ec3d7608fb0b7d837ec3f0e0d4706e387f1c144e25b31c2585ce444961ee31509829941b021e9d05ce82e3c2eaa08e51d4988a2c60a5224b8fb18244c3dca17550bd28a24a70970c01042482f943fda1f631c898301471163d8b048987b94566617549ec5c7fb43ec61ee304328208c2eaa0b63047288a2c17da0bad14b98fe843e0a09dd0fc248a2e130e3aa30b758a5cc19363e9c9c45c212417ca1fed0fb18360c67661ee31da98dfcc3d3a0b0f0bc78a5cc19320aa5060182eb417da168704c387dac2dd61f4705538326c1a063b23051885b0c18220b2904dc8ce2418160977051987ec4111616849bf9c2f943fda1f631d518d2d417da0ded0ff3838dc3e7e1e6f068f82cfc40920d93105185a4c154a0c030baa8396c1cc60965047282dac197a0c990bd185c6c3e9a0a3105c4830442dee09b90ff98202c2fa608330fd982eac3d163e3116ee4a5ce180208490ff682c642e320d810f4e82e74171e2873102185d54179208e5072d8ea84752528738fb18360c2d2a0d9305f682a1c16d60b3b06638bb22676708490fb18244c3dca26b30baa496ce10921f631f29888cc12261ee50baa8bccc4d6738b30b438261c3ed616eb043d8326c3cca08a905184e2ce10920bed06f682aa42eda3e129799c300410921fed0fb18acce6e921fa505e48af841cb6095b05b587dac1a0e0a870b9d82fb41bda0d530fd68b50c1632171904fc488ce18021f6306898ed4c3d9e3aa305f68364c4146169305d685d541cb608e505b587c141836171b0518830441b2217c1041087f04188a3ad3108982f94180a32d29d69c21f414ea0cbe9969c2f9414de0aa5062f827fc2f2e0c990bfa8300c7b12294304a1824e47162172a9da9c2124135a0bed05438261c16d616eb072d8326c18620a3105a88a4c27ca70c010ff687d8c7bc62a130532834642e321f19170987e141526169317f085ee260a70c01042487fb43ec62cc91b318844c722628930f718a84c14ca0d190b8c836043d3a0b9d05c78810c2eaa08e514718ea4e3ec60bed06f6826b42d26093507318eb24169a17a29449c30043fda1f63048987b942eaa0c6515f0828c448860db9058c87a7458c6251384918398a72270e0f06178ea8c69692113970985cba7c273ba305e44b84e7bc60a6515098d04c171d2a139d518910c17da171b1a208828a68270c010ff68360c1b021e9d05ce8388c12fa0a75049a826b44ba20bed131082a9a7bc71fed0fb18360c12262b630f7285d5418ca2be10618828c448862a7d06a887a443d3a0b9d05c7824d412fa0db50fda4a38e150e168705b587dac1cb6093b05e482a4417712b63842487d8c12261ee506b685d541bda0c6505438af8416d60c31072d8980a6cc70d27045382dac13d6171b054385d6c5d012c638fb187b9414a60e5304fc837b440c73aa1059d4fe8e3ec608e505518d30a4f47092d06df4ee8e1cb61e6505b587eea47473bc3042b4f68e1a4e1727045382dac19d609eb0b8d823ac2eb622029751c28cc18e63e309351c7dac154d3aa385438261c16d616eb072d8326c440534a3854382fb249471f8905f285f942eca2e229051c21243ec60bad06c98810c17913b238b328cb0a564717d305d588c8e110616e29e91c2d643e392d2385568324a6a470be50bb18282c175616e3064182d9419f12e2385828252413620a849d11c20043f120931059882a1278470c9b06184b08e3e522bfd05184908e7fca08429c11c7e242ec60d2505824808e11b236c29fe1c25d43cea0c8c9be1cead4147127c384c3837b2778708010fc4824c41a620c889ee1c37b417da35c385b68ccb24b8708010fc4824c416620c8490e1c2f241bda) (ReplayFast.packedGroup 6 0xbfd18678250c3d4a28cf185b4cb3e17ca2037186787a943ffa30b704a18a33e4482166a9867c7e242ec6394f072185cac2fa61fb305d5879ac129225b70b714b53e1c862e37103885caa729f261b0bb14a53e3ec61e870b938f98413d92e4f8fb18d1dc59ee3d771527c5a4c1cc5324f842487d8c13da0aa90f9482eb42eaa333704918244c14b20ae5179e4de3e18020bf104d0837e41bc9338f8fb185e6c10b6334105b5833ac16a60d2713414c63e180208490ff687d8c2f120b890b38879c43e52174105f68a18417e20a87067582dac17360dc705138836c1cb60b3b063d8358c5f6e08bd105b87b8c1bc9350f8424825ec16f60ceb04f58216c1b0e3eaa9707c3004481e3a11067587a6c10b639f70bc48e8dc2d0217709207c21242e520aa9193e4c03e109235f706758e21c3e5217890fcd8296c3ed609eb04e38249c4a2535f786e38289c4a2539f7860087fb43ec608eb042d8371c144e20db0ba085e241cc6089d0f498ac1a59ef08491bbb833ac10b60b890434831a42eaa28fd04f64ddde1092097b0f4385d543cd209ec91bbc3834197d3d7784248ed8444ee0ceb042d82e2410d217550f3d82dec3ed609eb05838361c3f5a09ec913bc7d8c12f6172712614d1de10920a270493833ac13d6097b052d886aa5f6f1fed15db8398c113a092295dbc212441b639fb067585e243e52388692dbc2f942eca28b694dbc2124104e0a27049382dac19d609eb06b58396c3e0e1e87052d85e2417121f291c5bcf5ec7f0928b78f368314a616f09c31691482de1802178905c48f5ec660e21370b50837e2666f08490fcd8216c3ed60ceb049d87a1c10f20ca904f6484de180209a106844b8de1c860c5317e485caa746f08490bc482e141cc6082705b58d0de1ad60e5b11fe82f22506f0c0110eb82122406f1fed0fb187ffc1a4633db155d8c05c2f3a085d05098325c193a0de30ff187dfc50ae0bee90ebc37c42fe20bc9072d8356c16d60ceb0bcd823ac79af37350ba04b35e10920b890bcd82dac1cb61ffb050382f24161a0b6d056649d5e16d61f6b05438221c7f0923578600821242cf61e7b04bd82dac3ed60ceb06b58396c138e085b051385e2417120e63158385d043de20bc90f388248a70af24bd06684a15e109217ed140b837fc1ba638fb071e82cf41c86172b0be987ecc1416289706758356c12f63c970baa8259419ca08e505e485ebc2f920af907288a302792f1695148b8f45c3fe209f11b8b4a25e10b60dc705138b604760e17889b8bc21241ab60c870f4382f2415523f849e8bc2e242f360b6b045d836ec64e1291784248c2043f4a0ceb06ad82f2413e20b890bcd8296c16d609eb06dd8249c3e8a1e8507314a05e165a0dfe980bcbe9c1b2a306713f34bf9e2f123b6705c449f9e3ffe23e7053f8374c16fd23e7860087fb43ffe26e7058c87c641c9e2c01059387dac3e1e0bbb0ba249b9e68ce2b6706e98b0041a4e1727045382dac19d609eb0bcd85d6c2f120b891db38207a6ecf23fd0f3882f2276cf2c6704244ad9e3ffe3d67057f48d9e161a0acc9eb3c21243ec61fff0f6982b4c12260d270b938229c16d60ceb04f585e6c2eb6178905c4827bc58cf237b16c04d19e3ffe30a706e98a19e1a5a0cbe9833c7ffc19fe3fa786e985ffa5f4f1fed0fb187ffc494e0a5d0409833fc694e31a71ad3cabac2ffd25a78be482be41ca2094898d3c300410920827049382dac13d60d6b072d8296c2f120b8912a387fba694f0d2d045f4929e6e4e1fff1f938c29e15fe172d069f4fc9e1a5a0b2d065f4dc9e10921f630fff8f89c3e5a08ad0627829fc13da1e87067582dfc71f60a3d106d4f89e18021fed1da382c643e320c670f8787e2417ca17ed0bb18dd1c3fe21f8f1c7d838f4167a0b23072185b8c2e560cab068985f4c12661fb305058362c498e174504b285a5411ca31f111bc8343c2f920b0f057c825243d4a09a90b6282a52498f0dbb0bdd82dac19d6179b14c385e225e8f1fa511bc4dd1e17122e0904624ed1e3ffe2907057f8c51c71f53d478fb187b8c59c93547984089df24a8f09f105f8895ea528f173505404c51e2fda0e3d072185cac3e5617d304198242c3e160b0505f285d8c197e081f1e4385e24171216b10ff8831fc164616e306898a61c19d6308105b7836fc4efa09c30f5282a12530f1f6306ad825ec2e4e268704894da1e5f5a09ec9343c212413e20ae505e485ca42ea93c87842d833ac467534878675823ac500538878fb1825ec3d0e17270baa89d8413d937078bc48f5ec17113b0787318ac1e12e209229983c300410920bc90684859c41b363acb0ba04a41e71f60a3d106d833ac11360d5b04bd85c1c3d0e2afb1cfd8f01e2f120b890600821243ffe27fb0ba0859c45bf60bc904f8827ba4ff70c01042485a843de20bc9059482f425bf73fbb0b3882834742139fb8ff685e6c14b60b6b04f582e1c124e375a937dc27ac124e0e62957dc7fb41ad61eeb05b5827ac104e08471bad4e3ee2fda17630f8e82f2c2f9617d3041985cac1b560e430fc985c8a46f709f11a1d4f5ee180208490bf88f0ea4af7343b0ba04e5ee180208490fb18a2ec101a3fbb0ba087bc42fe20bc9193dc7ca42e5209ed0baa8d1ee16a608ec923dc296c4b7609eb0b3e8249c1ac53fbb842487d8c2f120b890b3882f2410d20c690baa827b46b770d930fd6496ee3fda179b052d82dac13d60b870493839743cfa0d629d5dc7e441be92abb8bf682eac3f5617d3051985cac3f9625fd07214a2ee1092373d116d482ee3fda0d6b0f7582dac13d608270423882d41ac5233b870688e027a770a27106d859f41ac5253b8600821241a4e1727045382dac19d609eb0bcd823ac2eb6178905c48f0ee2e820df11a1dc59c41791243b925e830e2707708490fb18383467123663170d8c8ac12260df106b68870a67b70c2517be48f6e178a16d69eedc896c14ed2ddb8496829da6bb70dd3053b4976e63b617369cedc383419d6318098edc2cd41c9921db86008c8f46e7a17b505c485e241442)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9272f3085d52d2c31f630fff8244c2d260e6339208ddbc2f455e61842487fb43ec6386f0489949841cba1fc3356082d8c195209dd19b4549863ec672410b498f912f8c30c010fb197f04cf4216810b3885e242f361f9b042d82dac3ed60ceb048d8349c11b6089b04bd85d54838209132bd0c2eb47c8967a18fb18ebfc95421ee312bf8228c46ae300f0baa879c43dca0b530bc485e6c3f36085b052d82dac3ed60ceb04f5820ec11760d2704ed824ec2d761f4704e387a1c710e0927059c899bc1b5a31af16e88c93a95434c2105d69b282a5431fed05c49280456b6179aae50ced742fd96ca197ff87d8c940229b7392085b0c1526082324505a2861c1a0e36a450c3834f2420c010424994842e8267c1059482a442f12179b0fcd8216c16d61f6b0675820ec11761f0706938276c2d7609c704bd87a1c1a7208ed1927594861ad627570bb55e4861802084906c687fc42fe240810ba0835ac16d6179b0f6d838ec2f120e590b5882ca414f20be50fff879bc2f9a0c2f0b6583264154a08330f8585a1298431f6304898a67c2e4e5f0106758b602b0430801125e82a043d320a38a810c2f9454de353f050294f02bf83350f1a3f85d542ce2338f0bc459f0618020bf10bf885a84be024d0105d68a67aa7830c01296085a042ce217890bcd87e6c10b60b6b0fb5833ac12360d27046d8226c12f6175533609070610921f630f7187b94710e0ca92b60c5d4417a166c18fb18244c175a32890b545ab063f862f2105c95cb0610460a44a960c21243ec6347f05fa8ebfc86821ee312bf8228c46ae300f0baa879c415ca1ee50bc485e6c3f36085b05b587dac19d6083b045d8276c127616bb0fa38e21c16721f050654836b4775e366ca1a0cbffc147a4a011fff8fec4d2821f3f0b3e8a6dc1ac61ea30bf75a5063ec66e4116c087fc419d60c870f4385c9c79c96e41af808a67c1a260def0b6b9e9028c830c6d171b5e9062ede08ef3e205a9061066174b0b465c90677421feca920c5d0413da3aa106b55f10681020c01042482f943ec64d81049085d04d2020d6b0b5182dac533e20bb0bcd87b6c1c7608270bc4839641cc616b1059485b0c15260a79051f879bc185e0c9905528300c619e203705ea8c4ba9b030c0130c085a8c2fe2174106b5882ec16d608270f3791804bd01618186009a4042d426300af40c20041802084905f287d8c2d4617f106b18398c601e17410b3e82a4c1ad61e6f05b589d7c2f361edb071d82a042f120e590594829e4185e394f058882a9418063f70a040c2f942d8a0a6eaf80c7d8c3ce217890bcd87e6c16d61f6b045d8349c2d761f0504898208c108963018424904042f121f2905949340617a2171b064d82dac2dd61f0704c38fe12d2030c010ba08aac41a115101846585f4c169541018fb185e6c10b60b6b067587c1c1a4e1e871e7251806100217ed04cc87a6448814a01860087d8c1712179b042d82dac19d60d6b0ffd8281c3e0e0d270f4385d0412260bad04f6823b4a0030b0d0b5187ad42d993fff87068363a5fff1fed072e8fc7c170e17870fc38211c175a0b6b0fb5833ac13d6179b05438221c1ab61eeb0bc48e2dc17113aff8ff6822744afe3f1f0fe182eb471fe29b707314e3fe68be2f2105c98dc14194e0aa70b5382dac3ed60ceb072d82f1c3f362fe71e2f85e224aff08490fb187b8c576e0953072985d5412f60b7b0675827ac10b60d870bc487ca413d9347f8600821243fda1f6317558d43c6afa17550ba08ce3c2f120b890f3887ca42d420bf10bf88a18417da0ceb054385a1c1bb61f8706e387f1c16d61f6b041d82cec18f6093b185f8227441b609530bd14c2fe3fda1f63072e8fe841cb226fd0549829e43dc60d391bc787af4631d353f8fff8e8fc2eaa167b04bd82dac19d60e5b042d8bf9c13dd3a3f8600821243ffe2aef0b38879c43e520b2913ef8a0fe170e084705b5827ac2f361eeb186f49f7e3ec6339f0f718cd7c5ebe35df196f8358a6bbf0c0104138289c124e0b6b0675827ac1ad6089b052d8eb7e2e82335105e84cb7e3ffe167d069f4f37e104e092705b5827ac1ad60a5b186fc5d0417120bf104f74bd7e3ffe375f8f51827ba4ebf176306198b46c6e35335f8ff6839743f86229f1a2f8bc8417263705065382a9c2d4e0b6b0fb5833ac1cb60bc70fcd8b60478bf0b891ebd85e8a68bf0c0104138249c16d609eb06b582f1c14b6174105c485fc417e217a299cfc7ffc50de299e9ecfc59f41ac61fbd041382dac148d299f8ff687d8c12263f1f069385c9c113a0b6b067587b1c4df9229f86008836c73f62afb067582e242e82089b104fc5a8417a13f1f860087d8c12260d27059385c9c16d61f6b067585e6c2f8e08eb16c08b7bc41b5311f8ff687d8c443e167d12f78254c177a09131ffc831d2443f0c010ff687d8c1cba1e7d12f78254c12260d27059385c9c16d61f6b067585e6c2f8e08eb16c08b7be171232db0bd1497be1802247b06b1882ec17120e270ba0836842dd60bfb063a4abbe2f12179b052d82dac13d60b8706938249c3ec6386f048987ffc66de376f869f89dbe3fda247b1ab78be5266df1fff04f748dbe1cc60d2318674b5be104209349ab7c7f0c3cfa0b629cb7c2ef410e9296f901b8c33a62df1f630fff899bc1046286f0489499be108a27c90f824a9be515e1789042d833ac12f625af0baa491be555e17749c37c7ffc50df0ae504f74c1be3ec61ee504728244c3e0a169304224eebe3fda1f6306c1821e4177209931d3e4d6be2df20b3892d7c7ffc15fe237719c74c6be10921fed06c182eb4195232af1d3e82ee2555f27b10f954cabe10921f6305d6832a4122608790f7282ce2515f1fff0b58879c415fe0a77062f82ffc13fe16cf0bcb820fc16de0dbf1c9782fd46455392f85f2828146c5d312f866e85a141256093306454d8be10021f8919678370c17fa0bd51f678ca6c1286172b0f9585f4c10661fb305258252c2e960e2b04a4826342d1a0cdd0556834342f1a1f8d0bcc8e53c1bea0c5105404fb3e17ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178905c4859c43e5217291d7f839742cfa79c905b585dec3df60827049a8e5bc1ac579c9860087d8c1ad60e5b0f838f5ec2e8209a106d099b2413da08ed06a98394c7b3d66c98b4387a1c3ed60ceb0fbd837ec126a0874a964c903cbf8162c9860087e2410921fed0fff85dfc11fe1717055b8293c193e0adf057f888a4175617ab0fd5831ac2fa60833051982ccc2e160d730619829cc1292690904b7906242d6216710f9485ca4165255890baa834fca7125a4905c485e6c3f360a5b1c3782dac3ed609eb14cf835ac154e0927356085d041cba0921051e9c9048c027f88ad24c200418021f630fb88d77cbf12171b044d82dac19d60d6b072d82f1c5b023d3b0ba08f5ec12a609210bd182a04e4821e993fc4c5b0c2d095f89860087d8c3ffe0bd105c885a842f521741105d829b412a6519105df54e2618020b87042382dac13d6171b0bcd87bac75bd55898600859ec12f60d7b05b5833ac2dd60d6b042d8326c75bd41898fff85e242f361f9b042d8316c14b60b6b0fb5833ac2dd609eb06b58396c18f60b87069382fac11b61f7b044d825ec17f60927069f821243ec6247b3e8483034de1217550b32822a4f3e20912b784c30043fda1f630b4a8254c1226356f072e9c904177a167d0b49821d45ade16a8be84c21243ec60a311101822a43e221755188f8254c4ede0de4b484c79c43f4a17890bcd87e6c10b60a5b05b587dac19d609eb045d8349c2d76097b04938c5bc2ea94a0984118244ae41317ed2c10890ec497a1759051c826643e394c09842487d8c95e21729055487e942cca08a90bc485e6c3f36085b062d8296c16d61f6b067585bac13d60d6b05c38349c17d609c7044d87a1c17f6092704899dbc49be20e0d1207537c63ffe79f1057f557c6181a0a30b2f8c2b2c58361ecabcf8c30043fda247b0451839743cfa0b630fee820f41c4208753c6885d02ede31fff069f87d8c13da0e53065f9abc667561feca578d4084ff225d713eb8832fc109268f10f9485e242f36085b05b5833ac1a4e097b2fb85a3c61c1a350f05f685d54150e0b6b06939bdc2bee3175537b8df3442f1216712db88207acee30c750bda87b7412695b718fb18b60415ca0ceb04898321c3d0e3d46beb8c7ffc15fd5d718fff90244a8624bb10bf887fc4d4e2175504f7959c42ce217890fcd87dac11b642710fb1991c4af4209530489559c63ec6555134e88244c175a77d0b538c25ec8aa20ceb2938c59c410b61788a138c38344e057c718fc48e9c410a20948a638c5d8c2dc62bb11721591c6bf621ee52aa8859c42f12179b042d82dac19d6091b044d9f8c2bf631f630fff8244cd3a216710bc487e6c3ed608db2bd0834fa97631f6305c485e6c3f36085b05b587dac19d60d6b040d831ec3ff60a070f8382f1c11b609c70553825ec3d0e175504b2914c4671e0bf5355896ac4122669d105d69d2c2b56356510fb15aac63ec60d2304a98244c1a260bad04f6821b4169a54b13a58c59c47c8954b1860085d0480621763068f82cfc3e7e43310f3899cc41c460b9304fe8ff44c6620943159185caace630be50ff682274174608e50f57820141506633196a785d8a86631fed0b54994c4113a0ba304a282b442f416531b41887fb28a631fff0bbf823fc2e2e0ab705278327c15be5e31069f5f8c63e2256c0af18d58c43ffe286f0fb688d9aac630be50fb187ffc1a46095304898344c161a7431065a82e8c2fea30cf0472820141b5d74318fb683332a8630d27129d82dac2fe258318bcd82e22d0630e5d06d185ef41bca0d510bd0500c6175a77d105c487e6c4d4647d0bbe8c30042fe21f4d292051f4618021fed0bcd87e6c18b6338f05b587dac2dd6080d06b587dec17f61741055a9f5441cba0935065e821d2d3a30c010fb198d441712179b0fcd8216c16d61f6b0675835ac10760b3b045d831ec198e0d270b5d82a9c113617412e688244af9a30e0d19c7573463ffe5351069f83004175a58d13a489e3463d420bd0ac68c300410921fed06c182ca415220d393a4887ad43d420ba1072e87a0c1bf20de51ba385c1414460b930bee82912a6a30ab53a4858d463fe2081ea1a8c32d41cb97d518ff68c8c410ea16dd056e8ec8aaaa31f6304a99a5428aa30c010b3d8be0412f569518fb1999441712179b042d82dac19d61ffb0503825ec2eaa565185a988d9acca30c01042487ffc2fe21ff10ba0835ac16d654510bcd82a1c2e9a17890f94827b413dd5451860087d8ce9220b6b0bcd859ec171217550bf882d4c8b221740bfc8c30043fda1f633e309ed84ddc27b1120489da44a3221ee306518358c1cc616dd072e88d5c157a175505a9916442e8217f1162d516462ed60aeb0fb585bac1c0e0c071f02546463fda4c2124488358c1cc616dd254883972ed230c0104138249c16d609eb06b58296c57014a918ff687ffc1ac60abd3a4882dac2f360b890ff8827bae9230c0106b587fec140e1741058685fc42d9948918ff685a8c68be7911072e50246170e1f87042382dac19d609eb0bcd8356c3dd63706bd88c30043ffe6c1126109b44479be1fff069f859f46ebe0d62b688c30043fda1fff34889e444507e0e5cbc88c7f0c71fe0e62b488c30043fda1fff04138309c1c4e345f05b587dac2dd639fb157d82e1c154e0bfb05c485d041cba323106d087f0c17260add043a834fad8230c010fb187ffc3dc63cdf28f0830043fda1f630fff9e7842f120b890f38834fcc7c21e7d06b182d8c12a60aa30fee85d54d202097b06d0833ac1bf60874b1f0c7fb43ec60e5d05c382dac2cf61ec70baa8248c12a60e62bcf0c7d8c10b639fb06758254c77c151e18ff682274114623571c3785d52ddc30c01042487ca42f12179b042d8296c16d60ceb04f5835ac3ff60a0705c382f1c1a4e097b049385d042eaa78e11c379a582f1c31fed0fb187ffc2fe25f610489940041cba356f069f57d863fda1f6304a982d4c73f60d63055e87b32f6c316710bc485e6c3f36085b052d82dac3ed60ceb04f582e1c1a4e0beb046d82a9c12f6) (ReplayFast.packedGroup 6 0x4b0598c0833ac1bf61f870513838dc14ee6d058be29a8e29a0b0be5062a82414597a1f571c10984142fa609b337028325447456105846582cd463b60d231a6d5b8162e562970a702c2f94d3f20c950fb482da4ebf216d725025a816d8720c74a502c7d9ca4097205840187ae2a40b176f040087e24dbf20bef0ff787c3c3dae08e70677825244e2a36d50fd9821cc18e63fdd0f978207c2fa6083305198241415e60b4b0b9585aac19e60c33061c956e415023bd10fd8829bc104a65b9359c5b7e618c20e611f105d7e62ec60ae3044b87adc601233c51f185a7e62dae0def20fc87b5c11ce4d78a0fcdcde418c20e6105f285fb43ece176f04828341486b26b590f978373c17a61fd30619880842fa60833051987fcc2d16172b070582fcc3f56222937bc835946c5a0a9505c185ff442623d230fbc5bde617ca17631f1082694152a0b650b718907410060d7904215cde62ede1f6704828f1d43e5e24d51ce48db529af362b90fd085dbc3ece6978a2bcc300450ba597985b09fae2d2f30bef0ff787c3c19de3c75223c8ea34a172080105e9823cc17560a81111485ec43d1237c306d982ecc2f663cf50419828cc1266174b0f55822ac13e655b9061c511e6100217ed0b448f2b413660db305d985ecc79ea17d30419828cc126608f305d585d2c3d5608ab04f9888a418720a39040f956e41502175932dc87c74104a09990537556e62f625eb8b2dcc30042fda09210bac87c7416ba094305fa82bbc50ba7eb9847085d02bd7308010bf6828043d3227f106e082364127a0843072189a6c2f86097504c658ae68c72176f05f787fbc3ece0cef1e3a974e4751a0cf1259c829bc103e08253f9c942e62fa609b3205cce72477297f39840087e2417a61fb305408252410e21e891e7a87cbcd6735639057752ce610021fb10f448df0c13661e991618574e6100217ed0b448f2b42f663cf5049987cbc13e60c39051c8207c15de56390412829bcbc731e9904cc938e6150217590f8e558e61c1a2acab31cc5a4c122546398630839843ece4c38b51cc7fb4d8723d3b291cc2d8c18ea0a7505de87f741cb96c39905a87fb298730801054082f4c3fa60c33071985f4c10660a330499826cc2ce6170b06b9831cc1616176f0fc482f943ec642d9067885c2417de1fef0f8782bbc70460cef119d825241c1a0ceb0be48d98c3f0e0a27296c82fb4195a081f1a5a82e54104a0a6f0b52834a4190a0c11044c8326414620dcf0f8d8af843ed60993049d829e2a5b336cb12ba87cba85b31f8905f2832241b621fb13dac8252417de1fef0f8782bbc19de233b0706833ac6cc61f8705138207c696a36cb0f97829b41ca20d650bd45ed6614de0825040f5ad6610020c61073082a02a6b3275f0ffe8ca6a86b3080106158f1d416660c6107308f932aab31fed0fb187a8c15465959872e87f0c122549598fc48347c1c6e1fe704a450566dcb20dcd2b2c828fadcb35659071f53966137e0dcd043f559661c1a2cc8b32cc7d8c5c9e1fad0f7185a4cf7314a59842488bac74220ceb047587a6c10b61fc70bc482e24cb320c01042487d8c5c1e6b9906f888ff413e20c690bb8837b42f8216870fb5821ecb7321ee30f499ee66e48217a2adcccadac3cc96b99842487d8c17920e5b04ad82dac3ed60a870443837b43e9a0e530476596662eaa3afd1da15e66617923c2b072d5a66673a208aaa4ccc250c1c861ffd1ca7586668c321754a0ccc36e42ea97e9994a78219459ed6e99866082a029d330a0d1d088b86c671231d11a435ea6616d6179b05c487fc415dd729984248383446763389170d833ac11d6085b1401890ac2e363afd13085e2661c1a3a110675823ac1736085b047d85bec1bf6178905c495c6463a22802ab8cdac64ce330c010ff685d041b426770b58cc30042d020a2119be85ed41b6a0df10ff88f5ec5d863c7cba8cc7d8c3f5a3702b28ccd0dc109145198424827c411ca28b0b48cc300410920bc9072d8256c16d61f6b054d8366c2ee216810684558661a0e0a87250c5186668f61f62bd0cc5b9457d61755250cc27b4e43335bb0fb15486610920be506a485f24981208d3066983054122a1715044a83254c59257e9065f93fa410b60ceb04bd83834481e338f0baa53fa62f120e0d191555fa6a5924329279482cfcdad26769072f8363c3e7e1f89042485fb43fda17630f378347c3fce16e305d587eac18d617d3051982ccc15e6170b06198342c3f960a7304a494ba42d8674690bc4859c42e520a3f1d7f8370c91d152e9842485fb43fda50e9071f950c4d4e26ea90b58859c42e5216851d7f8266491d30e5d051e87c72a1d3080105368e4c4eed20a8104e083304147177698b7883144b3516769840087c04110217b714a08335c17561fab0be9828cc2e161fcb33345b5a63ce217890bcd87e6c10b6746905b587dac19d6091b041d822ec1a4e09db0b5d87d1c138e089b04bd87a1cff516669842485fb43fda25c31d1185b0c3eba1f1d051e83974e8d217890b3885ca475fd74698bcd87e6c10b60a5b05b587dac19d609eb069382a9c3d0e09273ed45fea618021f6306c187e9410460c230baa8e21c12260dad05768c1bc83820e03059c85a04649d7da98ff687d8ce4820e63072e9a0a45e4279e11d918244ab3531f890bb185b8c2f560c6b041982ccc1ae60a73150d5baa63ec617890bcd87e6c10b60a5b05b587dac19d609eb06b58246c140e08db05538226c3d0e0927184185d5491520bad048997d842fe241c0a454c30043ec609ed1c4382d4cd58257a1196d94a829e5308490fb182e1c2f0e409105b587dac2f36167b05438221c64f61788a194c2034dc520b870bc387e1c108e0b6b0fb5833ac13d6179b0b3d8341c150e088706ad87bac2f12397b05c45b8a68f92179b0fcd8216c18b60a5b123d82dac3ed60ceb0b75827ac3e0e0d27046d87dec12f61e8705fd8249cd05217553784859c480516829842487d8c1552166513c4827b2805308490fb187ca42e5209ed1c438394c91223d46a3e4c21243fda))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68b505b1562d618060d74b45ac7fb43ec60ca30b5196562c16b0e5d04518244afe6b1f8905f282f2c3f9617d3051985a2c18e63e3110b856cd614863f3d0b9552cd64796733585418290aa66b0c650baa58cd618e62a31178a5f4d63f120be505e585f2c3f9617d30419828cc2d16172b0705831cc17e60a9505218b9c412917e35860087fb42daa1ed51be45d8d6d46a1755042487d8c2cca0aa91af85a8d63ec6167b05bd82dac13d60d2706c38244c175a0beca61ac2a4410f1743585f287c547c6233c507215e0d66d061f62ac1ac36b42d222bfd2af85c0d664563388a81ac21241ab61f3b05e485b9416a20bf8a7eac209c124e0b6b04f5835ac1cb60a5b1b835af56b12a16e511615cf5610ca79d4a9eac7ecc8b2a17d32b8a5f7563ec60d5b0bad833ac13d63fa10453928228bab088323205e7563fda1f632048950c4506e091305c48208c2f361f9b052d82dac3ed609eb045d85aec124e1f0505b19c90453fa1f84a96ac374c58020b6f069385c9c114e0b6b0675827ac2f3608eb0bad963562f1237670424523562d663c5d059982c0c15560e42bfaac990463623522b7aac2004487624bd18fe82362ceab08e5228c85d5417123a9104bd52d562fda1e6d145b839441a7a0df4beaac28641c320838b6aac212417ca45953b2a87aa42eca08830f368b8dc1a4638fb051e98654135e0c7f04828836ca4322e50bb2ac7e2417ca17ed0bb1825242f926055148489d7c11060e430b95832ac155617d3049982ccc14960bcb06c585acc3e3a385707149325410a60a94b02ac5fb452360b03072185cac2fa608b30525834ac972a09af04829ca641c7d4b9585919ce5618da5395840082cd43e7a0df50f9082542db2b0be515d882d94c32a38fb171b516562fda1fb3063985f4c1466172b0fe58e7aac32b0b0305918b8dafd2b1f630ff8950c44c120b89048985e6c10b60b6b067582b6c12f61e872c4a9e25413da0ce506c985b442ea94c9584008284415021f351d5d51256134620dabc4accfc4b12b08490fb18356c3d0e172705e48dc2413d97f1585b58209abe2b0be5055293c562fda7b15064255c562e563240b38ac2f94140a5b14bd8ac7d7415095b15b18a8215c6bb65314b98ad905417c9531592f29a852c62b4a152a0a95f9414ee16d7248a828f483ca17d3046590f941a4609a312ed524562fda17630f8e82f2c3f9617d3051982d2c2e561fab07218250c110616e31d2d834dad42b68a125325285658020d270b938229c16d60ceb04f585e6c2eb62fe70b6b5505612ba5014b20ac5c54de49441585f282224162a0a88b40ac21249b0a1f62b80ad48649d31501585f29a28494ca09c5042b829dc8fca7065071b55f9617ca1715277251f962dae0e372df2c7fb4e18a1eeb105d827ac3d46279ca1f2c212441b62afb1cfd833ac1712178906ad87a1c7af61737059a831342dae086d04f88da1a83cb172b11ad8390abdcb0bc90f7885d029dcb17ed11149bc9414ee0bab0bd587eac161217d30419828cc2ee60af305a585cac19e60ccb059587f2cbcca1f1d051e9dd942fda1fa1061c85cf4167a0e4d071b85cdce18a7465105d5dd9610920e370b818310c18060b5730b28db0c56421f990b6b87d5c110a08e5070294864e2ca173718ed8348c7a763d170675827c46ca17165ba3287fc459ad61658bf685cf4167a3c5aaf32c5fb4103a0d370bf682f5417fa168d062187d7415062022a532d09941a6d72658b5a85d02a4cb6c3905b158996e18a7064a132dc89410325ba53c3288f6ca8c9746584d185b5aa8cb0e3738628a17414ed7865b432921941c6d68658612829da90cb0a773832c21246e7a323d2e2285e2417120ceb06ad87a1c50c20ded0f94831a417915ba5842b9bc948a4a1fa1071b829dc18021fed3bc29ba9418aa17c518c0833ac11d61f87361c829d418ea5ea528d2c32d4156a0e5d051a85d02bd4b4c450b9b5ba96109217ed0fb19711419d60d5b0f4385c9c50c2318106f6832b43d2a1795165e824143eae78a50f8e828f49a0a35c30b9b5e296179632150be982d2cdc0a0c8d05c18375466fa57250bda5bc9617ca0c952c12888a2ae4b17ed2d9287c742fea3214ad92c2d643e0608433702822ac2fa60a3330828d10c2e6e0c99055a82db4617a0cd6a292c5fb4151209b306d982ecc2f6617d30419828cc12660bcb05d585d2c115609f30f8e888a41872093d04218ff0c1c8572258bf68207412ba50c50b9b8206417ca3ac305ea92094192a222932c29609617562cb111d15209614ee4ac50fd0838dc3fda7785236296f1418aa233b067587e1c1cba6c39181656f1617ca718505a585d2c3e9617d30419828cc11e60db30b7987cac181623a3070a9bb146d865c4506758c604597a08d90bfe82ae412f20842b762c5a64597a233b0b6b833acb60946c58ff68309443b6409121a852b16a28a0a89042b83094e30a174b041985bcc14720999066b838dc6e7a70c50bc482e243ce22836b862dad14180150c5b1229591417aa0c0128a282a2410ae6585053b83094e68a0e37142e9ad162ec20ce10ba05cd16184a71850ba5820cc2de60a3904cc8335c1c6e373d191e85e24e88a1e71067588bac3f0e6a38a8a2c5fb41b6617b30419824cc2e9609f31e5885a32ac8b17ed06b487fa410ae23a31be1836cc11ba1f5d3520589163f4208193f425f11619d65c458fc38289cd4714c45a7028215ae88b1e871430837b4195a086d064682d2c2e9617d304198232c3e560bfd06268210c2dea0942bbc2c37ec647a0ceb062a8c602f70b08490fb182e1c3f0e0b6b067582a1c1ab617271430837b49b0b0dad04d68f984179165859114829dc17560c250be982d2ce30b0c8d0b46832b42d8636e0bf42c5b5c960a0c55071b85fb414ee323d2d82833ac3d0e17271430837b4195a086d3f8282e1c16d608273c4285f4c16960a8d0bae83232f10b1f630465826ac149a0d230b918398c2f266638bf82c7fb41cba6c3919be831d41baa0d3506469440418995b058fc38289cda09) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa27386283834d471409d860082124f23a0a41072085f843fc209c905d385a5c172e1f97049691474aa3a1fa70ff48383415c20831191e8bb84b889551db5ac998741871451d8be28239af23b4c1d06eb85f5c2d1e091f06cf8217c14be092d070682064ac3a761d8be287dbaac3b461d33a659876895a0a38a30ec59ec12f60b6b0675835ac1bf65c450fd09c31418720a392256823da983b08010fc4955b43f426d6d33f6838c412620d310b988395c106e09b70fdb83804120223a30ff4834b4ce2967ed860082124d6b24b6d0ff4834b4ebda094106a087cc411620bb7063b9c9b42ced75ed8400903b4e1da64ed041c82c8415021f412fb69ddb4d5d961ed84248257417fa0cdd0fba85b0c195a66cd1fd059bb62fda0b5905418fe043e396aed870695964467633893cba8d98c5c360ceb191587c3c3d360a271fe5593b6100209d9056082a041a42676d3fb65c3b62ffe2aeb1ced8289a81db0e0d1c555fdb69eda5f6d861f87b3c88194f6dabb69ddb665ca7e34abb6c3834d6d9676d857c85de470421699071c5adb655964daca5b6c2bdc2fee080f0607825dc18ae081932365b5b667b6731535ac9c5b2aadb0c39051c82064c2da33db398a912b4e2db0c0f0be285ddac2db0c010424989b412820d41071887cc411620bb7063b859dc895a092d062b9c9b61b120e0d1b9e589b688da7315225682bdc2fee080f0607825dcc8db0e0d25ba511b616120d2d283693eb41c1a0ae11c55541b62ffe2aeb0513833ac1c1a0ae118c053eb610021f8929d6824c41a621731072b820dc1c0209012bf254eb648aa6dad061f8cb9415c27e34b6d6d96b49b5b0d0f0637956b61c1a7974b2d6c383415c22acabcd6c2b84881959ad840085fb419a2720937aa87b04103a1f98bf56c32fc127e173f071b8397c126e0b8f045f8205c163e095f2c96830e4147224550f5782414aa5a0c2f225685bdc3fd20c253856512b6100216890f448228413820a80b856c20042fda0b09059692cb4ce5a0a810bac87c741332472cb396c7a648e5b1e6f0bd29ded47e623500a596c20042fda52193a9687c742eb20a81057787a649999752d84cc91f32aa5b17ed060185a64547a0c42ac96c7e84d6b224bd0b7b8e5e43fd20c25251683414120a0c2f0f578300c188638210b4c8d07412f20838a516c2004109217ed290c94f3413b20ac1054085c841a426bcd071c830bc56021eaf23e6826643e3a0a3d0b8187cf41a4620db051f833ac11360d5b21a682f228f9b1e6f0bd296f36ceaa0aeeb5e6c5fb4180616991d8d54f36100217ed041c82c8412c216c1066082304939a1f1d049e98b3418860c030617527361092095d05fe833743eea0c430b61832b415063fa10f5799b3619d60d5b061d87cec3d0e16c705e49193413d962cd85ac8e08c15de1eaf06429333643fa6754ba66c2004faaa17ecb266c5f142e1d44cd855687b0c192558cd8b818310ad19b176324cc87cac10660c4b071587dd419ba17130b5685b0c46dd574db5a6824bace9b08490fb185c943e4a1754b5a6c34eca06a0c65261a54d362d12454d0f4450d363f121ea905a88252417a20c710b56830441a51454d840087e2413620bb11d985253610920d5b061d87cec12f61707064387a1c2d8e4a4d3d2682f248c9b16e515f55e93610920d49063298662949b1f6335ea827b43dc61ee5299a87eb2b89b0ca306b682332989b08010fc482bc44661644dbf8a836ea889b329b0ffe85d8c18665ca11b8d828cc1606369aa026c20043f120be50fff82c042e0216e10f70827841bc20be107248369c18ce0ae706f38345c2e2e0c9704cb82814cb19758d8ffe923542dc5658db0fa87e84981a0819340682f94851a1f53060a824544452179705d585eac2fa608330ff98382c7f6259f51e5e8241419720d6704ec85de2851b548d06aa8b0047f6217ed1ed194232a91b3fb12d8687f9c2f2e323d2e22833acee1a233aa846c359cbe1a1f1d3a0682f2abe1b0b590f818fbf41c85770d84828f2f41ace620d3faa931c2b61b17ed0bb182b1418aa450d0f8e82f2c3f9617d3051985cac3f56550d84a18bc6c1c85450d860087fb4147a6c0d0bd387f9c47020ceb0475837ec3f0e0e5d0bcb85f14d8720c17053a831d4146a1741055a8385c1b9a4e04b106c2f941b4a720504018e20ad81b0bc50fb35303612ba780cba06c5f4c2e562b40b206c3094e0c9440da90c9e262f01b081938069a0362f2e092d0ff35c0363fda0bfd1fd894fd412861f2b04198202c189673f51e5e88e0419d60dfb0fc3927d41cb973f58b4c85ae2a7eb0be50fa982454445279f505d58f2f42fa61ff30f5c597d62fa60bab11145e7d62f2e59f5a2ba9e5d43fcd49f58ff38cdf41baa0b74b0fac2f94d1ea0ac50b8a87f94142a09c50bcb85e9c1ba61fe9217a94bd4797a3fb1227a54bd62ffa1699132150bd67f6244f51e5e824141ace321516d88e0846c8544f5a5ba87f9af1eb0ceb04759ded2d1eb17ed31ba888a4175617ab0fd585f4c10660a3305798212c1c961fcb061c828e4e6ea6fb50f8e52dd6125a7974b9bac5fb416ba4874b1bac7f9c10323fb12e3a919d492ea179704969e5d48aeb17c50fb35e5d68af2323d3e228c60292eb0dd30bcb5c5d619660ab30b5985f4c14660b3305e587bcc1556313cab3ac7d9c2f8a1796a33acf2f4120a0d67190a972d294eb0c010b938f68c19d608e105b088ac2b8eb17ed383a8250c3e5608ab0419828cc18961ef3051c921d611ba0b74b83ac5fb416ba0a39203ac2bcc58361ef2afdada0541bd96fb58b9e824f413e977b58600835843ec21740a3dac5fb42e567eb51be85aed6a76a081f06e282dbaa76b17c50412829ba876b1f8905f285fb42ec61f1d0581824f418720af30f7985f4c14660bab04c585b8c1c4a0925054a5fad61002172b045585f4c14660bd30f79830e414721759100a5aad63de627f112185cad62ffa1699108858ad612860e430bfe8e082b96b17ed1c1087c741c860b5934cc592d6f06a0bc8a25ac358cf16b) (ReplayFast.packedGroup 6 0x86d258185fd4150643dd0fa08e9c42e6a0a5106fa5f08e2ec60ce30bef87cfc1c1a782334115908e18d2174d06845e08edb860bfeac11d44041099682385f282814f7860d051726834bc17fe6d5d0ffb827149e860a83060191f0e2fea0c42bde1d2dd417fd5bc3854192f0ad7870dd305ff52f0e18060c42b9e1c7fb41346449506b182af4161a16ccb6e1c5f142fdd4dc38600821243ec622c31fd183194b1860bc906a985a0c16a22afb05e8825a411226ec3840485d029d87084906ad825ec2e0e0bc929618339413e222c305518f45aa58717a53f4c85d5468ee3d77067282794aa8673d50bcd9996416d60bc6ac61c212411360d5b04bd940d417920b510b729066417a16f4385e2837ba9e87172b045585f4c14660bd32b015ed0e17ca7343121887f947499734385f282a64622257fca1a1c5fb416b20d590f8e9160c76e20bcaaaa1c2124171252193a015e50e1a4e08a705b5827ac2cf6175b3d2185d528287171b064d82dac2dd60d2706bd9590eb67a1754b321c7ffc8c8717c504f75e90e10920de90b7482f2294870d130b715c90e10920b090596948645c36338911c09296419d6086904759e6628887092105405e10e16461f3cac21c2124150e098705b585bac1cb60c9b380182f22bf070c010b508fc429f071fed06b68328c119a0d63055e8836ab70739fd11145ae0eef6a3706a5c1c30e41472362105ac9160a870708010fc4824c41a62173104db87edc12024a64a2c1c20042fda0a990b4c891029307090513c18243aa3070b3f0ff39fa0a8307086539605fa0e3e7e6e82af41d9c0cb5056e83871b8397cee05768385f2832547c6233c52e015ea0e11ca1744ad41c7e2417ca17ed12188f3d414660c7304c5822ac7c6216890f44833c4989a094905e9834cc145217d3059982a5415e60c2b061c828e416b20b7912115dc0e2fea41dd308159c0e17ca5003070a87da4fe6a36d4a581c300410921fed191e8a17442521741065485f443d4217b5063a9b00c3dba0b871c3c824d292077a0305f25c40e17ca7a033081c5fd4889a49990b95822ac2fa60a332b01c7ecc17661ef333be5e80e192a222905d587eac2fa60a3304d982bcc1866551cae01c5fd493316c0384969a81298076c392a9e5d00e10d20bc8aa01c25f41769640385e587f2c2fa60a3304d9831cc4d6170038b4885f42a00708010fc48f3d42d121e890678827043d626abcabfec20043d721ec1055c5eff617a60c330be9828cc13660c7323be58ff610021f8905f28325444520bab0fd5831ac2fa60a330599826cc18660a730f449bbf42d1161fd842487d8c185a3dc2af7ec2d44a3b96efd8bd8836c4766176fda62685a22adfb09710f389946416d6177b0f7d99c6295fb7b7d39ee5cbf63f8a178905c4825c43ce2651905b585c6c1536177b0f7d82a1c81fa0ceb04758a00cce320d550bca9f1f281fb0d5b0b939d4f458025fbca7beca424497a7e5cabbed8cf4ef69677d9f18954728efb3e31205c5edf61caa2c0119c482e2478560d26a9bec21243ec60d5b0f438dd043e5a08ad0b765d5f618021fed053a9469418e9797d8bf682f4c1a6617d3059982bcc2e560c2b1bae828e2bcfb3515213e5b9f6a5ea567d0630989f2acfb17ed297a989f4d6b20e6106998bab416660b591d0a589f68f6a2b40a13ecc854a0f97c7d860082e242f1226d10b48832442e82177106d0994642f6a0b6b047a8d28aa0fb342911149cad4b9697fbd8f5085d02bf7b084906f6831a46af977bd85bf91ef419d65bbca3dec2b146a8e081eaddec5c9c9b796bbdb25e98cf458020d270b9382dac19d61efb0fc3954f29b7b2c01389e5d6f6cb7a0942aadec36d418e965bd8bb1906f441e179bd8ff687e1c144e3d3b361c87a8c5e6a0b62a0dec5fb41c86094305818fc529d7b0c2536ae5daf6196665f538ba59af61bda20630f7c5eaf6e18a72bcad5ec79e415296abd9fee82522957b286706075caf61bf65c44a95ec2124647a5c4506758356c3d0e0ded06b682db4c96964bd84069ee14e27a633d0675837ecaa7970bd86b5823ac3dd62afb05b5833ac13d608270b938211cf169673d848996cf46ade0e5cad9ec7d8c3da60ad304895ccf649560d62a99ec37341c7d633d8475889c419d60d5b0b939a05450c1753d8fe296352aa7b0c010ff6829d418ea0835061a9c9941cb9713d86ad87a1c2e4e5fb514305f8f63f1265dd35ee950f444520bab0bd5831ac2fa6083305998212c1c960a730682899343f9e0c032c5a82dd41252583caa1ec34144c9a1fcf06019c0f2b07b094905418394413e9703d841f8397c1c1a655d0625820cc3e567334a7eec5d8c10960c4b0be9820cc17561f2b18d05af761cbe4bdd8496820fae7bb0e0d381a9ca62c7bb55ad072f50f762ec60a4b072585f4c1066172b0bd595432cbbb0e5f070692dd4107d59ddacbc83002d3bb1ead0649527764176247b2c6a5477618ca0bc8b0eede0d4742141dd840082f942fda1f53060a824542e2a0895064a888a4175617ab0fd5821ac18d617d30419828cc12660b330f99826cc2ce60af30ff985c2c10960a2b0b958382c16560c33068587f2c2fe60a733f56999743eaa08d5056a82f9c186e098f070f8237c3dbe0bdf041f824b49ab95d5d8ff49b57650ba6264a6aec20641c1a415d32aecc8f496ea45790682971143f9e0ceb2c5a98576195a2860a0aec5f1411dd7e5d840087e2411a20cd10708824447279665d840093a74813a0955062a9517480ba0dd722ce8db0c18720ac1048282a04c0ba0caeaa2ec2004174e459d1b61830e415820905054082d9cc0bb0d2133b65017610021f8931ce838c412620d310b988395c106e09b70fdb83804120223a3069695f92c73b080122ce8db0c18720ac1054083484ceda6bcd18d65167610027e9d051c82c84150208c13376824e4197231acbf4ec2764aa5a245518d653a7610921f630f96822b4162e08b7065b8313c19be1e7f06bf82dfcaa3a092d04fb87fa4184a09ed054387a1c16d60ceb06b582e1c1bf6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d315a05de2e115e29e520698390a8f174b8b11555ee2e17ca1ffd0f528c2da97170be505029840aa7171763057182f94140a300927a19bd0c17ed758b85f285fb42ec6089530c585df43efa0ae304ff830949415618ba7059062e18be7e8b8be285dbabd1717c505775ba2e17ca4593050294b4cea161fa126858347c167e470b0f57824149c1677030b7b9ded499a60bf52e01911342e5608ab0be9828cc17961ef3061c828e4e5a670ad06175fc2e17961fcb0be9828cc13660af3063999df28e174b0b0bfa96c2eb80632a13cf952c2e44520bab0fd585f4c14667d0b8579830ccda171fcb17aa5342e1c1a4578ba85d482cdc16169f068f83834ab5a6d5d0bfa82414697a1f7704579034c53ca4bc2b705dd82c9c1717f520ee5d82e2fda17630bbe87df4167e0e0d36ae9282e17ee4f4323e15482e2ec654730bca824141a0a440b057182cfc60124f432c895102e2fea7bf2bc05c210cd6b20c8305f282f4c18660d331b1685f4c14660b330bf2835e43fe61fab061589072f7e71f890bb19b7cc1c4a092505928347c115e0bcf373e9644adbe76ef330f99964c150632a107219e7ce2e5608ab0be9828cc17961ef317aa587cefde677032c895fbce3d5e35150b7b5bbce161259130f57830bc6942321505418ca84a0fa62b50b9587cac115617d30419828cc1be60a0b04858292c1a560bab0f858312c3de60aef1c118200417ca17ed2729995cc2f92495906b28394415f20b2105ac8e9c43e3a1f41066090b4c5b025f150656833ac3cde2861066d879c469c96573840087e242fda41b3071f828fccce61f1d0b4c82f54f966083904a482c842d5a42d31d38599ce10020c01051e82d64166a36c30f9e82b0419320d230540879bc73f62afb04908f35aa8e755ad068f82cfcc20616f7290c9c90c17ea444d2e0190f742e561f2b045585f4c10660a33045987ecc1be60a0b04658372c17960d2b04d582eac3cd61f7304058312c2e960e2b0b3587bcccda6573305419394c15de5eb3071f906ce3fe209a3166b57ace10021f890bf69fccc147e0bd53e59825242d5a42d30fba82a0461360b210fae8db0af9670801042482f943d520a6d06b28394417924ed3057c8396c74e209d905b582304104e68ccbf99c5fb4406e1f1d05ac82cd43e7957338f57824e4b6664933051f56cce2fda1763060187ff417fa0c2f1ca785b8c406e1f1d0bc9896dc8a667395071f514ce3ec65431048982994b799493384249f0cc1b1a4e3324ac87aa417927a99072d538ce10021f890fff831242d5a42d327e982a049da6086d04b685e4cfd2a0aeebe19c200417ca1763071f9af4c2d5a42d3054082c846d864fd32769831b42dc60ba5185b913343f321711390253f4e17ca17ed0b818e53c3e3a1ec305d28324ad7a708010424925643d520a6d05e48396c16d6179b05c487dc4e3a60a810b9093b4c129a1703044185c8ae3a70801056085b04118242d330f682ab452dd4ed38400834842e420df4b369cbd5414720c390f5792cb4185e72d3b95a91ed2a5a76cd3065f58b4e2cf22acaa169c20042d8208c10fba5b34e1c1a78d2a669c23ac19d661dd1d0887b94750578d3b06982b8413fe0c5f37299240c181d60d3862f91d4a81a7172b045597d4e2fa60a3305e982f2c3de66753b5ac8bd528ea70be53f2983054122a09ff2481888a4181e0bab0bd587eac10d6440d0be9820cc14660933057987fcc2e560e0b061987f2c2fe617f531ce5f94e13fe72533729d840c181d4e538bf685d8c18061ffd05fe838e42dc61f1d05ac89ff2e4a70801058491034120a0d05063785cbc150617f52e0190f741806371b190a87cac1156507d0419828cc18961ef3040f9ce4c10720d59054087d042d8208c116c087dd419d6615cb9c9c200415320c99054082dbc14a21721397e837d410da3340b2c9d840c16ed459385f2834542e2a1fe5050a9c64e17ca09c50b629178c2d8671132c8985bdc1a3e0b3f0577879bc91260bf52e0185cac3e5617d3041982f2c1756166b3e319ded461020ceb06ad85c9cea7a4fa3137d8296a91277b133bda835ac11d60b6b06758209c2e4e17f52e018398c2e56333127d15ec4ee486308104828341419d60a3f0f57830bc2e0e0c870f4396ef450c20ded0656821b418065412ac89c3834daba45793a915c44e13fe0c0f065f82dbc103e0c5f07069e6b415c277bd04828341461020c6f0b97833ac18061707064387a1c50c20ded0656836fc10da54138bfa9700c150634a1190a85cac3e5617d304198282c13560c4b0f55859accfc644cd29f198cc2cfc71f890bf685f0c3e3a0d1305ac8969c3f5953e38bf6820742eba1f230b9187dd41b1a179306088c64411d945e38600821242ec61f632db1827fc181e0cbf05b78207c18be0e0d3cd682b842f2a0d05184085cbc19d60c03070d8226c1ab61e870b938a1841bda0cad397e9700c3f36172b0f9587dac2fa608330b5d82eac2cd60c930b7185e4c122678350b4982f244252319104b887f0414895b638bf685d8c3ec64ba305fa838342dee0d1f059f82bbc3cde5c030b9587cac2fa6083305e582eac2cd67c633bda8c20419d60d5b0b939d4f49f460a5b1cfd827ac147a0a3f049387c741cc60bfd22668208c7a8616e2be31c5fb42ec61f6306b5823ac16d60ceb041385c9c9f462afb0731828f410461f1d051f8244c17fa44cd174d53e8e2ec61f6306918268c15460e3f04899175494854ba3b151915e42dee0d1f059f82bbcef6a08eb11388eb0c19d6086d071f8a1842fea5c030656828fc2e561f2b0be9820cc17560e2b0b359ea8c742261dd05728ea0af54717630482834143d5e0c2f06019f48ac54717633a919b574e4860d1f059f82bbc3cde0a3f04828341461021eaf0617833ac1ab61e870b938a184c3fa0ded0656838fc10da5c03060185fd42e561f2b0be9820cc17560e2b0b359f48e192616e336ca85a64771975238b7b87ddc17ee4b6d191e97114a57a0d051f56833ac3dee0e1b044d8356c3d0e17272dde8a1841bda) (ReplayFast.packedGroup 6 0xa8305e5834ac115609cb042185f3417fa08030f8e90d0c2dc60b353c215c5ee17ea5b0aa8bdc20043ffe5bbb05fa82834654234a105419700c87ba65f10b9587cac11561fcd0be9820cc14660df3050582f2c1a560bab0625859ac3de64e53057791eeca43265730617838e49d860ceb18408b6043cde1f413dc582a0416423542a3ddc5e541a0a6ef2addddc90c2f2a0d050bfa9bbcaa7771f3f36dd9ad64167e0d1f2a555b6eeeb760cbea6ddca414179175bb86e98347cf37565bb86019cb4c128579bb8bfa82cfced7a7d3b3cbe90cece56a0c2f3b5d87bcc146608ab2e015daee100217ed0fb1828e4187227f1044c82d7413320aef05408250cd76a1e6f06ac822842e5608ab0bd287abc2fa60a330702823943f660bb315b885d547c621f090b3d825ec2d620b6b06759060c3ff60a0706938289c12260b0d27c190562867763db0bf65f4ee10021f890bf682074dd566fdb07219d0d46e36172b0f95822ac81a672d30be9820cc14661eaf0617822cc11e60a4b05e5834ac17561f7305d987bcc1c0a0a39061c966b412b2481b05779aed43f321e6f0472827042f4a1f093ca187dc4c95609a327d1838fc17520b8d29ca5bf6e2fda093d061c82bcc3de617d3051987ecc179608ab1f188c80c876963db8f8e93f2c17957ddb85e98dc6c55ba17d3049e8f7c2abb717ed057987bcc2fa60a3305e5822ac60121f1ca8edd8b6c17fe0dd30706990343fee5adb06758356c3d0e172730fe93962b5b708eb06fd87e1cd872757d272c58b6e17ca17ed0bb19f56c2efa1f7d067e87adc183a0a1d04ff8374c2fea1f830b9587cac115617d30419828cc17a6080b0f79828141c1a640d05fb9ad6486b655ad06828d934f6860e2ea1adc5f141bdd7d5bbb2d8275c18be0dd30bfa8ff441c1a640d0fbb9de2c120a233b0675823ac1bf61f87361c85c7ceafa0dcd0f8f5d96e17ca785b072a8355458020dd3069385c9c14ee0b6b0675828141c1a4a750bcd823ac2fea0c6f257e93e2c181d785b85f2828141c1a699aa42dc30043fda08eb042d823ec2df60dfb0fc39faac7a76178905c49b0e4a736174106d0821d43fba0934a9cdc30043fda16810510821d4177a0db4a6cdc2a6c2f36753d0bc48feec2ee1799b8bd29666e4fc279bcb4cdd3c6c18aa6a9b053b85fd4f3565c030b95822ac2fa60a3305e587bcc8d373cab35ac97c6cd7696a9ba75e820942f8a17f5222688cec19d65c030475837ec3f0e172b04559b0e42fa60a333abe82f2c3de6716d330d9026ed6b20a6f2f8dc28e490360c38a78dc5fd4889a611b053b9c94c181e6b59348d88cec6cc656590675823ac11f616fb06fd8351cb8064f8b3969936b42e5e2a131ef15a46e120a0d050637979f42e5d611ba75e94af4e57a0ceb33559586c10ae5912ab0dde86ccc37173706e6834daf4376b592d0dd700c9f1672d318d65c86e19d672bca90dc27046fe1621bb13585d8a84371f8905f285d8c2fca0d6505b282524d3ba16e2a20dc250c4c820bfd0ffe931c2903708012f1c85fb2a037080117aa82a0c9ca64ed3216982a029fd70be5064c82a9410725abd13215efaefe560e5506aa8b0041ba60d270b938229c16d60ceb04f585e6c3df60947047585d6c2fea69eaacf5c2ca44c5569ebb5e1820043f125aeb0498834c42e620a49072b820dc3d6e0e01048099c54b3ba0e36ad75c27fc7fa20c5f31758cb94c0d562eb8f67973acb3ba0cbeae75d53ac161244eb070692bf2a9d70c0f110d9dc0a89d70b8f0b7b8bf9c15dd68ebbdd59f9aa91d70b6b060d5c3ae10021f8905f285fb4102a0e153eb582a0414a20af90fac832843e3a0df506d482524105217110fba823747ee17d6b840087e242fda1fff05888fdc417320dc10f8e87dd410520ce906d4826a41bea173d057c5f9ae17ca444d25358325444520bab063585f4c16660cb305399f97294d7176325d58a424c4d71fb3053994f542fa60b330b95831ac5355546b8424835ac6afa227105b5831a4b061486b8fe285e24adfa0b88b035c30043fda0d830b6a87b542d3a0d9d2a018257acf571fab05199aad2f757444d125e56eaec97a7b85361c52eae2ec6444d32d585f4c1966172b3f2e8250c14e653d50ffe8d4c2cb571fb305d5922aaf3570bd30619834cc6e3617d3051982ccc2e56389abf55c7e1c144e5264b755c5fb41c7a0b3d34cc8390acd57097b0f438a1841bda08490fb19877474220b53124150aae19d60a2705b18358c184608231722552ae2fea444cb255c2394198a175512b0836ead157763505e4522ae2ec67e5d3ac68c792c1570c230411982d2fe570c0105f287fb43ea2774b05a082c643e320e57054782d3c199e0d810fc087a74173a0b8f0706918ac158a752bb2958271412ed652b85f282c2415c216c50f6787c3c161e2f471175938ac3d2a179523659fd2a9c5756591b318ce2454922e1aa315c2f94140a710304bb82b84cf965659119d8d98c19d61e9b0b7d837ec1a8e0a273c1582f143e1d782b99c48b86c6456177104428360c161e1f0f0ff88a92412fa55bca7e5c5f4c2e565c02abe5c21945bd967cb8f4a85e5418aa090506828343c1c1e1ecf3d659700cfb97222905d587eac685217d3051982bcc2e160c3306859d32ad3970a991c8d99db2e3970bcb0415830ac2fa60933059982bcc2e160b0b06999d32c147146cb84f897d2af597172b0f95822ac2fa60833051982f4c12160bcb0f8587bcc5eaa74cb840082f943e1e38232fa5827c4fe960c9905528db0c190a0d59374c5fd2e4c1a0b0eafa5c2e245c120b44a7a5cbf2c1861774b8fc49d52c149208370f5b85edc1c6e0e0d3ea58215c15c2640d053b5f52e17ca09c505f2828148705754b860082f943fda7c23302585b543daa0a1f04ef82e0465ca095f332582bdc138a0be505029c40aac9717f52f3e5992e10920ae10bda8eb243df609fb06fd82fec18aa0d0505b587dac19d616eb072d8349c1436089b0f438a18418b60ded0bc487ca44251604bb74582b14eb16538b20c591e2a9f17)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a3256bd0b5c177d72d792a3827baa5af0ab5050485b3285af4f57055f5f35e14aa7c26ae6bc374ca9ae7fc7052a9c86aa9af08490fb196eac3e5a0bed054387a1c16d60ceb06b582e1c1bf64c02afabc5a2cbea6098aa7abc373486b17757975190d62aeaf1eed05aa85bb28eaf0dfb05fd833ac2dd6089b062d97e0c17116357a2ab83154120a0b890ba6837c41bda0a873a039610a8aaf583504248c744abe208f505f682a1c16d60e5b05e4837c45c3609890fe285dc2acaf17f53f1e5995e10e20bc0a32bc2a0caf8d7a57871b94d9c19d60d5b061d834ec12f617070f438231c2e4e09a7280b8209c124e0b6b04f5835ac13360dbb067d87fec140e0a5b238b824dc17ca1fe7058f87cfc1a3e0a0d35c18397c167e16f7178a8281414fa09c505e585f2c3f96082b061585f4c10660a33049982ccc2d160b4b0b9585aac1c160c7305f987eac1a960d331f18888a41a1a7297048283414d52f1eaf338b830bae52f08010fc482f942ec60a3f278b87abc15060a430ffe8300c2dc60e3905b28e824152a7d35054085ab42d4a0a290bea85f0c3d194f17b4fd8c20cd42e1754b38bc300ce6694717ace382c7c17ca1f630502824dc1cbe1f3f059f8347cf7d64a1705069ae0cd40e62a7051c82264a5ce0d053f0b87b8c19460d6d390b827b2fc2f08490fb18244c45867817053282f2415220bb9059c9a85e11ca0aeea50bc7e84cccd7217842487fb4ea320b0d06a488414159a47670f5a826f41c120ae50ba95e05ec54e0c3904ac82bbc134639b0a80bc7f9c126e0d1f05f282c7c1cbe1f3f059f82814141a6de70b7b90f9c10fa0d633ee385a8ce17a77b4a1f3c7ffcf7d64dc70be65b79e17ca1fed0fb18360c138a6ce704898328c1ada0d630731827b410fa16dd3cd58380cd6b262a7051c82264a5ce0d05042487eb4949a308306548f2d2a5cf0c2f20d38300c2d3247b52c665b39eb2ce79ab35ac98a9c1472089934739259c1cc568e7842487d8c2d260a930f498208c13da1e6f05b68326417920c2f05489189a8ecf0c010651835b4119a0acd06d0826d2a6cf08eb042d832ec2f76080704838289c7fa27966aab3c212414f25efd05e85e59ee2ce5967843e8358c92cf09a305775c59eb38e6c670fd082c7c1cbe1f3f059f8347c126e7beb3333c7ffcd40e58072226888a4d6b20bab1a9685f32c4cf0c01042487cc42f120c56b633c24dcd94e084905f287d8cef4e0a250f92822941c3e099f0fcf823dc138a62a7061c82564720a1f6ebbd3c2cfc1cbe0be52dd3827142ded5ba78f9f8200418021fed05778268c892a73c305048358c1cc60a3d0b5e85d043e820d1f280382a04c54e0a391b1093a9c834f17ed0617996ec2d325b82a753c7d8c1a0a1eaf3d4182394161a17050f4293e0c10467943048958a9e15e617d305d5888a480e96ca7ba539a89c1bdd74a7872f83004ef6a0b890bc487fc42fe20b0d0ba093e0c12e217c1204087dbc17ca7beb2c038f5ecf44e08d30669824541cb60b5b05b585bac2e360e3b0b3d828ec2fde59270682829945afa17551ad782f42b24f176f0bb185b8c1756086b24e385f4c1266167905378373c3fe617f3064c8cf2a8c4f0d05053c5e89e3ec6543104895a89e3fe273c2a513c374c9d7972278b4c82a649c716227840c8eb0cb3b97c27a6139caf2b84f08eb13d69309e19d6537cba13ceb0cfd8e59dd0675837ec3f0e6c393abe5209ea3b67beab813c2f9417962a430be55009e85567fc7a9be96ef2bf8f4ec70706822fa9f8f0bfb049a829d2af8f31b1052159f1e10920ae904f482f22b78f168b06c585f4c12660bcb05d5832aceb797dc7aa18902449faa44b4a6e3c2b2c2fa60bab1114997c28b8f724118d55e71e110e08ecace3c225c3d2e404ca4e3c2eac3f5617d305199f42c3e5d7ec786ad87a1c2e4e61fca763c7fb43ec60d4304618330c132e1fb7046785e7c17be16ff054e8267413c617e3045f9ce1c101e084905f29611c3ff20d55062a824141a0a086f059782714e28e564b043e93e1c104e0c2705138389c16d61f6b067585bac1cb60cfb050d82c1c11361e8705fd82f241bda0bed053a859a416da17d12bc3823d41b217147842483524dc8e0bfb0b758389c6b4d6e4786009c91c2d021f111ad38209c144e0b6b06758246c4a1172479ad383004104e0c27051382dac3ed60ceb06b587c1c3ef61e87242385d02b08f3fa72fc39c3b2908f0ded05f6836b4126a17b53fc3c2ad411d95f878bff9be1e2f8a1feea7c3c21f418c617feabc3c30042d020db50bda830d43f596b878b8d82a1c5d017387bcc382f143fdd63878600821241b4217410410828c4193616eb04c39908c1bd9798784249a41c1aaa0dd323839421c2f127487140185c6c3e360c9b05b587dac2dd60e5b0f8382c1c130e3d7b3e43835243e5208ed0f765f21e10920bc906348d0ac3dd974878424835ac11d60b6b067585c6c1ab60c312cf5828c2a10f08490bcd8216c16d60ceb044d830c414625f830fd48ca228e0f0d8305c485e6c10b60c5b05b5833ac2dd60d6b044d82fec168e0c310518825f4ca0f0c01053a831d410427fbcb483db81c6b4d490784248a00c64560c9b05e485bac18d227c2b703c2124144e09271175833ac13d61e87052d8faaad40f0e370ff39164ae40f0c010424859c42f823050be03c300410920d6b072d97b92e80f175105b58246ac80f1fff0482836baf00f0e372c03d4eec1a3e1f3f30035c01ef3e6441aa803df76c2fd96007859f85bdcdff65ffb86e9832fadff71fff065f83094c1f61eaf0482859d4a432724305fa997c4b8061fcd0be685cac3e560d8d0be9820cc12160bab0f85859acf9f669fb84248356c18761f3b04bd85c1c3d0e16c73d0c82f229df708eb05cd8216c1712651911fe8dcd416d60d09060d85c6c1aa20d9105e85f3ee19d6085b0bc485ac42ec60aef1c118c204ceaa1e6f06529ee2c9e2a6d550b71583ee2cf217ed0bb187ffca2f6717b392183414185e4b831a1482bcc3de609f30be9828cc1266) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe7071b82cfcf95e0b092cd7828fcdbde6a070b62821f42fb20aef0f3794e3ce71e666eb6f7c5d8c86de1fa12977821f45e2a0bd93c279f71c179617cb0fe5828342fa60833051992ebc2e560e0b05f987eac1506222905218300c3ffa0e391bfe54bbe17ca7beb249b9bfeca4320cd3060a82454192a22292fbb91cdc889a0bab0bd587eac10d61eaf259b85f4c10660a33049993f743e661673057985c2c1456172b070582cac1a1617f3251650dbe147e456f33559ae3c19d6087d04759ded4f09d456fa29b82834ccde50073cc787abce61e77b50475833ac929a0c2f2973996ecf16e0a38b337c200417ca1763043e8bc54179617cb0fe5830ac2fa60833051982ccc2e66172b0705831cc17e61fab0699888a4975e0a8305218300c3ffa0e390b7189ff416ca0dd906ac833e415020e510bea9175c92b14baf842487abce61e77b506b5823ac16d60ceb05438209cd3f60d6306a49a0a4916d59af8600821241a4e1727045382dac19d609eb0b8d85e6c2cf60d070543823ac2eb677b535c382e242f120a0d1fdd9366cca6e1740be57c2f942dee09c535a787e84d45e0d27059382dac3ed60d0705438209c14f608490fb1859d4c25e087d178a8358c16c61fcb0519831cc7c62554f05f6837b48a5e16930729828fc3f5a4f5706a49d8d41c7e538f06f2514be3ec60bed06f685a4c1ca61fad350b9d8d2c25f50073ec787abcc54e4b37051c97c6ca5ce0aef0f37823942f4a7942b517d5f3c3d5e622f28039e63ac45f17630fb18bc548f9e0bcb0fe5833ac2fa60a33061d834eccd56172b0fd582ce43da2222905418290c13fa0c030ffe98a3c185d57cfa5a796f3acf9f0c9926c751f3e3f0e0a272fa756f3ef7d65007239b8f8c4f59e222932dd830bc147e533d229b99aac19d6080704838289c161a4f83259b9873cd46a28c2b0e7ddb3c11560a330f7997c6cc26e0aeebb67c390c12860bfd0ffe90ed2f59f0bab0fd585f4c14660aef057985cac3f9608e5051c830e4aa5a481b0617879bc2f4a17550b3d82dec16d609eb072d8361c929e453730fe57d3e10fa2f15225a9e53c1c7e6403138a836c4147d5b4fa8039bf5ad69f714f25a7c21f45e2a1fcb0519831cc7c620a3f27ab838fca71e0aeeaaa7d14dc1c7e4f57051f5e53e3f0e0a27225a9253ea67a0a3eb8a7defac889a53bb35ac888a4f31e0bab0fd582bbc3d5e17d305198239415e6172b0fe5828e41872552d240d830bc3cde17a50baa8e72c8a6e4158b227c2f942e2a63fcbc27d9aaca8d6366337038b86c67120ceb06b182d8ca10e4907191587e1c48562f112fbb9556475fa37bcb5c7d9aacf1ea7242b9c7c2834804d538fa29b8268ce67a66aabec7cd2847c62598f3beb5363e17ca0c03055292cd2cb1f16a53e9a5163eedfa6402bcc7dc01cb31f222905d587eac2fa60a3305799b42a831f0a8f050f956b41a3d6e8f8ff6912d42d460d27072e82dac3fba0a8705da82d341bd9728fa84787b3cb91d628f8b71821e42f262e82ae47c32fcd11e32e53355833ac1bf60d4730355e23e17ca09a5339b5a23e1c1a59dd1f9899aaaa11f1ecf0b6794c3c197d7f0f85f285d8c17961fcb0be9828cc2d16172b0fd582a5414860da511915cc3ec7ee16f6a987d903cba1e740f39ee8303aba1f0be50584820fc2f2e0a77061f827fc17fe0c5f0637820141c1a233b0675823ac1bf61f87110d85fd46a2a6a0f206992cdccdda5a0fb153830e2d41f087d178a9d5f43f960c7f0519831ccb81f3e3127ab836fa981f17f52ce35d03e1802580f0ff65903e18021fed38079603e2daa1ed519728eb22e01f400f07068886cc5a5400f858498fdaffef1ff538eb8bc5417961fcb061585f4c14660b330659831cc1a664f7cb9fbd0244d8727dc6b1fbd37dc18321e8f04679cf741b1d4df7a05b85fd418021fed387b82c643e320d810fc087b3ce5ee1f0f0ff88268c6e8d5ef7870688cec70762e1b19c4833ac3fe20df1191587a6caf961770b97bc2e3c1c1a5659119d8d98cdc0e2e1b19c4833ac64561e9b05cd85dc454920d090b728dd22e1ef1675265b9cf74197e77b72fbbda7ec19d608eb042d87f6c3f8e0a270bc482e2486ee0d8d3ee39e95c10fa7242a1bbdc9dc2d2a717717f3827c417e20e5b04ad8e7dc16d61f6b05519e71cac317177a0bb9a4642f4a4efaa0bbc21243ec60b510f78831a473ee561905b582cec1a4e2dab048987a4c8b8d7277860091464a8ee16e505a887bc482864c778ba085f0417a15477842487d8c17926919072d85d6c16d609eb0b3d8229c2eaa1ee504899171c3f867dd4bbdbc21241a925219043e832fca5927dc73edb922dcdd6e0ceb29388b602fb6f08490fd2859942e5217890bcd87e6c10b60a5b05b587dac19d609eb06938271c3d0e092734149abc2dd6f08490fb1922dc19d60b9b042d87e1c1b8e178905c49b5a42ce20b2906848ebfccf821ee3137e532de18021fed0b6a87b54170258b6bc5bcaf14445158b784af8cb94cc9548b78643948dc3dca46192c4a502de3fda0c5d052e97f1ade6f78073f9553cde3f121fc9041487dd2ce6f1711149e51cde14e6621b0599831ac44514b3785e587f2c2fa60a330b9587eac44525c02b69bc7dc43e114d3785f287b14a69955379983994de1652209ea29bc3634f4ad793785f28205445e16937860182ae2926f0a0d2bbe9c052a26f08193df5584de11ca3a030f375f8de88861750af1bc20043f121fff0fd8826c41762454d05e68252415020a6d062885ea2a46f0d5b04bd85c9ccf8e5642ae1bc349c2e4e08a705b5833ac13d6179b047585d6c9bad683785f285d8c152a0b650b718200c10862c1d1c105bf5e69423e313bebc2f942ec679f32fab8250c1c8626410f819f75c7c8208932aed899c2fbaf17630b7199eac98e14dd785f287ffcbdae77b5376b5175e1a226656bcebc2d54e57a0ceb06ad9e90ae3af1ff534755475e3fda6c392d9e948e441755ed784e2837daddaf0c01042487ffccf8e0b89396b85e22f5af0a3306199ad62d5af) (ReplayFast.packedGroup 6 0x9a30fc7836d418ea087d3ecf9efab0c83752b05f27e907d4820a75063a98d5c1b69ea418fd185d143e1dca41840c9557c3d2a17950682824141c1e0d0f0601a2105a8820977329585fd41506621f11148290c2e563f3d3d657510617ca09c50bfa979f46a2a087d2c7fbfe04184e0e270fb585bac3ef64fc6c420c2f943f420ae104bb82714b1fe17f50541977fcbcf9ff81af3eaa60410fa2f1506b182f2c3f9617d30519826cc18e6739ecbc0c33ac3d0e172763c0cdeb450c187818b3485d43f7030c010424823ac10b677b50bc482e256b02c3810be887ea42d4217410b388af23870308490fb187c6c19361f6b0b7582c1c130e0bed0b4987ca43f59b58186008baac2f827c072475836438b030a43228f836945761b9818be287b5bb3030b632e139ded4dc0da9818699882f48899898186008951c1091b18185e58300c8cad9181849b8205c1c6e0819534083094fbbe179506e883414120a0c2f0f578300c1506621f111496cd4dde5a6818b7bb3205650279ab259b9ad64c54e7d8f2f8d87abcd76a09053eef6ca065e2a1fcb051987eac44520aef0be29f77c1a0a0905061787abc15064c9ee640cf8c4c66a7682fa40dfc541ad5b481a7bf87a8c1546753d0bcd8296d09030b6b04f58249c947dd8818fd0a6206180208490fff937fc2fc21fe104088272414ce0be70f8b87a042e920dd30706bbc053e030ae10fd37bc0617ca17630fb1ae40410fa6c3905c387e1c16d60ceb0b8d82a1c104e1727040c820c41a0a0ded05f68241412ce086d05b38d0a4b1fe5f5725c19034c44520af30b7985f4c10660bcb0f358202cd06e17e506d285b8c2f260c8306298244c1a462a4edc80c7d8c142e77ff6900a3804170e1f8705b5833ac2ef61efb0bfd82a1c104e172706b18328c122616930fe1b0804d73e5756c700ed804affe3d3adb00c7fb4d16a16a306938397416d61fc30fee837743df617fb068382a1c176a0cf505a687eb42dd9d201848b83734c89e7bfd5e00708063ec61693054982bd378030be54400835a47c621f69322f87ecc4e2a0b67048285f4c5e2a0831057985c6c11365f1b05b5833ac2ece0b870693908fb10034359178a97a0c11ce0b67040c824141062171b044d82dac19d60d272bbf5dffefd5657ff867582064113608310682824142fea096705b3979f4f43e0a832effd327cc43e2228a6ffc7d8c3ffe61ff06e987b4c15a60a9f048985c9c19d608eb2cee587fe10921f63207f923fc161250ff0f9282294199259dd05b0820641ad6176b105d82dac3ed6167b06cd85f6c1776674d048287dbc3d4609a3056c8b7a2b1ff0be5064a9917a91ff50ff0570823daa1ff0e0d307fc20648af140ff8fff82a7cdefd5f7fa71f827badeff677f2cee53dfe11d62af9221f55dfe3f0e543eb3bfc7ffc11d60ceb0b9396cf496ff443f04f75cdfe2fea5c0329ac92cdc11560a330f799686c8afe557f8be2820948135457f8fff939fc16aa09950fca9e90cf2860d5b067587e1c847e5f1b04b7539fe180208490fff8360c2cea76830bfa9700ca6b24b372d0798a9cefae65bb0f958256414725f1b06d7828bc106609ef044c825bc11ca1f730bd29050cb3365b3d0f6982b4c1a4e0b270b938229c16d61f6b0675827ac1c7617470b9d82eec158e08eb0bad9c6fc17920a9105e89559c1aa20e030ba0825743e821f98b8dfc30041b060b510bfc82f443d06089137618cad2ed7f179b042d82dac19d60d2704bd9590ad57f1fff058493cfc17ea444d057085fa4b8064b370455828cc3de67d7106129c01ccb765f1b06d79901c145e09ef04b782394610217a52d1f53cfe3ffe0aff061298cfc16aa09950fca82554a46e0ceb04759eaf2c67f1fff3c9f82b842fea53593803836bcc80e4a752d9e94862f27f1fff057085fd4a6b2700706d79901c7c064a7506759b8feb67a72bca71fdc3149fbe08eb06ca821541aaa5a3f8675948dad47f1fff069f528fe3fda1f6305c38349cce79423f84129faaca03e3d3ab61fc3094bab94c3fb94790f7cfbbd543fbf55955647a75443f8ff687d8c1ad61eeb105d82dac13d61ea305518209c108e63df072e53f7e3ec670c52df2835ac11d620bb05b5833ac154608270b9398f7e6ade0912a1efd56b43e7d7ddfbaef9177c3eaa098f31ee5d77e18321e8f2ad68363a8bbf3fd13cefc30043fda418f23af85b543daa09d506f3820dc13be0b810bfa97d7cf7d67f5f22268212417ca4b3719729f8d4cd561fa104e298a9c19d6798f2f8d8241c2d5e0cef0b378239416be0dcd0faf8e8acb89a0c0911e49a2aafebf58b7057b57d7e10fa32e53355833ac1bf60bb504af51d7e18021fed214f83464163217190f8c8319c1cae0b4f06c087e04aabe755f870682e3aaabf66ab067587a6c1736085b0bdd8289cdd3e0b09042482f94138a4c5f111482eac3f5617d3051982bcc18661fcb178a99d4c1a1e1f0f04729d17c168a0c690fd499af298bf519f2a2f5d17e11ca2e04aa2fc5fd4e0bd645f85f2838547c621f693f9a8bc5455a9705faecf821f45e2a0d6305e587f2c185617d3051982ccc13660c7306998f8c4e73d6b9f85a6824d41769739f8f878268c3f1e458f3ecfc37342f1d5d9fada79401c1a1e62a732dd92cdcbe360e0f058787c3c2f4a08e51aee5467ed6b20d330599830ac5e2a54aab74fc212412ee0b8f057082e242f12322b2f7b85dc49c560d091d7e87ea49e95429f8bfa9007af93f4f57178a5727e2dde0dcd0f775327e3f120be50bb18300c1486172b0f95832ac2fa60833049987ecc12e61f8b052582eac3cd61e73040585e2c1896166b06c59147c2fca0da504d285b8c12921e6d25aa839442f520df50478833c41169451f840087e2417ca17ed0bb182a541aca0b65210d825242dc60d5d0b8887ab446020d29290d87dd2f43f0be5064a838543ed25b4f3f9a8bc52c43f0bab0fd585f4c1466172b0fe58bc54188666ed06018ac82f03f1f8705139faacdd1e3d3ab80fd4eecf7d5501f8ff6982ac3ec5401f85f287d44ab5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4e1376b742463ffe16753ffbbb4441bee7d710fff9190d6822c61141889e75c14620c310bfaaa604d6b24e7f043e8bc54ca0e1fcb0f7d82fec14660b6b0b75831cc170e0d2707138f8c4b67a0b63225a8358caab29c60c188c7ffc1a0a09050517a66841b5ded118fff82c242fd20aff0612ad0458c229a1106aa83414120a72bd0517836bc19d60c0306ad85fd41506a981052185cac3e5608ab065585f4c10660a33049987ecc14160a4b05e58312c3de60b7306c58bc54e1d609ef27f5a338412ddc6118b8d8226c16d60ceb06939b8fb34230c010518830c544220bfb23ab85bac2e820c5b0be085e2344236507361c82e1c3f0e0b6b067585e6c2ef60d5b0bc482e24e40e6718da08c35ac11d61eeb05b5833ac13d61efb041385c9c108e51d6cc08fef84127e97e10706a8a84150e1e8704c382dac19d616eb06b582e1c1bf60c9b040cabf8416fdefe1d4c09ad635fc30dd3395e9b0e418aa0a313283830c32fc30e0d515082a1c16d60d6b2cee7ef8610921f634e7085c943e4a1f4905f182c7c2fea0be54cf087d4c2e2a0a5f040c83834ec3ad88151707778619d61e8706f682fb410da0cad280d7d78610021f8905f2823042e220a8104a49f1c416420d6533b6820e333c30be5052f8374de5c209c5040c8383553026b593b0eb6204e57a0ceb04bd85d541a0a09050be7832bc180665bb2c7f8bc5414fa0bcb0fe585f4c146616730ff985a2c1716084b0b95829ac18e61fab71507cb8611ee1fe906128383415c2a2e1b95e833ac2cea17070f4387eb417d99ce1e890abd8417ea0e0d527063386ea7af4e1a4eead3862f360a5b055187a8d0901a4e1840cb4384197e2f154fb08374c17960ac5261f85f4c1a0a09050b959aa5ba1c30be55fb082b143fca0a1538c98374db941bf61affdb6b05b9419f61865f8374db581af6185f2ab185f2c209c5040cb2d843f428b615db0b72841ba65e8b22ef6ed861a0a0905061787abcb1feeb40e5b0dc07d16c30cbf178a829f41ba60bcb0fe585f4c146616730ff985a2c1716084b0b95829ac18e61fab1f1897a2cf3be0d050482830bc3d5e0c036b507e58617ca09c5653082064904edca1043e8bc541ba65cd70fe5828cc18e63e31060082124e84eaa61261f8c8f4b88a09050682829d419d60e1b058d8226c1ab61e870b938a1841bda4b030b40820850f0217d0d530c5f1538c1ca61840cb7285b10217c551309efacc44e5c9ed130cbc543f960a3306398f8c4c44e9c618b779f27c3dddac61840c859d540c2f06158508374c944e17f55c308bc54904e0ac52c896e186179617d30b959c5b4987e3ead338b88633e0c3906158509289ce2d99061ee508374cc1fda0618b7b832fc1ba60c2522ef83414120a0c2f0f57b1e843f4277b513d6821f42fea6a0739699106b8f436e074dd0821f5b30297817dc066e86d40e6f36f5d0c30043fda1fff0b6a87b54123e0cdf0b6f82e0412bed12166d082bdc3fd232e52c5b82b841aaa3ac8e6d0c2f94138a08196e508374d0b4216af0482a4a84f3bd85a1c9509177c1a0a082f4cd0c300de3423e312c7f9eb5c18e5f1a1c8d09034cf01696a0c8d0cbc5414fa0bcb0fe585f4c146616730ff985a2c1716084b0b95829ac18e61fab6b50c5fd5c54196a185f285d8c81a65f571a1492e0c10860af30b798320c2fa608330b7182f2c10160da5341b64a862f8a0ceef150f160417c9a2a1842487d8c3e5a08ad2bab6f2865d461fcaee50c5ffc187e0dff74506b286f93ecca18bff830fc1bfe0cbf13d1bc283294317ff061f837fc197e0c7f0416aa2837143222932279eb5c3f55e8a1840caa28617ca0cbf0502bc287a242b0a185f2838356e420ac50b628886c15c252d528479164c120a0d05178a85fd418deb1810b976dc872e42db21241365c8615c262270607831fc1b7e0dcd3df5b6c8610fa17f50706a4c84120a0d05063785cbd63022f14c990cbc543f960a330639bb484c44e0ae1063f9703c181ded21860088e04d77a0ceb047587a6c1736085b06fd87e1c18ea0a7535078303cf6fa486b257e82f14c70e09891915828842ee1d12185f287d4c182a09150b8a8325444520bab0bd587eac10d60c6b0be9820cc14660933059987ccc2ce60af30ff985c2c10960a2b0b958382c16560c33068587f2c2fe60a736610837fc2ffe17f5040c8bc55b842469b394777086120a0d05063796f0c2e5dcc218ff687d8d17821f9d057e85bf43dfa2f150bfa85cfc10320e0d501087e84b3ba2f55051c830e411d617af48e0833ac120a574cd010f9f04d6b267532f8d828e4187217af05f7835bca76a91c1048282394125e56591d0179f062fee0c251c55824141a0a17af0497916741806083917968310b17831fed0fb1ae70418ba0cc30561820652b82080f178a9ad64cea65f1b061c821bc3fde53b504ac9ea0cc89a35a6cae0c30946b4e082705b5835acef6a5fc6dce0cbc5543826b5933a997c6c14720c3929daa4704635ae8c0c8e0c2004e44e17ecd0e0c2065fd820c2538b67fb06fbbe09055760b5b0417eaeac0d760c30043fda16d50f6a82e04febdd6c18bfabeb05b102640d1f56a1b061506621efd60c7abcb25a2f54ed60c2fd465caeac18706a460355830c010ff687ffc16820d19058c85c643e32166706ab85a3c189e0e4f0ba782b3c1b021f810f4e82e7529821ecf049682e3b2983755f426087b3c2f8a1f0ec260ee3041ba61ecedc60c7b3d51821ff97460c2064fbbda8c185c7b2904ff8e0ceb0f4d8216c3d7617bb0b7d837ec144e08192aaf87a542f2af5410fd0a19056a828d410570825dcb1feeb41043e8bc541ac61f0f04d187e3c9eae178ef5a0d2e0c68525f57206982bcc2de62229054185f4c1066084306f982f2c101617fd04019a0dc868621311aa1635061a0a0e0efaa0f55056a83090506877550615060d050707a19051c8209777d208398c16c61f850691821f4161e7acb064c9c72cfb9617ed042187c3c2ffa09a30f8e87e3c16b20b35041c87cf475620af2c720c7c3c2e8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x957061b859dc10322f1575f885f14104a0c25204d8315bd7e3a7b118ae99d4cd6b208d7051c830e4be361ed748e082b5c11ca3a030bab6f7c612aa0c557b78b97c41c620da7061ba9ec45e2a675304828235bcbe308010bf6aa7c411aa0cd5056a8279c17ce1fd72b2b6a7c618020849178aa47c42fc21fe17638647c61a0a9ef17df09fcac14ee4ebd295eb7bc6cc360856cf78c20043f121ee106f08a4f43ccdf6f1840085fb4143209193a6685e0c157222bcc378c7ffc2e2e1f17055b85adc149ea270d578f2dc47fa20c010424bf3c42fc21fe104e4a0bc48a3a1f96c178eb1c43fa1fcf18fffa1dc599e20ab70b5b8293dc4e1ccf186008212581e216c90bc082d2411921675040c859dc1ba6b981395e8c5758c220ceb058d85c1c50c20c310ba89c8642eaa08e50f6b703c7cee2081977b885b3c1ba664cd3eef7bdc76ee2f771261f90574107df77186e9820fb6ee3af611aed8f76c987de77186eb8323c1c3e9810c3b8c7ffc1b4e0ae70b8b8206492ea5675261f72dc610021f890fff87fe412aa0d55062ab15c43dc20be1057385c5c797a090506b385e5ce57a0ceb14308300c150617f50656891bc1485c5718600821257ce20ac90b64826042f020b490464859dce57ac61106758386c163609050682859d41b223908df38c200417ca17ed0fffa91c564e20c81050c8386412320a6706478293c2d9e70650f3b827142fea22bd24c182414121e0a833c9b9327b64e31fff613887c5dc4e30a9f5138c2b7ddd21c27186008212598e217e10ff082725d8e317d15638f18443f2dcc71840085fb5302208d5066a82b541c3e5656d238c20043f120be50fff87c04110209310b9882e9c1bae0ab7053b9c194a57a72bd191e8215c2e6e0ceb04e28a184904e0cad069b821f45e2a0dcd053a82f2c1baa17d305a5832334f6308490fff85b242d6e62671b9e859db37631fff05faa2ec41c1a16b6c5d8f4ec43ffe0e0d057f74ec63ffea3b1070687c5b47631fff7ed883834153dfdb1870687ffc2efe08ff0b8b82adc149e0c9f056f9990c3ffe1f5106068ff45bba20df70bf4baac41aaa0d0504829cfdd32620a2f06d7aa60418060a83310f888a41486172b0f95822ac195617d30419828cc12661fb305058292c17960c4b0f7982dcc1b162f153875ac2c5b5630be50b6293fabd563084905f287ffdd7a273f705dfa64c490b60ceb044d825ec2e0e1e870b93a22c4122a0c95111482eac3f560c6b0be9828cc166616730fe5829cc5e2a521905e4b22c50d821fff5e98836bb91631fff5858622c63ffee0b15858c25bc93bab48104f7782c610920be50fff822142d8add3104b285f94102a175563988bc54a4320bc904f7827c47a2eb4e105c471cc610921fff05e587f2c2fa60a330b3987fcc2d16172b063982fcc3f5667cf4628828bc1b5e0c6505e4af4c6869a0abeee98c7ffd9a622f1525bfaff439a63084905f291cdcb8065219065582f2412661ea906c5883042d4aa931054a664c61ab60ceb242d6a4c618020849242d833ac1136097b0b8387a1c2e4ea631043e9b0e4a4320b87042382f2416d609eb0bcd87bac2f120b890f7887ea498eda63186008212504620d6b0bb5910fc41760b6b0fb582a6c2f361efb057d85e241712539b0bb883524aa6d82318fc4821242fda17630fffaff445e2a5c03355f948642e561f2b065582f242fa60833049987aa417561e6b0bc58312c2cd60b730674a9f44105216e30ffe9ee2c9e6e42d3064985d743fa9bfd18bb182f2c2f961fcb0be9820cc14660a6b04b587ead4fa2dbd10b7169f4611060c6d06298348c48f63c06ede8c7ffcf7160abef5e8c7ffc1b2a08552d9e9dafca46e08a70bc482e2419d609eb047585d6d130209eeeee8c2f95530209c535acbd744cefed9d0fae8c7ffc16aa09950fca82554f486794306ad833acaefe09eeece8c7ffd4b22737f043e8bc5414fa0c7d05e585f2c3f96082b0be9820cc146609330f59826cc2ce61ff30b8585a2c1716084b056585cac2d560a6b06b98382c19960dab063982fcc3f560b0b06a58f8c545a20d050482828bc1b5e0c03715068b463ffeb45106ca821543da60ad32d9e9050c1a4e0b270b9387c9c114e0b6b0fb5833ac2dd609eb0fad838ec1a0e08270b9d82eec1c0e0e470563832ec100e1f87051d85d6d7ca2088504f7830043fda17630fff8360d26a21679054182ce413064c9f0521838e4145e09fd0ffe821e42f7216e30448821644ffa1741072e8b91412b216b50fde64d463f120be50bb187ffc12720daf6ca8828bc18067f0f3c478290c2fca0949044195ff4175233a10b7185a2414e20aad0b868324bb2a31fff256b8300410921fed04d18258c18460b0d0bd683974a5ae0cd90ba09c6fc9b75be518fff825bc2e0a4d3704f7a31454ca20bbf05e68268c3f626d370fa26994610021f8905f285d8c9eae090d5e2885f9584a208e30b919c09c175233a105368353417622946e128c5d8c2dc60bc312516f1463f120be5054a978dc2d4a33c90f846314617ca9f910bb16d14730a2171b044d82dac19d60b8706938289d2f2244b54e306614617ca17630fffa9e4412de67cf04f7828bd2f220ceb06ad85b6c12f617275bc8836bd3f230a83052187ff42dc60b6532c782a536f2308e526e185d532f231fff356b8f4eb4f231fff04f7821243ffe79bd06758356c18760d3b04bdb76442cf20a83059c9327c14860a2f04fe85e9410f234812ccd776463ffe093906d7823944e12599b05e8832942f4a0c11149e828bb4b231fff0fa9888a417561fab0be9828cc15e6172b0fe58bc54cea65a0f2f8d828e41b5e7e9d04f7825bcd79a08e52ccd85e94145dee918fffad245a1221f53111482bfc17561fab0be9828cc15e60c330fe58bc542ceaf291061285f14104a409b06fb7ca463ffe72bd5a08b184419d60d5b3d21bb2441bee675306d7824144405ec918fffa6844120a17f54360836bb69230be50fff82b14138a16c506fb82bfc13de096f5a0885fa4b86e30812d9e833ac1ab6) (ReplayFast.packedGroup 6 0xe5f04af822fd49c1fa6984169889dab11da69870fa80a414bdea698496bed2354d3098f5560729a68e6e444d52647c9a63ffe16b7054f82bfc1bee0c250b9697dfb04d30be504e29990df691dc6984e6bed2338d31fed4d548374c125ac469062e8d69c101ed58904138e204e189c469f354a80a308d31fff7bd48369c18ce0ae706f38345c2e2e0c9704cb87f9c2f2e59c706e9824b417ead589361f85e9dbf530819287f9889c2f8a0e1727028305bef530c01042487ffdbd52aac15954bcea41a821ec90b5b82edc2cee092d6ac49840c15c20c56f9d4c7ffd475216df06efb8ea63fbee328d1d4c7d8c3ffecda9050987dfc1bfe092d308185fd5cf91cda98fffa96a416fe0aff052fb7284e2064abcd2d4c7d8c3ffed1a90409833fc1ba6092d6ac49c40c101e0c253862bd2046b4dd1a98fffa9aa540520a9f3881a06a63ffefaa90612837dbbd531fff07188375c116e0ab704db87edc1c6e0a770496944dbcd53092d75d069aa63ffe0a7f501482dfbf5531fff755482bfd35534abd6e507aaa63ffefb4943a4824b41bedf2a9f5d0a604365531fff069f8257c2e7e093f049b822fdf151fca98b4ba42a379531fff065b8337c14fe1e7f06bf82dfd40520be504af85cfc127e0b8f0ff382815f153fbe104e68347c7fa20e37059f87f9da1520be504e29dc0ba1533979065f642a618021fff0520839042dc20ba70b7387c5c152e0d9705cbadca51e530817049687e5b6e530be50502a6ca417ea0817578487e5da9920be504e2a7c03365347372226b64a35653c3290bf3820dc146e0ddf0fefa4ca612bee329f5d0824b4187dc329ec94838c4174e0dd7045b826dc3f6e0e3716edb56250a520a7706e98383410327427330d9fcab0a530ae1042b7e4a6184a4fdf0b6b764a61092f9c9651485b243d920bb7063b824dd82520c577094c34b415c2d588e094c20641c1ade295f14c24b42cedde2985f2b56243f4209c53cc7996ec11ae31ad0bab859dc1ba6b98118ae87b5c11ca17550bd282b5c80ea4b372f8d728a617ca1fed0fb1b37241ba6c429057e85bf43dfa0a13070985a5c2e7e092d73e4820641c1ae42944a4824142f5e09c551e4790a617ca09c561e4710a610920be5681483724172e081765e4824b5ab121fa104e2914753101d029e014835fc127ea0298496a60438053f7c94d24a7385ac92dfc9845f967741ad60b6b04139be1c55d5f7c984e6824b4163e081946a479f2734929bc90bfb87fa415c20e0d7ac4a292337939ce16ac482b84101dcbc98424837242d2e0b970fd3834b415c29988d1e4dad64f31dc3c98fd09677411d60ceb3cc7996ec2f5e31ad2ba6737263f2e0dff05bf85ffc14be9ce104e692af47c62081942a47e72617ca1f53048a85c5444520bab0fd5821ac2fa60a33049982bcc3fe6172b0fe585fcded9216770fcb832fd299209cd255eae2844f45f6c98424b0b243d920bb7063b824dc125ad5890fd0820657302798f051c830e4be3608d70f6ba47048b3a0ad77164c2394f3361756e164e7324102e94c904e69240c72f19cc98424824b529920dc90b4b82e5dab12d4c9a28eb620329939a495d24b448349930be50fff87dfc19fe1f17055b85adc1c9e16df053f82bfd76921715111482eac3f5617d3051982bcc3f969749351fadd243f4249032f8d82734a76a40fedba4f9924139a4902cba4c7ffc1bee0c25069fa1d262e5afb49ec40b562376931fff351fb2d241bee172d66a472d2617ca3e317ea487e84138a66434c40827349e867f0b3b677f5263ffee64904e6838b4177ec549055f7352615c2e648c6a4e65247c6285490496830b4147e0e3f62a4c9795d291854985f2b3285294209c574a46652672f24abcf4a4dad649e8643593b676252617ca0dd318c0833ac138a6b5904759c01ccb7617af04978910c2e360b6b059d82fbc11ca09f904ac9683bac9398116ac4822fbcc931fff0fbf833fc14fe9989069f6e9263cfe0d7f4c08669263ffe0a9f06cf8217dcee18a498bfbbc92617caa981207683554120a0d05370385ebc125e0c0306ffb612410fa0a7d178a82d8c179616c30be985cac14d60a4315d88369419260aad0f5f7612617ca621b220d8c854b78e172b0f95822ac2fa608330519837cc14160a4b05d58202c18961ef349c487f94142a16c506b782fbc61020ceb058d8226c3d0e0ded0400b2e2413721ed9054c8b104ced9cb89840083044162217d118c89f8db2713798f7af0b7625b5620d6f05f7b77846101dd89840082f94102a0e1504dc82764d395f58986ff85f1417ddd5898fb187ffd33120c1305cb831dc19fe0e0d040c93b1b33131f8905f285d8c3ffe9bb16144828941c4a0b25067385b9c17ae088f060f8327c2d3e0b9f05028206418be0dd3361f87ddcfd1655ad295e87c7c2e3e0dcd3df58bc54179617cb0be9820cc3fe60e0b1a5e82414d26e08af14f2837644361c2898bf685d8c3ffeaf09068e82c74168617430fa187a5c1b2e08770fcf823fc10320bff06e99b0fc3fee7427043f93964137e7beb043e9b70c647a72bd063a829d419d60d3506ea87a1c50c20ded0656821b4b046088cd784c5fb42ec61fff5f0483874123a177d0fbe823f4112e0a9706db8267c2efe09ff06e99b0fc17ee7cd70bfab9424e57a323d295e833ac2f7e1e871430837b4195a16bf043683734f7d6087d063a829d41a6a0dd540847942618aa23810675823ac1bf61f8757f09b00cd8720c9b069a829d42dd60dd504c382fb41bda0cad0436a04261aea3c810f7a6f82617ca1fff557887d4c182a09150b8a82254192a222905d585eac3f56086b063585f4c10660a33049982ccc3e661673057987fcc2e16084b051585cac1c160b2b06198342c3f9617f30539ad02415ce1ee70bebb9dc4153db409c378af7c5efe2b809053385b3c103264cd3cba6e0261032bff1178a9303de0121f97053bb7283e013900905d38896c987d9009860082125178217e1228eb18441461bff1840085fb411aa0ad505f3820fc2fea4d5cfbf8c38c41b4e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f15057f87f2c1c5a172d051982efc157e0df70639827147c624f56e71ccff45f0b208bf049685ffbac731fff0fbf85cfc125a0dfee31cc7fb43ec61fff7decbd0e43f3a085d05be8284c1c26169705db87b7c3dfe1f7f76ec85fdc3fd20be50b9f8383415c20a056890a6aa4184a9ce8fa1cf50e4189e86d8ea1ce90e52873098f0667a536348730c010fffa20e41a820c370b5b821dddbb20c577094824db10731fff5fec823fc15be16df76ec837dc3ffee6490570834fb7fb30c017bec839041b2e8fd970948205b1fb3b3d90fd37df663fdac7d9062e8350c117ee12943ec71f667fa2f858c3ececf64101dfbd985f287ffc2dc20da7063385c5c192e099779ecc2815f0b1b3d985f287ffddbb20be7061b8263c11be0adf0f6f82f7c140ae398f6ecf6b641caa94d95aecae6042cedb5d98424b17641b920a97228ebd3638bb31fff436ca67642efe66437a6c66767eb120be558ecbc7643fbeb6d8f8ece4765adb1b1d985f28217d6db191d985f287fb43ec6d5892cee835ac16d60827636c8230c198616ff27c3828157131b6d98502bc163adb30be5059f822fc140aee98e36ccff45e0b186d985f2879fc140ab458ed6ccff443ffe94d9696ca4b6416fa0a9706dbb9363a5b31e7f5a2c64b663ffe82d90b5ba73642ced82d98fffbb3643efe0dff4e6cc374d71b1ecd98fffbd36571b20dd37c6c7d3663ffe0aff0fcbba26329b30b4f556079366133e09df0b7fa0e642efdf8d9867fbf16371b31fed0fb187ffdfab21f9d05be8284c1c26169705db87f8c3efeb899043ebf2642e7e0be504e28bc5410320e0d5bac87efc9eae1ebedbacf9d641ac609a305f779d66104e0a27071382dac19d616eb06b58246c3e0e089b0f4382fecb3ba0ded063a8c60416da7f8704828ca247211fd598ff6ad165cab20c5d05cb831dc6b4e082705b5835ac117e59dd6ac479566180208490fffa89641a8208b1065882ac42d9216b706db85e041192b899043e824ddf9320be5070682064647a09c5178a87b5d6cb20ceb3c0f87cdc9eae0b36db2cc321c3d0e172706f6b1e04104e0b6b05ed836ec140ed25904d18e8ac118a1f45065a8239415b1d25984769186415461f44d12cc7ffd58b2177f7e2cc5b7c17ca1fff069f82715f691ac598600be1641c8225e5622c6d1663ffe0b17065b829fc1afef858e22cc2a5df6920816fc2cfc1641a2e08b704278237c19be167f04bfb8fa3e0b3f79904338295c191e1e8f04a787d3c1b1eef990f3b82f94138afd68f7ccc34b5ab1216cf06e9b6263ef33db990fcf85f7c3e7e0bff06e9824b5ab12081936e19342bb733e39905738379c3fce179706e9824b5ab12081922ba9342bc733cd9904cf8277d07330b3f04ff8374c125ad589040c90d6c9a15cd99eacc8375c123eda69058f7566610021f89774c8220412620d31041b838dd7132b199042b834b5ab120a7706e9be4a363332f15053b82f2c125a17d36ac4826cc3f4244150706be9a4cc35ee99e74c87d552651ce99e64cbaa641cbefbe104e6b42a417ca0cbf178a830b4138a1fcb071f9dd5c147dea99de4cbef854052082d06968303c18fe0819614cae7a50531c2998562a0a675942fc99de508bc537933f77125eeb5624107e415d287f7326771320e5f7094833dc1c1afa6912f285d7c1abeb4e906e69382b7133c899544c76266184a4fdf0b877a26614bedca0d44cc7d452131c89986008212418820dc90533bf2a321330c01042482f943ffe9c190fa985c5444520bab0fd585f4c14660af3061987f2dda320d41071887b241b4e09570b5b82edc18ee1677040ca2c64125ab2a8c58cc24dd33121fa12f8d8bd5418720a39056b9aed43dae08d748e082415c591ed198fffba4643efe0cff0b8b82adc149e0a9f0b6f829fc1a7e0aff40d4a6464139ad1a8cc8cd55fdf691e919840c9d3351c320ae706f38345c192e09970bcb8fec43fcee1297d34824b42f4e0e176ac48305c1b9adfa8c70cc7fb54c321f9d04db85cfd39920dfed30cfc865943209cd5954af2a4125a27a3052fae2853551ca19ca6487f7de551f21986eb820dc116e1fb7053b838dc125a0e0d7094be9a5bde2774ace0cc2f943ffef8190718820dc116e0ab704db838dc1c1ae12947748271410adf8198600821243ffe9fe906a087b241b4e09570b5b82edc126ee129062b859dc125a0be56ac487e84138acce8cff4c7fb43ec61fff45f487e7414260e13064b8353c3efe08190b9f838351dd20ac506ff824b417ca09c56e7485fdb17d3a3e9068b8213c19be0d7f71f4e9aa4127da3e985f287ffd7dd28ee90562bd7a43d1e0a4f06c7b84a4138a1e76faf4c2f9553d285e906f387f9dc25209c50bd3617a76552e3a95cf4e67a410beda68ccf4c2f94138a9c68d4f4c7ffc19fe17170b6f9a8fc17ca1fff057fa07a42e5a5ed6c0f4f992504d2f268df74c2fd4b38eaee95cb4b29a35dd31fff1fff8293b1dd3e6e97d748295c191e0d4f547479ba610020d0105738325d51d1fae9f574820dc123e0ddf54747aba73ad28ae904dbbb5a315d31f630fffad3a41c261f7f06ff820642e7eece90bfb83095b9d30ae14e74c5fd5e491ece98bfabbf8599d317f5280391cddb251b4e9ccb4bb5a589d20c190633aa9a389d31fff547482b9c191e0e1f054f8217dbad1a8e98fffac3a419fe17175f346c3a6103280e90faa8379c3d1e1fdf6eb4603a71ed208cf05ef85ffd08d20dd304e6b7f249d8d8f698400b6da416021701423487f9df4d2e129070b85e9c1b9a0c16edb4c5fb546d2171d041fa4da4139a0b2d04969460c19ed9369872f90575f691a369c1b48363dbad18369eeb4bf5a62d9e64cd7534775a7e5529d6984e6a11a3dad308010fff87c0411020e5706eb820dc156e1fb74234838ddf4d2e1296f786e5a6889a47375594665a63ffe0bf52ce3bc5a4d1420ab6f8b4f45a41832aa68e8b4c7ffd82d20a9f070682c7b82d3f6690fff833fd7cd30a4f056f85b7cd47e0aff42349990db8d1f66987068363dccd20e5f4234799a6139a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe50fffbece41c620a4905d38395c156e09b70fdbbcf63f6731fff5e9c828942dce0bd705478287c113e0c9f0f4f85e7c1a3e0c5f04968374dab127e8b287f6f4e78c72ed390633a50e3da731fff469ca3ca43e2d8d398fffa54e42d6ebe29049b654e617ca1fff6b1cae4e41a86f3d9047f6e4e617ca1fff671c85dfc2e2e0adf0502ae2641a7e) (ReplayFast.packedGroup 0 0x17ca1fff579c8306414ce095704478293c1a9e08cf79ec6bce63f12))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b36 : f 36 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 72, 77, 79, 90, 113, 120, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h72, h77, h79, h90, h113, h120, h145, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b36 b38 b39 b45 b56 b60 b72 b84 b96 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
