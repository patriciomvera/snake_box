import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(9,false,true),(53,true,true),(31,true,true),(31,false,true),(59,true,true),(39,false,false),(55,true,true),(11,false,true),(41,false,true),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(9,false,false),(53,true,true),(31,true,true),(31,false,true),(59,true,true),(39,false,false),(55,true,true),(11,false,true),(41,false,true),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (9 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863536647))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 44531361898505)) (.fork (leaf 44532435656713) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053))) (.fork (leaf 97316511015049) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 1220629) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 1237015))) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 48930482233367) (leaf 84628054252200188107210760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119307280507017)))) (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 33538124898317))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063))) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 64325524299813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460757)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 48933166964745)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789))) (.fork (leaf 59929625468997) (.fork (leaf 100344237589254090412032012) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 61029271330887))) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327403610195) (.fork (leaf 48933972254741) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (leaf 65427317907527)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804250415303)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804116066455) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 141302345490653) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8523833459))) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))) (.fork (.fork (leaf 4260177) (.fork (leaf 4292945) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4243797) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4276583))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506033))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 123156845821996))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 97) (.fork (leaf 10939949187) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 43433863553039) (.fork (leaf 82208726765350394861289480) (leaf 79724190736521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 30238650327047) (leaf 101715094462601)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 131177380490088539141456018)) (.fork (leaf 134702859460787) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 34638307581975))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 12953575585) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 48933703852103)) (.fork (leaf 48933703852041) (.fork (leaf 137826103698205960868233352) (leaf 122609439694991)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068499) (leaf 122609976533143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762026649)) (.fork (leaf 138003407855771) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 123710025212121) (leaf 147497805479605312215908520))) (.fork (leaf 67627146567723) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 17114833147) (leaf 141304224768245))) (.fork (leaf 141304358985975) (.fork (leaf 140204578889919) (leaf 154751987681179281534091488)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4211015)) (.fork (leaf 4211027) (.fork (leaf 4440453) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4407703) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407751) (.fork (leaf 4407775) (leaf 4506083)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4456953) (leaf 4424189))) (.fork (leaf 4424193) (.fork (leaf 12080799796) (leaf 12215017526))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x36e0d6e82b7405b839ba0cdd81370237401ba1f5c0f5dc0eb836ba0b5d01ae0eaec1ab80aba095d00ae0f2ef072e032e8697414b804bb0e2e062e8117410b800bb87e703e740f3a1b9c0b9d80e7076741b3a059c099df00ce0f4e83a740d38353a0a9d80a707274193a049c089dc01383e3a0f1d038e0d8ec1638063a1d1d068e028ef048e008e878741c380c3b050e010e870741838083b8207000743fda0fec07ed86fb02fb407da1dec0dedf817b027b403da1eec0eed0376c35d815da02ed0e760676e04ec08ed007687db03db6076c1b6d05b680db075b7835b015b412da016c1e6d839b019b434da0a6c026dc38d818da046d04360036c3f581f5a07ad0dd605d6f80eb076b41b5a05ac09ad806b07ab41d5a06ac1aadc1558055a1cad06560256c1158015a1f2d07960396f0d96059680cb43a581a5b02960496804b43c581c5b818b068b4145a022c1c2d830b010b4105a002c1fcdfc1f980f9a1bcd05e601e6877360dcc05cd04e6807307b370766036686b341598059b0e660666813341198019bc3e981e9a074d0da605a6c06983a9a0d4d02a604a6e014c1e4d07268193069360a4c024d0e26831301137c1098009a1f8d07c603c6c3718171a038d0ec606c6e058c098d00c687a303a36068c1a8d054680a307237832301234111a008c1f0d83c301c34361a0b0c030dc3a181a1a050d04860086c3c181c1a060d05060106fc3818181a040d0406000687fd60ff407f50dfa82fd00fd70efa06fa817d413e803eb0f7a077a81bd435e815ebc05e839ea0cf5027a047ac01e83eea0f7503ba0dbae0b7403750eba835d015d6097401750f3a839d019d7c34e814ea02750e3a063ac08e810ea00750fda07dae07b41bb505da80ed076d60db405b504da806d07ad783ad01ad4356a0ab402b5872d032d4096a08b400b5c3e681e6a07350d9a059ac06683a6a0d35029a049aff009a0f1a838d40c68346a0a35808d070d4186a04340835c00683faa0fd503ea0deac17a807aa1dd506ea02eaf04ea00ea87b541da80dab0d6a056a80b5439a819ab81350235401aa1f540f5581d506d5416aa03541d55f06aa02aa8255402a83cab072a032a8695414a804ab87150315408aa0854005587e503e540f2a1b940b95e03941d9506ca81650265601941e95074a81a506a57054a014a872541928092b044a004a87c541e280e2bf0d8a058a80c543a281a2a05158245004543c2a0e140615c1428042a1c15060a020ac1028002a1fe507f203f2f0df205f280f943bc81bcb02f204f2807943dc81dcb81b906b9415ca02e41ce583390139411ca00e41f65f07b203b286d9416c806cb0eb206b28159412c802cb8799039940cca1a640a6580990719418ca04640865e00641fa507d281e906e960ba403a50ed283690169704d200d287a941d480d4b0d52055280a943948194bf812902294014a1f240f250392c3648164a03250e920692e05240925009287890389606240a250112870903097810902094004a1fc40fc581f106f14178a03c41dc5c1b880b8a09c500e20f62c1d880d8a1ac505620162f873103314098a08c400c587d103d140e8a1b440b45c06883a8a0d4502a204a2c02883c8a0e4503220d22f05220122871141888088b0422002287e141f080f0b86e102e14070a1d840d85816102614030a1e840e85f81a106a14150a02841c850642c0908110a00850f820782e07041b05058280c1074160d0405050482804107817838101814140a02041c05830101014100a00041ff9c1ff00ff21bf905fc01fcc3bf01bf205f904fc00fcf87be03be40df21af80af980be073e419f204f808f9c01f03ef20f7903bc0dbcc16f006f21d7906bc02bcf04bc00bc879e41cf00cf30d3c053c809e438f018f3811e021e400f21fb80fb981ee06ee4177203b81db9ff06dc02dc826e403703d720eb981ae06ae4157202b81cb9c1970097208b9005c0f9cc1e700e721b39059c019cf0e9c069c814e4127002730f1c071c818e434701473808e070e4187204380839800e07f641fb207d81bd9f05ec01ec877641bb00bb304ec00ec87b641db00db386b602b6405b21cd80cd981360236401b21f580f59e07581b5905ac80d6075660d58055904ac805607967072c032c8696414b004b30e2c062c8116410b000b3f0fcc07cc81e643730173203998766036640b3209980199c3d301d3206990d4c054cc053039320c99024c044cf004c0f8c83c640e303633058c018c874641a300a338246004643c320e18061982860086438320c180419f040c000c87fa41fd00fd30df405f480fa43bd01bd3817a027a403d21ee80ee981ba06ba415d202e81ce9e0ce804e90474803a07da60f6807690db482da00da70eb406b4815a412d002d30f340734819a434d014d3f809a071a418d2046808690034c3f501f5207a90dd405d4e03a81da906d4816a026a601a81ea9075481aa06aa782aa00aa439520ca804a9822a002a43e520f280729c3650165203290e940694c0a50125201290f140714f818a068a4145202281c29830a010a4105200281fc9c1f900f921bc905e401e4c3b901b9205c904e400e4f0f64076481b243590159301640e648332409901193803207d241e9207481b4982d200d243a920d480549f8252005243c920e4806490d24c149004921c4906240224e084800490fc483e201e261b880b8901c487620362781620262403121e880e8981a206a24151202881c89c19100912088900440f84c1e100e121b0905840184f8742034240a12090801098782038240c120a080209c38101812040904040004c3fe01fe207f10df805f8f01f80ef8837c40be013e300f80f7883bc40de035e382bc00bc439e20cf004f1823c003c43ee20f700771fe1b700b7101b8875c035c40ae304b800b8879c41ce00ce3869c029c404e21c700c71811c021c400e21fb00fb1e07b01bb105d880ec076c60db005b104d8806c07ac70758035886ac4156005630e580658812c411600163e1f300f31039886cc02cc603301d310698814c024c700980f18838c40c60346305180118870c418600863c106000621fd107e803e8c37a017a203d10ee806e8e05d009d100e887b403b4606d01ad1056880b407347e0cd004d10468803407d441ea303a80da882d4406a03aa383540154412a201501e5183940194434a20a500251e1c500c5102288214001461f900f9103c886e402e4701c80ec8836440b20132300c80f4883a440d203523e0a9002910e48832401246089000910f8883c401c470d88058880c443a201a2302880488804443c201c23c0c20142202110e080608c0820102200110ff007f0e07e01be105f080f8077860de005e104f0807807b87f0770037086b8415c005c21ce183380138411c200e01f61c1ec00ec21b6105b001b0c3ac01ac2056104b000b0f0f3007308198434c014c301300e308318408c010c3801807e841f4207a01ba182e800e843b420da005a1f04d000d087a841d400d430d50055080a843940194381280228401421f200f2181c806c84164203201d21e0d20052104908048078860e2006210510808807087061002108208400403f8307e003e086f0417800783f0ee006e081704138003821ec183b001b0435820ac002c1c3980198204c104600060c3e801e8207410da005a0f01a00ea0835040a80128300a00f20839040c80348382900090438820c4004418210001043f020f800781f0dc005c080e043b001b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fc986008b3842c760a3b05a087e4414e21ebb05dd87f6c1276176705938938263930c710538830c449112ec98fe882d026d930a3b05a049b263d3208389d64c372c10712ac9840085c8411420c789e64c5c8413a12cc98b14835547fc2097a9c64c2d8c2fa528c98600859244a921fdb0f5d829c418e21f91061887f444693162905a082dec6a93163b051d495265c9216489ca4c33ac1616082b041c4852610160dcb05ec4b92612f608fb0b148e9263d3a0c3106b44c92614921679053c82ea413a1344993848354a4893080b0ff94e1262fa617e304b94c12610a617d306ad8be2610160cda9bc4c354c3f360c5b04058782c19b6175b0be985f8c10a5258986ae8310c1aa529898fd985f4a631317d305858276a7d1316e50491835743cf20d2b05958202c14160d5b0b8d8f7c269130dbd06ae4922618a216289c44c202c1a5528898691835341345208984058782c1ab61f1b1ef849c263fe6160b04058782c1ab616db15044b4264a122c089a84c304c10a5250986a98292c2c96080b05858336c11b62a089b04c292411d2176904e44a82610a60c530bf18f0263e6617d29604c35741496247106ae8592c16160dbd046d8314a5fe30d5d0ff98342c10160b0b06ad8326c7be30c5306de85f726be309630be9497c63c161f1a9cf8c2d744b42172315d8487c610161e0b058d8336c18b634a09d78c2d741aea08610b018793279e30b5d06be89dc269e30c0105ae824d43c6a0b410f5e825d410c208030efa49dc62efa0bb29db8c20042c1617cb11b8c8c8417013d7184668b9c25ae30b1b0bee4d5c61b062e7092b8c2d74126a0bf50afa8fec43ffa1ebc9738cbb046f822c211d38c7a2c2f16080b058582c6c19b6165b1a50491c62fba3871840582c6a50e316e50be94c1c64ca2175a9038c304c2fb93fb185ae82fd42bea0c7d05c682c3257631e0304794cec653620dca91d8c20e43f96090b0fad4d6c63c160d8a92d8c202c1ab539b186ad8a6c610161eaa98d8c2d743c060c0304264bac616a60aa316d049ac617860bb29d58c782c556317cb0fec4cac617762e91049d8287469630b2704ae492c6180225310b0e8b38412ba163b0593828ec14f6093b05dd833c416821ee10bd8826841891253186008592454621ee10ef082d0414762ad10b1d82dec2c512a318b248df445c821e5d06248789c164e1fdb049d825ec17763fd18b14821a42f6137d18b2482d4c63a2162904bd87dec3fb60b3b0f1382b9c73a3095d14e8c287460a131d18b24879a414d217b10624836ec75a3163b053d4ab4616a617db051d87f6c2c761e2704738ef8459c128d185a9825ec3ef61fdb059d85e1c3c4e0ae706aa825743cba0a1d1e084b5462c920969160883554143a0a4704ae82cec2e4d2e518f4e835a26ca31f430bee499463c160c5a9d28c789c54a323810b144c9462c52097b0fbd87f6c16761e2705738a1463cba30518b4e82cca40a3164905a982dec108e0d2704738b3842c521e5d04b4826741aaa259186d982cca732308510628822ba63231eb904ae8fa467a4208069748c592416a61ebb05dd87f6c1276097b0bb382c9c2c520b3304ce87972512316f51848c7f6419d60b0b04154bc4618020b5d066a85b5413be161d1188c257442c20d0c9688c592416a62fe104ae87974143a2c110b14825ec3ef61fdb059d85e1c15ce0d551e08c7dcc16652c118b2482d4c133a09690599835542ece3fe18fed85e1a5fc329e10b244df862c760d2693f0c8f842c913be18f2e8287467c3099d059948f861b760b7b0693821c42c521e690f2e4a7863c4e0b270b9387f6c12760b3b04bd82eec148e16290438859a41aa92ce186938239c49c3320104ae4e38616ba08a704b387af42ca617fd04a94dd863ff627618fed8581a76c30801052482e04139217210fb487ac26ac3080105248304414220ab098b0ce1042fa521619e908231a7cc30cdb04058372c2fb1266185248354c2fa60cdb04ed8202c16161e9b05a587b0c50c31e9104e44c1863d7a1e390f5c82df4197137a18f8d89e863c1616da9dd0c255464020c5d11d0c5d9c7b431fdb0f134b68615661fc29ad0c30ec3f8d25a18b4e85c8c3c9929a18b9982cca6343080b10d0c372c3fb13ea186ae8354c188637c09350c35741aa60c4317604ca8616ba0c7d04be8254a594316e5053c4d286708225209250c200468020a489450c20042cc23b809050c7ee43fb13f21860685fd25e431f6506e2831124e430c3b04034ec8610020a81056b8948246430a590fec4f486187609269690c7f6c2fb60b409290c35741aa62e2105218c8842e8617d29710c35741aa609a306218a8862de617d29910c35741aa60a4317a04b08610020a4914e082e0411a216610f588a50419d209c89be0c35741aa61ff30b058342c10161e0b058587e6c2db60c9b1c604a70614920b6110a08a50413912ec186ae8354c3c960d4b05a58202c3c160b0b0fcd87c6c13b638c19c2085f4c2de6174304d18bd062c4617dc9ba0c7a742c51274184d882b0410712b418f2e8257446831e9d0b0e858a25a8316490f74857a42c51394184bd858a252831f69056887ac242830ce90448826c25c83087b053d87f6c2c76176706938890664021e5c9e20c29241aa60cc9056485f4a70830af304918268a60830c4906848fe0613e20b4097c0c7fb412b9378185b0820d43de93b8185b082e025703080b050d4ce063da20b8091c0c7f6c12f53d818bee8b60617020c9b05858342a730308a904ae4a60611ce32011d404860618020a3b053d82d0412120c489d40c36ec16f60d271140c29c418e216490f2e825743cd20ca90b144c2063bca16289040c7f6c2fb53f0184128260c107137018bd287b1415293b018600828ec14f60c4904848b0025a0309f9063c4d4062dca092304bc4e40616f60c711880c30c42c5121018b1482f4416812e018afc822e26c0308ed062f82dfc19fe3201980082d4a44030c011e00c28ec58031ef105a04d006170209c90b058782c1a9530018af982fcc1665) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0906b44df961356297905058302c568933e58bd685cda47cb16491028858ec14f60c490534831a463cb1e5d06aa8fb962e4e0b3b05234db96188e093b05dd4eb9616ba0bf51e72831f43d793ce585ae857d43ffa0bf49272c29243c9631c505688272241cb2e6506004fd963eb60c5297b2c59242fb60a3b0fed858ec3c4e0b7b13bc825725acb0b7d0be14d5962f220a7092b2c21ec14f62e410fed858ec2ece22f89732c5f0410420cb89332c2d4c12f60d7b0fed830ec2f0e1e2705c3835543cba1f73060a4c1962c9217db051d87f6c2c761ebb05bd829c410a2162891d2cda941aa53da58b2482d4c147625290b1d8327416f608e716708dda42c5136a58fec8372c3f9620a504058242c2dca0cdb0fad8d4a2494b1f3306294e2963ec20961138c89492414b0dcb0fe58202c12160c2b069582c6c3eb60c39053c8314c691232209292c20043ec22a049492c5f5c100a088e9092c579c100a16169712c20041aba17550faa82b7c19c22e049112c35741aa60ba30bd18227c3de60983041287d9418b217931cd88f3e24f8b1f65062c8c31411622b4506058582c14161e0b0595828ac5c5131c58615834ac5c513ec58491821942fa536c586eb8201418ed3ac585248354c164a1ef3054a4f3162c920a3b0b1d82dec11ce2af90b144c31652f21fd906e58202c3e560a050b0982912568b080105308358417013d45935c8e8125a8b35d919ec4d51610f60a7b0f3d87f6c2c760b3b0f9385d9c1a4e0b67119c4e91610020a490ff98792c788b325905c04b1161aba33d9041c8268c3fb230458bde881162dfa17dc9fc2c33942fa52f858b238251c1a8e1fdb0b1d824ec3e4e176706938359c4671258586c1833d2730b08cd056f4a6163c960d4b04058782c1b961f1b19ec820e2750b080105c08928476721ff29e42cc6843fe52c85851185f72690b0d29054a492162dfa09a29c42c35743fe60d0b040582c2c1b960c9b041c85ef42fb92b05868582c2c193636509e82c35743d16080b0fa18b5c2720b274105c04a41611320c911e2c820e27c0b0ca70f5e4b8161b0608cd1848833d2740b320510fc4a81612c20b809902c30042c920b5d05a98786416321f6d0578858a412f60d7b0fbd87f6c18760b3b043d8221c3c4e17bb0573831241b0a1e5d0b8485b8c463121f9860087bc471f12ef9840087fcc74f21e2105c04abe616a62529117cc8e6459c13cf986ae8354c2f46086305224e3e616821f6d187cc59241476163b05bd8b3844ef308a90b144ede653620a4495bccd1e41b0616f691bcc7f6c2c8d3d7992bc820dc2ff20c3692bcc7fe4100a0a2e94bcc7aac1356080b05058372c2e3633d90fec4e9e63e561eab05028311244f323b904004f1e6136e1ff905b74d1e610020a4904b8835c43cee0dd70ffc829dc18b21f650fec8cec4188933b99c448372a4773171b044d8326c1416090b0585826ac19560d0b050282e0410120c44935cc30042c920af10b14825ec1af60b7b0fbd87f6c1876163b059d8221c3d0e0a3b0573884e458013b39840585a4460b13339845082e0246730b5d05b6825743cba24191c9cc2e0c2f061ebc989cc278c3d792139860082d7416a61e19048c82c641b0a1f450b7189e6278731e4b06a58202c3c160dcb0b05880e260731fcb101cc7f647fb3080106ae85964464238690bee4af66118617dc99ecc3574110620589eecc2c2c5bb30c9b0bee4d76616160c9a92ecc354c16361f1b04058782c3f3616db1c208c2a24db32321041c8ab6611320b80996cc35744cb21ef50b7a82ef46cb124d986aa85e1c188e1fdb049d8cfa417760a709bacc36d41701275985058586c2e592b59840087bd42dea31590fea836d45b01255985de82bf42fb929598fea82e0262b30d5d0f7a85bd42faa365984da85f724cb30d5d054187c0c2fb932598fa88272244b316e305d94f1662f9635b104d84d1663fb217d317c48372a50b3080b182cc7a2c136120598b4185f727f3308e705998349c79512799844982cca77330d2b066d8d4042fa523998f0e8c1427b33164905a9858a43cd2099d0bd882ccc143a0b509f4cc354c15e62a209b4cc336c2db6080b0f058372c76e20899041c4b26610160dda9a4cc7f6c2d8e0c4c9c4cc592464a20b52984cc7fb412192099935482eea7e332981178cc57d46e33163b04a349c6668922f289d8cc7f6c3d7633198518831c246330c9d05994f4662c92176d0afa8591c1a8e1fdb049d825ec2cf60c491b0cc2bc44ed126198f1382b9c543339d10f2e4c86616a61e6504c282ccc11261652920cc2d4c12a61e530b5982dcc16653fe986aa87a142e8937e984058336c61513be9859d8329a57d32a6905a04cfa6180216490bed825ec6bd30b4105c8858a273d317c105a04a7a619b20d750430487a62bc609c305d94bba62c920b7b057d8eba65ca216289574c30042c920a710f5d87f6c2fb6097b047d82d0419e216290ef285824749137698f0e82cca4ed316090b144eda62c3a2ce095b4c8da4149133698b1d8f00246d30ce90fb4827225ad316491d80858ec16f60d270473858a464022e698f4e879726cd3163b1d80499a610f61fdb0b434a9a62c9217db051d87f6c2c761ebb1c80491a65c820c489c34c9b24170128698f0585f2a60d31649051d894a42c761e9d05bd8b384183a162899d4c22843fb123a98b3682cd42be92da995c08356a6b530c6d043a826b4184e0a270fed830ec3c4e1f67112049aa612760b269d54c587465612aa98fc882d026553095d11d082cca7953169d0f2e4b2a63fb617669a54c354c18560cdb061c8c2a6158617d29054c5f2c10713f298f998238a5e53080106ae8354c17020c4317f84cca63fc608529194c5b0c19993d2984008fa84170135299e048314a4a5317db051d87f6c2c761e270473889025c530c3916804d8a65f1217d29314c2d0414ea15f49514c8e045a81322985858596a44530dbd06294f0a618f20a7906918274248530d5304918c884605337a10be9480a610161f9a9fe4c2ef41ab9) (ReplayFast.packedGroup 6 0x26029f81c24247df92f03853d858ec59c22981106e4ac0e2de236029981c33c415e20b410f4785f146df925038600829b47b4a0cf105a04840e1aea08d90498821826c0724031ffe4980e180220510b1d828ec14f60c4904f88dbf4168124038b248c80415ce0b3b0fbd8d2f27ffb24fd1d7e8d7f43d1e17c504b6881442c760a7b1b7e831226bfb096d1028858ec14f63b0106248fbf61b1e0dc51b7ec2fc412123e349d7ec25b445f92afd86aa87994166522fd86008814459fb163b1a7ec28ec7f0124fd8600836b440a2163b051d829ec128e0c491fc0830042c920a090bd0858a412f617ad0fed8793c3c4e15f50fe6825727cfb0b631f1e8bef418a5267d8b4e823ca74fb0b5d05a9833e411f216950ff28236416661ebd050e887a260fb0a0b05e5481f618a60c8517dec2d6c6f7b0a0b0b5549ef618020ba104d082be2677b0a6b054a48ef6180216490638829c42fa208311af44a6f6151e325d125e8faf664020ae7059d87dec79793abd8600831c414e209a11cf44f2f62de216491a5ecc1d42c5124bd8b2482d4c447a16a90572898f42de2162904bd87dec3fb60b3b0f5d8789c15ce095d0f2e884f43e9a29d106a7484f6565a17d69f1ec5f1416c617a50f82498f62c92176d0f27823344159223d84b6829241aa630dd196e827243c5220510b1d829ec18920bf10fb88a7742fa6305d069585cac10161e0b0555836ac4db929dd866d82b6c10160a0b0555826ac4dbb2f2106c78ec04543932dd86a98252c16960a0b058582cac13b628dd982e85f4a61bb375d1c5a483762fae161d0fa68353a6ebb0a490be282d8c2f4a1f0505558202c3c961eab04e4878a440a2163b053d8312417e23a5d0fb28311274bb0d8f04f88860264bb2c8d1a668d2b448da205d062d8782c2f963fcc982ec248c5941205d8524859241aa609a31c208208c41aa088f1376887b41016174b055587a6c12da37ed0b14825ec1af60b7b0bbd87dec3fb60c3b0b1d824ec1676087b0ffd8789c3d8e0a3b0bfd85d1c15ce0c490f1c87dc47fda17d3133087b0c15b609db04068282c16161ff5059582d2c5a0209c915b485d4478392a1d8f4785f14174a17049e0ec300412ba0a4d05f685e8416520b4104d2883927fdb0b530b998a1426fdb0a4906a9878a413920b4b05858276c2fa60cb30f9987dc415e20a850f47487b61492164906a98a3b416a526ed8524859241aa60b53050a858543c2a087910b68202c51db1e4b066d827242fa61e290b998330c2c520d4f04bd87dec3fb60b3b0f1382b9c1666169d0ff68597242db0d530f4582aac1ab616b1133087ccc18a61f0506d687a3c14ca35f49236c29242c9217d716d6858a43c5209c90f258252c10160a0b06e585a2c1656227496d6c354c12f61fdb0f5d8a0b410160a8b06958336c785216e50be982b0c1986088f06a78294414e134ad8524859243c920ae51696882b62fae342d0b14825ec3fb61ebb1596c31c42ea20c791c16834aa5a5b0d53056887da418f20d2b05958202c1416088b0f4587e6c15b616b11c2085f4c15860cc306c84d0b62fae2fcd1c16c202c505b0dcb1fe64c0b6177626a904ae4ff36104a0bd897e6c354c16a60d2b066d8b40414f2175104118248c2fa61733063887aec17761fdb049d82d1c2d8e1767059382ccc2d3a164d0b2e858743fe934cd8524859243f2a32010bb38239c19ce0ae70fed858ec12760b3b0f5d87fec147617fb0fbd878e42c521e291ac68272415ca3c4d0beb8993618020c71053887f4417220b409e26c354c56d20ad1063c834ac1656080b050587a2c3f360adb0b588e1043e220b430be987ae41586088e9ac6c354c3c960b4b040582c2c3f3609db1c2082d0c2fa60ac306618223c1a9e1e510f5c4b236180216490b548372474ea0dad11868c8042ece08e70fed858ec10f60a3b11da48c3614920d5310ba8dbd43f36085b052d8202c1416090b0f25834ac19b616ab0b358272456d2200d0f4785f14174a1f0510fa82d8c50e1200d945a8d7d45a0221f50ba8837141b1e1de50b048ec042c762ee89afac5d943eca0d5506c78d9a4108d21f586a982a547d8a0a789b7ace1043d3a22f50f478e8d477a922f58be28c3d410160aab11f28269451eb1f710b824c3d614920d530f258336c13922b690be982e9416c61f050b558282c48d20c6b0b0482a543eca0d8e90bac5f5c18621e9d0638882643cb93a75983a8e6d458ea17d6913acf0a42c2a0bd8963ac25b418621e9d1d1a827c46829307586008c8042ece08e70fed858ec10f60a3b04b688ed618923db585048fe025b6b0c01062482824580139b58524825b47a6a1f9b062d8296c10161e0b04858792c19b6175b0b358272456d23f351c5ac57c43d1d28b584d28299472aa088e9f9ac354c2f8a0ba506298214c152a0b63063985f4a7a6b1e9d1d1a8ef543d1e17c512348c4d617e221358b048f8d61b1e2e150b098e6c43c893a358b2482d4c18d208150624821ec14f61fdb0b1d85d9c1a4e0b331feac207414b92fd5970a8584c76f20d5a9deac300416ba384105a187a7441aa088f0532835542f0e1f870fed830ec2fb6173b05fd85b1c3e4e08070f1c82ae41b320b9905a087af414121e311d784835614920d53056185f4c19b609db040582c2c3c560b4b04e485a443f4a08b89caac29243f36085b04058282c3c96092b04e485a445c012a55867e85f7264ab080106ad85d6c3eb6080b0f058242c66292855840087e6c18b6165b04058782c16161ff30f2587dac2f1635149ecac5f4c6f4217dc9acac2c843d61259595b487ac2732b0d5d0ff98342c10160b0b05b58326c11ea0bbd0bee4aa563f3638890b3c48a561412163106b44b25616ba1609046285d1412061692984ac356c3eb6080b048587fcc163608eb14508cb62662b1ff30f258362c11d6351585c08a28456d229158b7a85c843d61211586ad887c42eb52e1586e28584c10a526158638833e4542b27610f5d4c8566aca179104dd89c843d7134158600831c43d761fdb0bed823ec1682))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20811b354e86e6cd63eb304ae87aec470236aa960dc5d9c15ce1fdb059d87aec3c4e1f7b11404ffae16a61fe506b982dcc3ef21e5d1ed08581a47d7080b0f0582c6c18b625eb84d187d0c590929eb8b36826fa63d7166d045f487ae2cda0ade9f75c357468d636eb9575835724dd70d5d19798abae190617030bee48bae2ece08e7057387f6c2c760b3b0f5d828ec3ef623bc9fb5c300416ba0b530518831c43d760bbb0fed824ec2c0e0b470b6385d9c3dce0c4705938c80450d52e6b8f8c87b0a6cd71e27059387f6c1276097b05dd88ef278d71635184c4b1ae3c4e095c9a35c314c10a6176310384a1ae16663fab0b6a88aaa7f57164905a982ccc2d3a1fe5045188aac2cba340b06aa82be473e22cab132587fd4168a0aa914644baae536216449b55c592416a61e1d06d98eacc2c5122ab8b4e8228c2c992cab860082d7412320d190b47828c418e22a15047c4bcae1aba0d531c9585f4c19b616db04058782c1ab61f1b152a8214a72570d5d06a98308c3f6617dd19a58214a6c5725250b4c820e274570a9905c04a8ae1aa60d2b066d85f4c124616e50f3c490ae6402382b84ae879746057081d1828480ae1aa60b1b066d8a42a6f970b2711e5824ec3fa233cb85dd831c247971e27059387f6c12760bbb0638829c4186233e890e5c22a4605a0a709765c59246d9716f10b14825ec3fb638990f138d9ca79970a71157487aec12121fd10fed85cec53d120cb8f9387f6c154d2f4b860087e4418a22be89da5c5f1410a52b4b9dcc8354a669725b1058d48d2e2c921767047382b9c3fb6163b059d87aec14761f7b1725c31c44c9a31009325c28c416a6338b0638822743d760bbb0fed824ec2d8e17670f7382c9c3c9a3201059987974155a1fe504794ce2e16a60a31063887aec3fb60c670bb387b9c3d263201059987f944cf9368b85248354c3e4a16049545c29243ffe1f1d0f5485ea41529348b8f558822c102616449445c7c5c184a0b169045c35741aa60b1b066d8e7ca4e170d5306e587f2c1016090b058d8336c3eb6290a9285c5d8c40f9390b8f4682c8a521732f30be94c42e3cba210b9ed0825ea7c171df905ec4b82e1aa60dcb0fe58202c12160cdb0fad8314c501608529a05c2d4c2ece1ee71e594a02e16c637c29805cf694153a25289ff9c2eec5d22093b040e8d2c277e70d5d06a98352c16961e0b058587c6c13b639f39af885f7253e70d5d06ad82d6c10160a0b058d85aac2fba17630f824cbce1aba0c53042985d8c2fc617dc9279c2d4c108e08e71879c9f4c1aa920f38599820541aa92f7396e98354a6ee70cb306a949dce1aa60c730b398cdce10a6307104d14f5ce2f660b3296b9c59ac1529357385a985e1c148e1fdb059d85d9c2e4e2e7385998d9ce103a095c9339c592451a216290bf28b54463c93c7396d98300258e71fb304d14d1ce14920d530f45821ac3f361eb104d882a5413460ba90b398998257670d5306958336c51b93db3866d85f4a5b670c71053885f44555139b3866d8a6ce405209a298d9c2794152921b38fe88aaa27d670c0106388d5942fa20b409d59c5f9410620d551b72831c2796708f305994b2ce12f61f7b0fed82cec3c4e0ae71059ca86416a53f3386a98c4cc5249373386a988d4c67a624030efc8c38c56063a330beb8a4943ff20a8f1899c2f641b96080b06958336c60ba30a89d19c592416a608cd0fa68793c1a9e176d17e9858a412f61f7b0fed82cec4c312fd3989a87a7448d127d386b282cca77a729bd04b689f0a67a71df91ae98c38a7ba70d3117744b74e1ab624a49ae9c30042c922ae31ff182d042fb60a3b0fed858ec3c4e0b7b0473858a464022e6905a985db41b121e4f046685d342fae0d4f0f4e830c42cba2ee9050e82054166523538600859241b922c53190085d9c11ce1fdb0b1d821ec14763c530efc82f6441c62ae31ff182d0278a7096d13414b14e4d261ef914c98c38c6b26176d0f27823341a9a17d7141687fe410160a8f0545834ac3d4632489ac9c2d4c61f2256513414a64e180230e315718ff8c168217891e6249a4e56260a8f04fc8a6f42f120c0105a98c38c55c63fe305a0828ec6fc625290b1d87dcc4e2708e71bb48b382562727e31e89825b443453d138600877e46826176d0f278c38c55c63fe3046685d34168217d706a785f6c14620c510fed87aec10e1341398718300455c63fe305a08d60c6fc53fe38f708578445c537e398f1859224fc70c010b2482fc47e06296306c4877e461c62ce3157182d0463c717db051d87f6c2c76178716708eb8e15520d549571c5f843bc222e38f27823342fad2ce38bb2857941b1e0c4510a487aaa61c70bd91071c354c1b9617cb0fe58202c3c16090b066d8316c3eb609a31ab1c314c10a61fb31e044a58e12da246314c18a98c2bf2088f04b28d60c1aa92a638b2482bc43d1e3e7d17d187ca41aa924638bc38211c3fb6163b0bed829ec4d052fa386a985d942bca0d8f181183114101609ab0fcd8356c141609a3042982b6c531121a385a98312410f60c7b053d87f6c1876163b058385a1c2ece16e704238349c6e46166506aa8f88c3fca29a09b91c592416a61e8f0f028f9f47c461695055482d9414ba0b3305b98930c118a0d8e9f11c2d4c1aaa17650ff28579416660d8f0f0e8c08c10160d5b062982d0c3cc60bb29811c354c3d560cdb05228df0e102617d293e1c5924104a35430f478f9f44e860c49043d87f6c12f60b070b438319c2c521e050bf28354c145a24c306c782314592a0be30bd98c12249870d530b098b8541ab6080b0f558336c7f0a0a4493a1c30042c920bf11f81884d42c522cfd05bd4d50e180216491b2182fc47e0621350b148cda416f536438b2482d4c1892087b053d87f6c2c76097b047d85d9c108e16290b5485f941aaa0a650f328223c166617b304ce835a4106220d50beb4d60e2eca15e517ea8363a5307218312018aa0a4307164906e48c3e45e06268386008cc0c18912a838600881442c760a3b053d831247e060b410f7887a3c2f8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab09707c354c2bce0825119385d4c2e661f3317b98314c1016175b058d8336c3c160c5b12908fdac122d37f786ae8afdc7e2e26f695fbc2d0c19c215e71b7b87d0c118608570b0b8294414e21ebb0fed85d9c59ed36f786ae89bde2fba0b1b040587e6c1346082512bb4b3de16a61f4304618215c2c2e0a5104128c8dc2f660b33050e88e9a76ef38370b1f87bcc626e28b7103b8e5dc4a49257797b98bcaa72ef0d5d0ff98582c1a16080b0f0582c2c1ab638769d3bc357451420b610b058342c64aa1e0b05858e1de2db60c9b18e385f7240ef0d5d06a982d0c41ae3f170bee82c6c2e361f1b04058282c3c161e8b0f3582dac3f361e5b06ad85e6c1a961ef504d188d5c61ce33170ba98330c166e0b2314e0828d2516f0d5d0bae8dcdc41ae235712eb4dcde4a4a273786ae8354c3fe6160b15cb8202c3c160cfd06118356c2db629c6989bc98dc144616b51833880dc2de926379e1b82ad4732a2524991bca09c444d22378b6d85f4a786f0ab506ae85bd47e2e37c69c1bc35741aa60c431ecb480de100216b505118c19c134608f50fcd83304101632c705758fc826baf37cb04ae4975e1aba0d531d6b8c19c134616f5042d8316c3dfa3c669d6bc35741aa60afd067e8308c2dea17d3047587ccc12161f5b05c94835e19b616db17abc202c3c160b6b0fcd87c6c66af3f4704d148d5e1aba0d53132b85bd416d608eb18338202c12160b1b0fad8fe5c2fb9265784008357448ae0bb5057e8c19c572e29590f7a4915e1aba17dd058d8202c16d62b589fcbc308c19fa17d306b182e4a772f37cb0f2e4ae5e3fe63b670b0548e5e3c261dfc9ecbc7b34418e2ba71ccb4965e6cb216f49ccbc357416863d670f798fc5c2fba3317058d87c6c10161e0b0fcd8796c1ab616db04d18c39c5ee617c5104bc57c4146d3f1786ae85d0c177a0dbd0f7a8ef1c60cd33178400829242c920d5d06a985f741636171b0f8d8202c14161e0b0ba582dac3f361e5b06ad87d2c1a9616db0f7a85bd4134609d5187387ccc15860cc30459832cc5ee60b931aa385c542c2a17c50b6082704165209c90f16824b42d521fa90ba8831c43d7609bb0fed830ec12f608c70b148307473221f0d118d4c39e1aa617d3179587ecc2f8a08e305c94ed9e10161e0b0fcd85b6c774d3d6786ae8354c64ce16a30611833f415fa16f505b5823ac1016090b066d87d6c538d32679833826d42de93c6785058782c12b6175b05c98ed2c7e51306785b587dac10161e0b066d8316c774f3e9904d14ae9e104a3ea699d3c5884170123a78538826ec17760c3b049d8231c164e1f0d0be6825727d4f080106ae87bcc7a4e175d119389c9c15fa0cfd042982d6c3eb60a0b0485825ac11d608f50661833041469272784d18316c3c16175b1a8448c9e6f12251a9e93c35741aa62827111385d4c5c4e31278bee8bcac53660b1a9713c35741b7a0c5306ad8202c3fe625249113c35741aa617d317b98202c1636373a9413c357419b620890b6d4ff1e75023ad106244df1e2fba387105b54ef1e1aa60b6b04758202c12160cdb0fad85f4c3f660b9294e3cf024172531c786ae8354c2e860dbd0be987f8c17253ac785118788c618d32c784008268c3f36080b0ff9827ac1702162104c64c31e7f7617d29063cf5c44c0d3f4786ae87bd44ab216f493a3c20043dea3e470b608a16416353d478bee8308c2fa5354786ae87bd42dea0a35057e891c43cd53e478400835743dea16f51bc085b042fba09b1057e8b11e2f16322904d14911e4e0e0b6117c38202c3c962b6915c34be1e16d61f9b17b98de044a352b8786ae8354c16362a870f7a87dac11d61e0b04858316c3eb609a304298314c3f660cfd10454aa1e10020d5d1fe485b042fba09b106c585e2c3c160b0b0fb58596c2dea0afd04d149c1e1aba0d53192a8a15418a609a30f99836f45e55250786ad85d6c10161e0b058d8336c18b628bb04d14981e2c920b5d04b685bc457f60abd0bb787bcc7ff616290bf28caec2c123bfa9ffdc2dec2c7609f110c08efee55760c9e95fdc300416ba34fb048c8346416320bcf059e85a3c40a2163b053d8261c2cce0c490af88eeec161215e50fa28ffac2d2534fb987d8f0ec2c760d2717344c3ee1802164905a9858a45eca097b06bd82dec3ef61fdb061d858ec1676087b0f138781c15ce0c4904ae8797413e2081d05a08baec174209a11c3d82ccc3fca177313de4e1ee16ba0b530f218350c11f13fbb86ae85b6c3c161f1b1b284eeee1002098f05c787bcc2f8a0ce11705820e43fb20a9904ac87964710a0b80975dc5a3c3de6218106d78aaee612a2e14995dc312414f6163b1ee94b2ee1b8a08529a5dc7a7414b924bb8bee8e2ee184609a2945dc35741aa61e23051185f4c6e7717430bee49cee12b217dc9d9dc59247876162904bd87dec3fb60b3b0f1382b9c12ba2e3b0f2e484ee3cba34990f134b8ee47360b529b1dc5e841499263b85ae890ec16a52a3b8b248799c50762a509e1dc300414760a7b11da490ee18c60a630b294a0ee2c92096705b3858ec16760d270f3d8797414d20c4899edc2d4c2e260d7316edc7b6415f135db866185f4a4bb70c010b24822ec10f61ffb0f138799c1892095d0f2e829a45eca162906bd82dec1876163b05338ad6c2d72082105a088604105a0d0904c98594a56b70c010be087fb41aa13d5b8600859242fb6097b05a0858a414120c49053d858ec108e0d2706aa825a43cb9325b8b248259450b61eb90403830ec124e3980942dc5ca42c91305b98d887a4a40b70b5d05a982ccc2d3a340b0b918228c60c1339b8ffa831324737081d041682ccc16e6165292cdca6042c760a3b053d831242de23ff31d5e4da6e10d21628934dc35d43e460a4c954dc59242e5221ca914dc300418e2356517644d26e3fb61ebb1d5e4e26e2c920c490f948eaf416a60bbb1748824ec1b6634b0958dc5f6c12f62100918dc57c413dd3d1b8baa87d5411e9351b923887e6a4a372f2b04d14e46e75660d55126c8311c2fa2093b19e54d86e3c4e) (ReplayFast.packedGroup 6 0xc010b24827c478760b410b1485e8412f615f50fed87f3458d56dc1840985e4a9b8316490b0485794599165c19bde82f2a8b830a4906a985c943e4a081f0f798584c1346164514d887e6abd83179f0b61824ba9d835901040e92c02ad831f19041c59b0610020d5d1b15894942fba1fd9041c83564745562c186ae959044dbe2b4506ac820e42d3217dcaa60c20041492097105078200414921e7105b885bdc2cee17c519e75fd064b621792afa0c354c2fa624291cd95dd062bca1ed9047c59d06cd020d52a3a0c21ec18917b4186a9955042f260d5b0bad8202c3c160cdb38a08316c2fa60a7304d15d50675ca1f0caaa0c354c1026303f0be95e5061aba0d5305d185e8c2f25714186ae8354c16360cdb0bee85f4c18466d80a720c5b0c155d7641958283572ac83080115a282e0415320838ad20c34543ed20a4906a9827243e4a0a9f0f2f823bce0821704a620c2efc2d860caeaa20c338c65420bb2a220ceb7c16817841858e96802b0833da10bed5a106138a0bc50fb75c10610020d5d0b4c82a647b017f8186ae8372c10722b0515a25de061aa6160b15cb8782c3c462236adc0c338c2f060952a5c0c2d7416a60aa30f5c832e413662d64aec0c35e43c716d8186ae8354c16360cdb06ed8e1242fb9798185b185d8cb101698186298214c2ec67200a8c0c356c2eb6080b0f058792c14d62b69054a5da063e861f3eab40cdc042fa5668184d1968046c521f9aad40ceb1c1aa56a819e1d858a295030b5304bd87dec3fb60b3b0f1382b9c3cba095d0b4e89642a9030b5306938239c67c20a5cac40c8c9c7a3d6881841b85b0c3e6d708190288a8ec2c763b3aa040c7ca42c917f019a7e83002be03080104d18ae5c18b60b8115a28782c3cb22ab0ad80ced2c59761f6ea580c5924ea02163b053d8312418d20a6906aa8fb9414b975018b248211c1a4e0d5504b482972b20349013480c58ec7875490185a98211c11ce20f2b080c59243d3a1e5d0f138349c3fb6163b0b63829ec2c9a086906245680613460973164c87e6ae4030be312af9b00416fe337ebe00c7fb469755c018f138be02d8031fff16ff8cdfc11da08cf0f3f8d8042ece08e7057387f6c2c760b3b0b09821ec3ef60d1f04b68effe47fe0c4895ffcb6d467ff0af10b1448ffe2c92283f10c04b7fe4bfe0cff19bf497fe43fe337f0fff825b43cfd21ff8b2482d4c3ffe3f7f0476827b42bda0ccf04bf829741a4e163b0b0982c7c76021def0be28b47a7eff277f0467820945a3d277f8fff88dfc3cfe337f86098dbda46ff0d5d060985f741636171b064d8202c14160b0b06e58586c1a162dbf0624821ec14f61fdb0b1d82c1c2d0e176704238584c6dee0d1f102882d4c7b7e0b3305f2823141aaa16650f024f6fe3c3a2ce096dfc2fc42c2636f70600829241aa60aed0b768295c1a3e0b2d0b0482424797e30f905a04f2fe1002174105c0820941a4233a8945fc20044dbe2b4505e2826c42fb21eb105608e9142d220998919fc20944dbd3d3f8b1d828ec7579353f840087d843dea0dc1041c4c4fe2f2e0ce11ab04f8fe2de21628971fc2d742fb60d3b0fed82cec3cce0ca710f74f0fe1aba0d0b15cb82c2c19fa2dd8941fc58246dbd303f86ae8336c2db6080b0f0587e6c3e362a5504d14cf7e16ba17db069d87f6c16761e6706538e4e43ca531df84b38e7bc17061e52976fc7d9412f136df8678858a24dbf2b450fec4eb7e2c9217db051d87f6c2c76087b05bd831242de21e090b144c37e192208b8906fc20042d820dc105ea87b0c1b4a08b895afc200416c216f50f7a85a342d820ab092afc5b14144a1e25172f8f47c2c260d1e972fc357419fa09a30fcd8316c10161e0b066d85d6c1aa60a130bf18314c1a3e38c90fb74fe7e10020a490fff879c412e20d7105b882b242f6e0bf704078583c161e1e0105a48fcbc2dee166d18978354c3ffe251f19008239c2c763b1f1e8f88c9c1826175317b98214c10162507050d8246c4d5d3b1f86e285f143cee3b010b3b4f47e6c5e0d52968fc304c3fc63236928fc357451de09a30fcd8202c3d560a1b048d82c6c2fba0c131ef7830041aba0d530f9685cb4196a15fd068e879cc3cba0d450693879dc2c76094710c0830842be93def8fff89abc6bdf17b50f96497be6fc21e5c9cf7c2d74114e096710f7c7af43ca60a7d0b294dbbe16ba0875044e857d43bea1e5d0b3e8789c3d7a1fdb0f934e3be14ea0b409477c357440de2d6f11b782b6c2db60a0b0f058586c3e362c6e91b7c354c7cde17d296b7c35741aa60c23053985f744eb2171a90b7c2274795d3e6f8661827dc3fda2ce10b1d828ec64df0a7b04a38d1bc18912c6f9d9785f7268df0c010b1a827c42bea306f8bd082d0240df164906ae8354c19fa1fb30bee87c6c3c1616db0be98330c13ee1fed04ae8b3842de21e270b1d87f6c787639409357c7c742e593aaf8f118d76a555f0d450b0a87912455f1fdb043d4f2be62161649044e891a41a121e091281858a2415f09b50f964fcbe1aba0d53159782094459d3b2f857e87cb2565f0d5d0bee82c6c10161f9b04d1895dc2f8a15f10b3b4c4be1aa616c510718e8bc6c5f32370ba98f63a745f0d5d06a988c9c6ee60ac30f998314c16b6175b05058782c2d9616ab062d82214134609990b7e82f62679f3acf191b8d73c66512dcf840e82eca6b9f0d5306ad85d6c10161e0b050d8316c13460a730fd985cb2759f0d5d06a985d74459f2327066187ccc11660c5305ad85d6c3eb60a0b0f058242c12d60c1b062d823ac179a09a3051a82bf411e9354f8b248357416a63f0f065282a943d4a0a9706af835543de61f87061d8201c104a244f0bae8b63a489f0d53191b85d4c7b1e0b431f8b87d0c11861f9f069787ae474ee0a51049b4f63e624e0d5c96c7c354c104a344911938bdcc10161e4b05a18330c3e660ac30fcf8314c1a5e1f5b0f5c8242c14a208eb049b8ada45142274713834fc3e10020a4906ae8eddc18220a110bab87d5c2dae1ef31bfb85d745c1e0ce1106b8eb5c588e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x800a7f8c206418320bd8abf8c20041aba0c19050c8aecab7e30a4906a982c6c2e36080b050587a2c10d61f9b0b458268cd5e216731a42597c616a637cb11a58e46c4b22095ca4f8c7e6c2cb6080b058582a2c2f166af0af78c35743c960d4b04058782c3f361f1b125d5ebc63bfa3cc915a55abc6100209b10b58858841ba162f18400829241aa61e8104c0879c412e20d7105b885edc11ee170105a4903c418e61fb3043995f0281e30d5d06a9965c4134638410f11829cc184617dd058d85c6c10160a0b06e58272c13560d6b0b0d9d9c42eb25571063087f62aae34eb1065687ed42eea1fd8acb8c35743f360c5b04058782c14360b1b0be585f74b4e2473127585d9c619ca1644ab38c5eb42ded66719ab9835528ce330693ea85e9c63ec61792ad38c5eb42dee4a71bae88c1a42c766271853d8251c87a17c71b8589f54413c617830bed8254c3fb61e66a238c35742eba1df90f799f6c42cee7fb10f3b946c476017fb1bdd88584cdf630d5d06a985d0c2fa60dbd3fa08336af7630d5d0409833942c8a1eab04058356c1b7a1792bed8c5a642e861763379883214101616ab0f658336c14163c4105ad9b704c36151b18b1d9d742c3630bcb042d8f82c70821758b758c77e49d6348b106ae833cc64023f9f0bb38239c15ce175d041287f6c2c760b3b191b8b47c10f61f7b13b98214c77fe0d5b1755879dab16316493f2882d4a916308252d985c2c616ba7d51069d8cf7c16760a931f025bcc61aba0aab06de83212ae631629050482d028e630d5d063094d42b663403105f49d7442c760a3b053d8251c3de60d5d23189d8c42fba0b1b0f8d8202c3c160d5b0b6d87894144a16770f3b8214c18a60b6304098f1029c63097505a05d8c63c4a16773318c5a644a154631a1e885bdce8620c6106708375c2be2259b0b3b8db1482421f1906d28a7cae86364311f8b8f47ac8630b75046685d34d5a20dd704fb8966c59663bff15bc500c617d261d13ae8858ec14760a7b04a394f44b7a20a250f3b56f4612b20a1315578e6c410a553d1ac6885bdc87a37d51062485bc48f816dd18b788ecea9ba3745104a95d7462c920b5305bd8349c11ce2ce10f2e82074183a6e50a8e8df544a1a161d186ae87ffc15e63e99056d8282c2c360d1b3c68939443dfa26aead68c92143fb16ad1860085924119a174d06eb827dc3bc21ee1165982d0414762ad10b1d8eda42c5178d1860987cb2b1a30c1338688b6a410a570d18609882baa1a316491aa28be149aa20c490b1d82dec1a4e2ce10f2e822a414d21628ada8c59d43cea1ebd0b9a82d02a6a31fd904fe857f43e597d518600857842fc20b40a6a8c229c12ce7250aaa8c592416a61f27045387f6c2c761e2705bd8239c59c21e5d3f28c5874143a6e5199f0858a29ca30c131af75d9463d7a17351c77599463cb20b80a328c2784f4a30be105a05694617020d590bee5294660ca3a1ab928c2d74e8a231df04a9877d417ea1e030bbe87af2e8a3393905ae5514610021e610bb082e02f0a31ebd067182ccad0a316493c109264440a2163b051d829ec18927b911e1d858a412f61fdb0bc39d842f72316490b4a831a4fb221629046687d3451a21f3ebec8c59242d2a0c690b14825ec51a21fdb0f5d8eaf4b32317370ba687cda93231ef30f669e244bd22178f34488367abd23080106ae9324410320c19050c858643fce0bb70f6785f3c12021f01066e8793c2f5a3733058a8ef4a992362e122489224417f25610a248c5eb415bd78918ba7822fcd12317ad317052246180216492af0918442c52097b06bd82dec2ef61fdb061d858ec127608bb043d87fec2f0e1e2704d387b1c147617470624827c443020b4104d085e845f021ff50bd687cfcec22169539708966c149a095d13328354416f24b80bb08d2a041aa9561192cd8cf92cc233ab1062d518467876163b06939f0049d8209a50b4a835741aa676e127709ab8449e617b30bd685bdc3e7e5de104d187d0c198624290be996a0418de0cdb056d85b6c607e3fbb04058282c3c160afd1ee9821ac2c360d1b0ff582fc455160acd0656577861aa61f9b04058336c6bb555e18b2485f141b8a56e10b148f0ec2c7641e10ff692284ddc141e1a7609ab8414ca6ee18bd687bba9dc317ad04df5db862f5a16beab70c2dec2c7615f104f8886043edd6ae18bd687cfce5c316c30f9754b8660820c00b170d4284104a1df93730931841492164906a99258415da16ed052b877dc1afe08bf36b092d842c524ec10532857bcd3020d5b0fad8202c12161ff3058d87f2ccd814b6184bd82dec3fb6163b043d831242be271a0b6b0c32bc98824621045b833842be215ef0f8c88ec4d3014961b0b08283c7e1e16beb0b0c57c4d54216f7295087bbadcc3080106ae8354c2eaa1f55054f8577c187e0adf047a8c19c16d608eb04058242c19b61f5b1ab153186db4244610ff699a84ab414461860085924bb42162904bd835ec16f6177b0fed830ec2c76093b043d87b1c14761747062487fd413e20bf105a088604134217a122e08208c14995da1b4508f0eadb435ec10ff696684ab4316490b14825ec3fb65c00acd0cf0ec2c760d271a5d5c6862bde09f105f89a60443020d5b068f8202c143616130b9659a8678764b010b1d83594a9016aa184008d53c3c0254c0a950c5924d302175b0f058316c134644a1165988144d2021628a250c7cfced020cc317955a2862c762050a450d52043cca4b00a850c35741aa60ddd05d185e8c3da609d306e982b5c1a1e0add0669826fc17260d5b0bad87d6c10161e0b048587fcc3c960b9b06c58316c11d6592112cd826dab2430bf916108c95413462b5f0591584863e820b80a090c354c18a608531f7582d8c3fc63028ab10c788412420944a310c81447f8e32b11e9f5a8862c9229811fe3858ec14760a7b1d5e8e26c3d7623e515285d086100226df15a287964720978219028858ec14760a7b04a391f041891602184058782c1b96160b0f8d98b029f8316370fa68247aaf8309a310149b6028f83) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5b3ca0554e618021ee1291c514e6100208a1331c8202c3cd60b6b2d8c833d2c27308010fcd8202c3fe60a1b05c087c8411420cacb31cc2bac13d60b9b0bfa92862d4731fcb048587d6cf28152398ef082d02c4731f1906d2820e4cb821f04b61cc20043fb208390f2c8ab62c8730d5d301c8268cbfb25fe90bee8fd1c2dfa3090b01cc35743f366b19123857f6614920d5d06a98268c2d8676d920ac85bf415fa0b250452835243e921fd906e582f2c2f96082b04058282c3c160b0b058d824ac12d60ccb06759596419ea1fff0fd682ba4175a0a35044c8c37aedb3080106ae85f7416360c9b040582c2c1b961e6b05b58342c3fb20839044c82e0411420cf52a6cc2eb4146964d98400829241aa6097106b882dc419920d0f0b80935641636171b0f8d8976410160a0b0f058372c3f3609cb04d585b6c3fb209a320ac82b0c2eb23c410fd99d9c29ab30d5d0bee905643f360c5b04058782c143617cb0fec827f42bfa0caca0acc35741aa609a3056185bf418463458ab2cc35742fba6b1904d182b0c14920d5d06a985f74184616fd0fec8372c2f96080b0f058336c14d617d3059285c94152968598524835741aa61fff0476833b43dda0bd3052b8795c3bee17f704678317c17be1e7f05bf823fc19fe08c9046982b4cea3273e90bee859bcd63209a30b618208c2dfa0a23057e82efc3fb20dcb05e585f2c1056080b05058782c16160a8b0615824ac12d6099b06c5833ac14720cf505f4955445f021e27049387f6c187617db05fd8581c2ece16e70b1c96c6410020c01050085d0441be16c106e882d042bde0ab10498822dc3ff23a7cad8cc7b3414696b19840087e6c18b6080b0f0587fcc2f961fd9041c8356455b175198400835741636171b064d8202c14160b0b06e585bac3d361f9b0af585e6c1a161fd9041c8268c2dfa4a1905c08226484321ec2a50cc2004164208a1052c8e42a8433080106e082b042c196c19867089494116e1ff30685820143ff2080b0585832bc2cde1f9b064d90066134608c3191057fa610020b1b064d8202c16160dcb05b58342c3fb26be98b7a8d4fc667173e986ae8c8842fba09a30b2c99842bbd316490f2e85a743d3a55e9a934858a2cbd349e904a9517a683d20952bcf4c58ec1a4e08e71059527a616ba0b530f898324cf0a141e985ae82d4c3dc60ae32774c7af42e260b32ab74c7e6c18b6080b0f0582c6c2f9666c0a574c268c19865a80a974d33a41aaa42e98b2482d4c16ca0aa91954533a616a61787052387f6c167617670b9382ccc3c3a095cb874c29241aa60ce1067a82dac2ed61f6b06758c19c10160a0b0f0582c2c3f661e4b0f5585eac1b160a6b04158272456d21eb1054a820e413520c6506829d9c2f2d30b53060e825743c4e09270fed830ec2ece16e7059982d9415c654411c70559a616360c9b040582c2c3d160dcb0685932a2e4d33985069b549a64e260b52b134c34ec77d21ebcbe34c7f644e766c69840087f644d926650aa34c7d0cbde164698f119e10288d30d5306e585f2c10161e0b0f558316c58e60a44a034dda24f3125d89384485bc410020a493d649a0a4e9526d4937548e1044d423ea10fcd8296c2cb62b6904058242c16160c2b0b3585e2c152a41a905688234413920b8106b08850283535a090b5882ce418716ea98b248230c3e865ca91659858a42d521e9d12348b90417e21f7138a4833a4cf124d48ae54c22bc2ff20a6ea654cada4e84174a9852497bc4e4122b69245487b94b69209c8a454c59241aba0d5305a982a549c525e290b54858a412f61f7b165987f6c16761e27057382ccca252592904d1829cc184671410bee8202c19361e8b06e582c2c1a167420ac94c7e6c10167141068e8ff52a2530daf048f85fe42d861e2eaf14c2924ce9209c8a714c29241aba38410fcd8202c18560b1b38a085f741a3a78290b54827243f4a0ba5061c8b9044a522bb316da82d643edd78298b248c42c2c516829ace497bc4a051702984d08d8eaa0530a4906ae858dc19ca08133ee48e10412461f9b33a08202c15161eab058d82a6c2fba0b5904a2836a4dfe17dc98b248f5e4127268811659858a42d521e9d12f79fa22b3930d5d0bae9eb242c6e0ce53f648230c7af17ec99c208248c3f360c5b04058782c3e56175b32645eb262c920b533664858a412f61f7b0fed82cec3c4e0ae717395b3263d3a0c31123482824c19164c98b1b8204c2f262cbb33a085d8c140a162d1a455832618021e5d129482c9c1682093b0be082eec2f61674986ae96fc4bf1224baada4c354c19ca16e50b39836bc134617f924f885a443c5d6d498b72941229a931f430461965242ff20a6f24a4826bab29308af0b179252655a22db4b8a4c29241aba0d5304e48792c12960d4b13508202c14161e0b28248372c15560bab043587e6c1356160b045587c6c13461fb30bde836f411866389068a85a14140a76712424c36bc2ff21e2ea824c33941b5e17f90461878babf130a49052d927c412160d2916b959e261aba0ba5054a831ac141616ab0bde836f42d096389854a98b0418c97d89862c82512bb1308010524879c412e20d710b80911c4c5e1798999008239c15ce163b059d87dec8311618995ff85922831344890b245fa261492164904e4878a4d50176898400829242c920c810608828442c220b010f8b9682419ca09173c448c80411ce0ae70b1d82cec3ef644899e1d8f8faf1136089384485fe411861616b844c5bc4e1026850b044d1c2417e20c492f84d46c414f56f098bc58f41416160c230b2d8268a8e130d5d06a98344c9c1209a305398308c2fba0b1b0b8d8226c10160a0b048587a2c1ad6161b040d9c4242bce1ff912cd5c42615620ce10fda93024115a0acd04e69ed029c130d5d0fcd8202c3d560b1b139d82512b413384110148a8aa94130af116b45c8261aba086b0b358202c12160b1b052d892ea98130d530fd9829cc19596409840089b7c568a35950bac5a0262bca4dc106aa8312475a20846a004dd7442c76096736e85bfc6f5e2) (ReplayFast.packedGroup 6 0x1733059985a74772d4e5586a987ffc1b9616eb0f0d87a6c1ab63e0b2d8085e4cf4e21f190fba87cccbf295c5586a987ffc9f2a080b06e5879ac2dd61e1b0f4d8356c7c1617933d3887c643e660c352fcac5fb42c1a1ec2a7cac354c3d560b1b066d906542ea60b630bc985d6c3c160c5b1d908330c122e5d95842b8b2cc1802164917c08c1a43c4e16f104f887f6c2c520b41047d87a744529419586a985f4c464e0ce5061195f042c5a0944b34ac35742eba09bd280a8579c19c208e10bcb82fa42eda0d5d0bde8230c1b7a1f430ba18585c10ae1ef305ae8354c8a2a55513c8a87af410aa17f9048b8a8acb4120825040585f4c3d160dcb055585b6c2d623e0b0f058345418b208ab0f8b8da2c3e0a0c75058b858d47a314515852a9e622f22b0d53041292854144a1e25390a87c5c162e6fb10be98336c10161e8b06e582aac2d623e0b068a821143e094a158b789e082e42b0a250f1287c5c162e08130bc982d6c2eb60a0b0f058212c2d560d8b0b58834542d0a1ecd0478540562e6217e929f2836b43de60825191b8fa24122e1ff905a188bac64022cf6b5f2c8d2c64014be584058336c7d3153e5846187d0c2c2e2125042b8294414e21ebb05dd87f6c1276176705938c8047552095cb8f2c2094cdc951e586ae87e6c18b6080b0f0582c6c3ed62596bb72c58ec14765538b372c7bccee8a179739b28d5842bce17e937a296e94c9ca20e30fec9b3961aba3d1f0b7e827f466e564e586d682d0caaca1f95190085d9c19ce66c50fed824ec122e1ffb0bfd9cfa44bb21e39058d8585c10160ab906e585c64107173658f458362c2f16080b0f0582c2c163617cb0b2d8b112aacb16490b9896e94a74a1e9505ca901942c2e466504058372c3f361fd9041c8268c10b2171904119d8128ccb0d5d06a982c6c19b617dd39f48245ccd8a70650be58782c18b609a3061185f4c14620cc3042b829444166209904385c1963fb20959051287c5a80cb0d5d0561900943fb208390f8c85ce451166e2504ac8d46ab74b21250ffc8245c4bb273e8a9d2c35741aa65725042b85b0c1986161730d28372c2f96080b0f0582c6c19b60c5b0bee8e2ec2fa561a586ae8354c16a61fd92a528202c3f3609a30b7e890a47f7609170be999b142f660b3306b29729475664a50ae52c300417c209e1183482d02a94b0d5d06a982d4c16360cdb151585f742fa6091704ac85ecccd8a1f170599857941aca6670ab92c35741aa60b5323e28585c158640250fec820e43e321739058b9b8943f36080b058d8336c545617dd0be98245c12b217b3336287c5c166615e50f3297896a5d22672b712c35741aa61fff04d190564485217dd058d85c6c3e36089b04058282c3c16090b0465821ac139609ab0b6d832ac2eb217d30502833943f660a953b388222415d1402586ae8372c2f96080b0f0582c6c18b641590bee51f1614a27ec53e628b4442e32161d041c825741b960927059385c9c10160c3b049d82cec1636080705dd8291ce7d21eb90438835541af20916bf62c300412ca0d6513f08ba442c7672c4b362c300411ce22eb0b1d82f8413c236c8b962c28ec10e20a7106509e942f98b2d110b0e825743c4e0927059385c9c3fb60c3b049d82cec17f6080705dd8291c197208712ec083552de8b0d5d3da28354aee8b0d5d06a982dd4e28a7b458ba1836f42f7a083906e585f2c3f96080b0f058242c19b60c5b0fad85f4c134645458fd985e4af28b0d5d05de85ef472921ef4b8a2d03e42c2e724506d69f9167a3e5e4586ae9591415fa16fd1448559161aba09a318338316c2dea1e0b0afe8aac2e48b0d5d2f7c9fc14c50a09a3183387e6c10b60c5b0b2d8202c14161e0b058587cac16360cdb0b6585aac12d617cb0bc59cfa43fb20839189f8245c10b215fd04ac826642bce2125067a85bd46d161f17048285fa42bca0a3105128354cf50a17d30bd9893cc2c7630690b838261c3c0a0c012974997c42e8a3ff30550821c48d0b179105a05ea161aa60cb30f998330c110a0dcd051a58a161aba0d53057e85bf418461fd906e582f2c1056080b050582c2c19b6096b067585f4c19ea0cc32d8c5fc162c920d5d0bee82c6c2e361f1b04058282c3c161e8b04658372c10d61e6b05b587e6c139615eb068d85e6c2db6313f0fec820e4134615e71092821642e320b43041185fa4fff25bf90f4a82e54ec0b5405042b8330c48520917051882be42c0e1e070fed830ec3d761e2706bd821c43cba08511ba05501614a20db90ffd8201c3fb60c3b04bd85d9c124e600584ae90016b1621e5cbffcc354c3ffe0a730f8e82a342fa60cf50b7a8330ca9b15bf99e8f87eb4c7f14bf985a385b1c3fea164cb1fcc354c3ffe0ae934fc85f4c485217b30f1185d64170a40691834954e2d3f30d530ba9832cc152a17b9059182ad43d195ef98f2a82554640208e70b1d828ecb1f209a3257c85eb47a3d4af986ae8354c2dfa0c23067e87f641b961fcb04058242c19b61f5b0be99e3e63e661792ac7cc596c1616178b189f8579cc1f3553911a5503e612725c792d3c836543caa32010fb38339c1876093b0f0385fec2c7251790fcd8316c2cb6080b0f0582c2c163617cb0bc59cfa43fb2313f048b821642bce7179851885de2a2f30d5d04d19056415860823121485f74122e0b1b0fbc8202c10b221a0ad3cc35741aa640793e5c8268c82b20ac305398f652b8f30d5d06d6981e43f360c5b04058782c163617cb0fb585f743fb215fd0b7a581e682b23d1ea03cda16410020a4906ae8354c3ffe7f39064085b2415ae16010580825242e927cb904d190564158624290bee82c6c2e361f1b044d8202c14161e0b048587a2c11960dcb04358272c135616db06558c4fc3fb208390be985d643e3217390fd9859cc140a0a950b2285fc415d17cb986ae87e6c10b60c5b04058282c3c160b1b04b585f2c3ed617dd0fec857f419ea16c32d8c5fce61aba0d53326c990e42f461fa3056e8334cd4721fd9041c822642d860801309c8268c8a720b81369cc7fcc1016))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x626d2536820142d860b2ea4b6c257459c2216f0f1382c9c2c761fdb049d87eec14f6097b05dd8312477fe17b10fe885c2294db0d3739d6929c415bd626d86d6981b443d57c6da3d6931b41a6d6c6d954d9a88298db706d04c187bcc104a586d3b86921b2b0db0dad0bb69b98290db4a15271a5c1b63eda770d12cd581b61b0642cca036c354c1b06258505b58c19c10161e231ed959eb68ca20c00a3d6c25b4975a4a15063098eb2975b0adf39d6c3384c75953ad9d578268ac75b08252cd650eb6164609a2bed6c21d4113a1e5d0f1387f6c168e16c719cd516b67f320b52bcd6c2decabd159adbe568792c1696080b058587a2c15960dcb0fcd8356c13b609b11f4c826441aa60983041c8268c13320cc30be98d1cc3f66632cbe56c354c111a432d0f458262c1b160b8b0bc58202c14161e0b048582c2c19b616cb0be585d6c2cd6165b1f4c8260c2d86083904d18330c133217d30b3987ecc152a632d858285e4a865b0a4906a987ac41362702d04c887a443f5e0b2f04e485fe417526a2d056f8b8941b060cf505b58c19c10161ecb05cd8336c2eb20b231f4c85d4ce1d16a2da50a928b6faa2722d851d894a42c76169d3e16d49a440a15c2d84929b0b617d265cca616c7f6c2c76097b343a590b610020a490f58826c415221e911e225c0b6149229411430826c2805b163b3fe6c2deca0e95fcd85f48249414ba1e2739e68349acf9b6ecd041c51f36a8a21fd93566820e2d79b178704239cf363fb6163b0bed8251cfaa24d50aee6c25e418f23221064c830e2ab9b0a99332859736a3a217db051d834ec3fb6163b059d8789c3cce08e7065388ce2bd9b1fe1250a5bb3610020d5d04d89d084c5826409056085d7413316acd84008322415121f210f6082e02859b080106ae82dd4c19a1f15044a8fa6419b6080b06e582dace19a3d1b21c65c33610024ff106ae58336104a4f4ca066c7ffc2f1e0a9f21c68297a9e9b674d21c6877e4dcc1674d84008357410320c191f05877e4a899734d8fff8203c159e1fdf1292877e4e9696d4d840083574b49a17550faa82354153e15df0f7a82dac10160a1b066d877e41aa63067066185f4c14e61fb3069659936138a0bc50bac92c32b49b080106ae9913410320c190bc785d3c989a08951f308fa62989b1df90bec95136104a20e2b226c7ffc871a080f052f879fc3e861df9305a87bd4bf1a0a0d37c657e36181a1ef4b7c6c20043bf2498d3a5a82f14c16a1ef50b7a82f54d1ea0b81040582284e369438d85248354c8a1a0aed0b7682f4c3cae1df70bfb8317c17be1ef331465263610020d5d2ff485f7482ea0b6b0bb5833ac10160a0b058587fcc3dd6082b0fec820e41ab2421905c054a362d3a7ac8b146c2fa43bf21f4306ae93c3418c26c19129287fcc18160d0b39008202c14160b0b0fcd8586c193609a30bee82bf41a594f0d84129cc32ee1b55392b86c5f6c14761fdb0b1d8789c16f65de8a586c26642fb1730d86ae877e4bfd217dd20ba87dac19d61e0b05858316c10565ad0a286c77e410020a492ffa859c43ce2097106b882dc4199217e70bdb835dc11ee0bf70b0782c3c3c020b4905f49203418c2420d0f8a9dad2841b1f43305a947941aa609a306618835c7e8e3c410b8d829cc3f662758a406d29d42d8a1e250b3b87bcccc623f2eaffad57d414920d530fff9d7d4164a172506a487d244a4a0ce1057087fcc101608cb043582ba43de60825054a5d7d6e96a2524aafac20043de61f43233a907d4e96a60b50f7a85bd417aa3758a0fac200414920d5d06a985c94114a1f490b69983d43dea16f505ea9a3d410161f9b04d18fd1c15fa171b064d8282c16160b2b0bcd8342c16462ac905c05a3d610020d5d0ff982c6cdf6960f58400835743ffe0b6b0bb587dac19d6080b05058782c16160c4b050d8246c163616cb062d820ac3e3a17dd04d185b0c15fa0cfd0b7e87f642fb21fc504e282f1413320a010604822b282eb080106ae87bd42dea0bd505da857f4790a0b80a33ac3574c56a0b6b11f587daa94eb096d37585c9d63d760dbb0fed858ec12f64188ae3acda2c2e096c75954d8ffcc18e20c311765591d62f220db8a23ac7f6c2c7617db383a5a1d612da4188a43acb2a43d757075853d94b82a0eb0d272ef4581d62c920b53065282a941aa96fb58bee82ed4170177b5840082fe4e96a28a121da982d4fd6a1ef50b7a82f54c76b172105c050ed6192a3e99066d8276c10160b0b0f4582dac169609b10b7a87a4415223b60b8dac2b2c1b9617d90b6182662fd6b66b515b48792c5eae0d4abb5ac7bccf28a7e44b35ad98d43d6146b58ba19de02f56b0b6b18338202c956b0b1b066d8a2eaa56b79452a5a58ad610020d5d0f7a85bd41baa0bd5239a5d2d6198678b4aa5ac3574bc8a5fe90bee5e2d61aa6160b3b208ae5c3c160c23111b582d61aba0d5305b58c19c10160b1b066d95cd63e860cc31ea351cd63d6a5b34bd9ac5bc4d0a15b358b5a8f602d66b0801052487ffc19020a810b408204418220a110b08878442d920be7040b82a5c132e165706ab87d5c2dae16010580825242e921df93a1a538d62de24990bb1ac330cde1217d2b31ac7a2c1b16178b04058782c16160b1b0fb58596c66ad423586ae8354c2eba0dbd22a282c8ae86b71e5063099a5417d243d506d687db43de608252c409a7547a3e45d50b99823f4122e67d53dea8579acfab0ce10bb685e5af7ab0b53117582ccc7ed60a2505368228c671543d58f799145495aa65d506708579cadaa259ab2ead29c42f2d45d58b2c8588c552a09a2b4eadb394b1020ac317b98585c101617f9069582c6c122e32210b3c55b562e621ff910928245c15865a092fa052b561aba0d530fff85b1410aa1e953eaa85f7416361f1b04058782c3cd616eb0f0d87e6c1ab616db04d18f47c96aa17d3121487ecc122e17ad0f1282c5cf4e217ed061a85834bb294b5586a987ccc2f260a250b0987c5afaab0b530512878943e2e0b1704ac8284cb8aa0ce10af38b06c9caa080b0f558336c832a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165b15b48fa64a57a33d91d38835bc970616af0bfc82714178a6ac30f8f85fbc2bc20a65296e8a16cd0116ac3860082714178a1f1f0bf78579414ca52dd06aa859445a421786aa61c30042c920b5d3f4182d5419aa0ad50b6a85af4132e0b97057b85a7c17be163f059f8277c17d2092536b6978f42c7609470afa827d418c20b0324fe85c543e2a09c505e28587c2dde704304379690c2f160b0b0b2d8268c10462cb32721829341a6233fea721c5b1c3d8e1fdb061d8789c3ece20b2ad21c26c43d621f110ba88bc44c0864c430b1c829942ff22672a621c2fec2ff61fdb049d87d1c3c4e177b0673900141a1970439d3891c0c3d6160438af29ce0c3d16178b040582c2c1636165b04d18208c19f217f90b9792e0efdba6dfcb9c1c354c13621eb10f888bc44b30617f90b979ae748dba695d040587e6cb00559839339833e414ca08230b978268c40526b9cbf41c2fa418020b5d29be97ff412320d19058c8205c142e084f0b278233c1b9e082f062082d3cdada5e3d0492858ec130e690324fe85c54138a0bc505c78263ca6061eb10ba891c0c2d1e15e50bbc85d142f2a1609135c51c0e1492294104689017467b226a1282e54c0e3d16178b040582c2c16360cdb0b2d8cf646942168f0af28b2cce0061744b481c59241aa62b4506b087fcc2c160d0b04058782c1616088b0f4587e6c1a9616db064d8ada47d3233d91f508ae5c2d1e082316599a00c2ea20d310b58858a43c520d912c01dfb7461516803847c826542df170038b2482714178a0b8f1b0c8263abffb78dd040885a5c1b2e0c570f2b8235c3dae092539fe83184a2f973fda4fe82714178a08970b8b9e7a4ebf96dfd86a98dfa43d1575fd85ae8229c12ce31df3a2882a4c62720952a4fec3574fefa0c9515b48792c12960d4b05a58a61410160a0b0f0582c2c1b961f9b0bcd8582c3e3609db19ec8f0e44dbe09a30bde8a2ec2dfa5ef10591593f62c920b5304f6857b412ae1ff7066785f7c3efe16ff2fe65fdf617d2537d21be82044102e0a9704cb87d5c2dae6b35042b9f3b41606659ca9bec30042ee21648a1bec30042c926fbd0f208250412220d11058885c4410520c57066b8275c124a617ca8bede7a4fb39617da3ae95d74c8ba1e17068b85fe4f4fa0bc3050e8359463217a7d85ae916b42c7608a704b38c77ce8a209532c3e87af42efa1f7d06e185ae4161a0a07059d82b1ab0fb0b5d05a985c4c18060c750599829343ece0c3b0f635bef61802164905ae9c6f415aa16d504cf878fc2e7e09df049291d74aeba645d0b97826c43d62086f0f8885d442ff22f11133992a042c521e9d109d5c6f616ba0b53295e82af43c66167f375ec24944c761e6704b387f6c2c7617db06939f54412ba161d151d54af6f17a0c4f05af82494d79a60752a5e91d741a5d54bd8bfc85ebcaeba645cbc5ec2494967958bda3ae95d74c8ba09b10f58963742da20cd1202e8cf645176080104d18ae5c18b60b810f0582b0441514b3d860082d74f47a1e19048c83464179e0b4f23ae95d74c8ba0c8f04d887ac42d1e1f110ba885fe4bc7a17790b4a87f9489b95e3d8b038781c3fb60c3b0f13835ec3ece6004bd1ec2d7416a665cd0b218790c12860d430f1e830cc18fe403d3ea88578410760c3b23ae95d74c8ba15fb0f0385abc3d6243dd06b7500f618026ddd0bc0824d4afba475d0b5755f762ca20b0d0fa395d74c8ba1fdb0f58835bc13f6160721eec5d442ff27741067c5b776aeba1eb10ba891d742d5e645d06b785fe464b625db0fed8581c7ab61695067c5fb761aba09a306118af629dbb0c01051082d04c2022f64a36ec5b6c13b61e0b05858582c16966c5ca96ec29943d721ffb040387f6c187617db04bd831ecfaa26f1ca26edf9744ce578dd849299732b1bb0cdb056d85b6c10160a0b0f0582b2c1b9609cb0b0587c6c67b267ccabaec7a2c97ca7364a3aedd5747d320cdb0b6d8276c10161e0b058587a2c2c160b4b36aec26c4d8ba1eb0baaedcd9413621eb134ae8cf6411865658b4aec7c6c19361e0b05858352c1a166c5cbf2ec587485d2095d1f48832e2ecbb74210fec825647109465d840087f6416425640b52ec336c2db6080b0f058372c2c161f1b19ec98b02d8bb0801052485a4419223c44b22ec7ac488bb0a4914a08234480ba33d91e1c941767a52214104e45017610020a490f8d8326c3c160b0b06a58342c1392214105c056e7619223a84b5cec26c43d62169106488e912c73b080124ce83572fb3b094726a8576763fda163504ae82fd46e320d26b2ced5544dada549d0b1d8251ce639499d8baa87d541a0208810b6e9a472fd3b17db051d834ec5c7e1fdb0b1d82cec3cce08e70653997a2d53b1fed0b1a830b2e53b0b530ef9827cc1665429d8f86932743e8e2ca919005327612ba21610f8655276147625290b1d82dec11ce58b11670522761b4a0b050f61820e460fa099abf8ec289477fd5f1da78e9cc72de3b1e2530c453c7616ba1fed0b1a857d479ca08750f5e85b3414fa0c2cb98ec300416ba0bf50efa878d4126a4e310f5e534762c927d51051d894a42c76169d0f4e9e6b2d23b0d532ef69087456d21e4b05a58202c16160b6b0fcd8276cc43a7ced0f6f85b0c165e17f90fd78330c13063160b10ec961415bd421dbef682034f9da0adf04129cfb41b06258505b585dac3ed60ceb18338202c14161e0b058582a2c3c961ecb064585b2c2d560d8b05358316c105609b1217687ac2e7db3e99066d8202c16d62584bef6d95b43dbd5ded84c187bcc99da736d04069f3b415be0cf505b585dac3ed60ceb18338202c14161e0b058582a2c3c961ecb064585b2c2d560d8b05358316c105609b10f588209485db58ed2bb65f3b6faa20a3b0b1d9b5b299db2b690f258202c16d60cf5251682b7ab1db0a4906a98a2242da2406d04e4821943e660ac3049499934a6da1fd8abb6c29243fb208390fdc87ce41ba21e4906c85cdb6f8da1edea9b6c2a54107217590bc28221413316d6d85bd8349c11ce40051670595b6f8da) (ReplayFast.packedGroup 6 0xc310fe88f5128de7089305625ebce18e20a710fc883144e5e70c01158d85922c5e7174d228650bce17f6160735d9573ce2d3a08a30f26533ce79e209c30f86553ce1ab21fd8b279c7954640248750438563ce58364bb2b479c253495d148f3ba289cc72e1e745731e35543ce3fda095d0f138249c1a4e1fdb061d858ec2fb609c70f9387f1c128e67ad2f8e52dce2f8e6a9cb9b9c31445e2153738fc1827d2c6e767ad11a550dce18020b5d0fb399b1418760919068c8781ce2f1457384639e5ce7a42095cacb9c59b4dada549d0b1d99eb4c2e7094720e9505ce2c9a0c4d06ba8328adce70b1b0fe5823acace7080106ae89b2410721fd90bee837042bfa0af4a939c5d34da996273852887f0a84e70a310bbc821c42d2a0c5113395d1ce2c92095d16599488a88e70bfd06515e1ce2c92095d17e48789c164e1fdb049d825ec17760c71053882f44491177b386a687ad42de967b38538831c43fa22f4aadd9de60418a56bb38b1c85de297676eb305a95cece1802164905a9824441a22082906148275c2f62096d0f5d82eec3fb6093b0bb382c9c485571b38b248d75c772e41b3860e8dd02fd6709f70ba685bdadd6735d718158ee5aed6708cd0fa687cfacd6709ef0fa6828daf5671f653ec456ace50b608a924b652ace568a6bd2b959decccd8d952b386ae87fcc1a16080b05858372c193608390fec85a644e7544b38fbd8b2cc16760ae71900522ce1b4a1f190b42542ce3eca0c5910fa89392fe671f9b062d8202c3c160b1b0be599cce7fb226dea399d3d4cdf257b33852a8c8041892349b0bb35ccce2c920b5305bd8349c5a8209ed0af6821729a670a31130a5d4ce18020bf50efa824d471dd793386ae8354c1ab6175b04058782c16360cdb062d95cd413456e338fc682d443f8215f4ab19c200418b20bd9176f8230467016a33860082d7417ea5b510efa588ce75ca3c6aa119c2154d5a57c33865b9d0cab867093105a05b0ce9ea66e52a619c217ce867549d20e9550ce144a1e25040f823bc3ec660330509825646fca0a44b019c3574e7a6388535e98372c1796080b050582c6c2d5617dd0b4c87c12d7a71fd90f2c95902e7a72b45053087fcce082080b055587c12dba7164905a9827b43bda095d0f138249c3fb60c3b0b1a87c9c118e3ae504865074e3fda095d0f138249c3fb60c3b04e387c9c3f8e5f1cbd69cf1cc553632b0b569d834c2c920b533269827b412ba1e27069387f6c2c7617db19375534e56d2755cb269d5274eec655510b1d8251c1b8e08272f8e5434e2c9647ccb069c2d7416a61e4304a1824ccd6a54f539d3889a84a2c6445d12ca51d4e6d323e9904619cfa2d6a7535325a9c58ec14766270a9a9c592416f60d2704ae85874c2021628a6a9c29c418e20c510fc8884028aa70c7106d082d02b2a7702906005a54e68de6a9d1ad08791aa2a716490f2e829a45ec97e5386938be02bca71f330f615b94ea0a62b4512c487fcc1816160b06858202c14161e0b058587a6c3f360d5b0bcd85b6c19363e9919ec8268c51766e233c29c354c104a42351e1f9e3e43d85505384c19be4c1b9e0d5f05ff93a4adf271ef3041295d74a2262b6904d887ac4b17a5d930fcd8316c10161e0b0ff985f2cc3255d9386ae8268c95f2388530c98372c3f96080b048582c6c17361f5b211a85f72c32708011f8088cfcbd270ac1059082e029d2750933d0985efc10fe1ef304c182094a226575d15b4962f48eba7ee32e548247c144a486d190085d9c11ce0ae70fed858ec1676087b0fbd8effaa1270b5d05a98210c3c860d430499835bc3de60983041295d74a2262b690f58962f48eba17513f7185abc3e3e17f905128579419f216070f038241c3fb60c3b0b1d821ec1af63bfea889c792c1a960b4b04058782c16160dcb0fcd8582c3e3609db2c095e84e80261e4b06a582d2c10161e0b05858372c3f36160b0f8d8276c104a098306ae8354c188658139f4c9c04c134548138b1d9dd8ae0270d5d14c28c1144dbd401395b4896242c920b530f798260c104a58bd2bae826c43e227ee32cf1827b42bda1ded058f83174144a09270693830ec2c7608c710c0824d41a1959e3bbb19a78ea93a163b38f1c251c1b8e0827045397c72fdc70d5d3b2e959a41b9617cb0fe58202c3c16090b05cd8316c3eb609a3211a92be42fb942e385ae8f39475ca1ebd0f3e836e2e9c725893b319f98c56d2516338715638e1a4e08e71900882cae1c70a490f588a50411a209c9202e885046dd63d28bbb1c239ce2c55763860082d743bea0bf5053a831d43c6a626905a054d8ecb3a549d190085d9c11ce1fdb0b1d8591c114e731cb2b1c57d42c8e09470fed858ec2ece716399009b5b2a2c72b4506858b5147d417e638f458e9c410160b1b1b755d98e1a9626a112f88dbaa8cc7164905a985fccc9fa5aa3069283294154a0a970f4b85ddc189e1e9f04cf8317c1abe0b5f046f8337c17d2092535e683554c7462b450ff98582c1a16080b0f0582c2c3f3616db064d8fa6467b234a10bd79b88ce34563a3a4fe85c543e2a51a30f4585e2c10160b0b058d8596c67b23a7125c185ebce34717f906975468e13621eb1238185ebc2ff20d2f35ce9a5748dba080b19ec87e6cdc455aa385ae9728c197a0abd04eb87c3c2cfe0be9375e5728e16ba0b532a6187cf4117a08430b218790c12860d430fab8335c121e095f051f82dfc2ffe1e3d0619831fc17d2092527118318496455b23840587fcc56894b238b248ad1414c20d610ff98582c1a16080b0f0582c2c3f3616db064d8fa6467b23d2906b798404dc4616af0bfc8c96c54a225dab711d600c1aa54e238b249f70cc4467d512311c5f6c14761fdb0b1d8789c16f62b40a911c8d043cb96223b61185fbc88460bc5295e5b08e878644230f589e08ce0860d6ea211c5c5493f978238ba88592493fa09c50b8a87c7c13623b010af287c442c761ef105bd8241c198e4edd067c85c342ff2161d0b57858a42d525b9ca1e1c2c0cbb397dc38f4585e2c10160b0b0f2582c6c19b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51db852a8faf2c3b73201047382b9c2c760b3b051d87decaa726874b36ddad6c107146db8fff9056c1aae080f052f879fc3bf21ef33e6d50b6e4a4a5f5abe6dc7ffc96b6082504069d7cc4a4a5f5b226dc57c417dd78db86e587f2c1016090b0fad8314c10a60a1304098822abeb74f1b37adc7f2c4e16090b05b18fd92ceb71f23040182be2f6b72e0b1f809ad6eab9a1fd8a5adc7ffc3f7e52730ba69cd3286b7729d06aa5f56e2c920b53394e8355412ca0d650b1482ccc173a08a306b4823cc15f227bd05a28cf6a82b717e93f4d9466cd336488b31798277c2cfe09f705a787e7c18fe17bf0bcf8315cc8b60855052a9d16c4696096d25d95d16eaa7208492b865916e3bf27f9b0ffc8201414de08af0f7982094ebe638a539e55fe6e97367d9aafcdce0ac16a56f9b8b2485d9c15ce1fdb059d8789c3ef61e5d20d9825729737639b39cdcc804edca08e6b1cdd54e412da722cbecddd66c4696320104b69ecd2eb3717f30f36963cacb37164906dd82dec5c95599ba70d8354ad3370a5705df85d348719519b85f385fdcc5e615f6bf4dc2034104a749ab74dc58ecfca54e9b86ae8354c15860d39053c82cac2e560a0b0f0585c6c15b6169b0bee88e5c2fa55c9ba4098ec02d937508b2a4e9ca2ae937409b040882f9c102e0a9704cb8595c3eae16d738f55426e3caa626b19005026e180216492b8d85dc4dc354f1b9b159202cbd55571b86008592412220d110414830a42fce16970f2b8335c13ae64f3248d87be43ff20805068b8785ccc56622b1f4c9d7cce795491b843887aec17761fdb049d85d9c164e66eab70dc77e494354e1b8ff98342c10160b0b06ad8326c18a626eb1c645286e2c920b5332f5827b42bda1ded066785f7c3efe1fd305199f7ac2cba1e27049387f6c187617db0b6385e9c118e0da727f5954e4a6d54feb85ae82a8c3ff2080525f5834342e1a0d7d0fe152fae18020aa30fc8836c482e60b40bef5c79549bd6536b3af5537aeabd675eb84b683172abd7674b0f13597ae8dd60d25042785a7c12be1f5f38f5d07acaa72096d2a4e507ae9dd67eeb8f2a8215412da442aa775d772cc4d632013375c25b4416546eba695833cc1b2a0a550f2a85fcc2be60bf33c758318499d60d7735f9533aec4d636011c528583c161e3200bc75c2d4ce6567b6b0bdb835dc11ee160f058782ccc2ece08e70fed858ec3d760a3b2a9c99ecaf6d7746b36d59d9ac189e75f326b554dae3c4e0b270fed824ec2fb60bbb2595535ae12da09f130b5858ec1b760c710538828c414a217af39e5834bac2d72181060f857c45c2a0cef26059202aecd70b5d233582af494d5466b85ae989ac640208bd2535d9ecc3d764c2d06dd589ae2ece0ae70fed82cec3d761f7b30c55d1ae1802164905ae82d4c19aa0ad50b6a8267c3c7e173f051e82ccc2ece1f67057387f6c18760b3b0fa38269c3d8e1f7b21d5858743f3a162906188313287570aa30686989cc12196dabbaf994aac2c920b533755954e4179e0c2f059982b9c16761f7b04b687fb4fd5772ab1dd057aae83960c52b755c5f6c14761fdb0b1d8789c16f6164904b687fb418ba72ab8b788dd02a557164905a985a943d4a0c4f066f87b84aa7217db041d87f6c18761e270afd8781c3d0e0a6704b687fb418ba089d2fa582d7414621779067c8580c3db216930b4482312965755f306005ccae119e0c5f05ef8d80411ce163b051d983e29a57712b04678317c17be0b7f067f825b4a93a7a2b39455c4aed796096d3f15835dccc557e2b860082d74d456562aa715c2c2c14462dd8ab15d68accc5725252315c7bccebe57a2b842a910aab45717b732e55a8ae15aa16d50f1f85cfc9f95622b866d85b6c10161e0b06e582dac3e3656731db8590ae8c461648a215c5924a93a44b31258954e418a26cc90b14580ae65422eb11c705ff2e12ca0cb8afe5c29c475527872a7e5dcdcc2c9244b32721858a418621e9d06265af2e3de675f333655cf2ee816480b04298314ce9160d5caee5c789c164e1fdb049d82eecf5e565cb8400829243ce2097106b882dc42c1e0b0f30e5c2d24b66141cb8bb182d8c4056270b0405820e43d362e6ab365d1d2c1aee0c4f04cf825b43fda095d0f1382c9c2e4e1fdb049d82cec2fb60bbb0523954e4fe966075053887894144a0a5106778307cab160d2ebfa5c7fe4be9717af0af89d02c19de480b209059d2e41025538a3a5c2d7416a6564b0f9e822f42c86094304b690d2e3fda095d0f138249c1a4e0b270fed830ec2c76093b0bed825ec118e0bbb2a9c824342e1a6875045a8314410aa72f306385592e18020b5d04b687fb412ba1e2704938349c164e1fdb061d858ec127617db04bd8581c2d0e0c87046387f1c1b4e0bbb37459062c3c320919068c82c642f6e0c2f32c5826542f2a08550ffc820142d1e0c8f3a059202c10a60c5305f18798c3e8a0d8505c78263cab172e0b361c5962ec3160b89213985a3ce816480b20909462e2be2098eb0c5cc7242c91418baa9c9a1d410aa37cab745c300416ba0cd50b6a87b54147a090d0686830b414a22eb0b945d54e4a51716491aeb99ecc772e161d0f5d87a7454a1748b860987f8c2fba208b39058202c11323ac8a445dacd42e9a0856a845c30042c920b5d05a985e24cf6637cb11a587aec13760bbb0fed830ec127617db0b9d825ec1b0e1f27046385b9c188e760b0b2e92fcc2d3a1e9d0f5e82ccc2c520b650628826243f120cf11e658355416822103060a5d82e2c920b53050e8587416661629040a826244a91720b840082c6c1936080b05858372c1a162370a605cb82c6c55740b9a448314c1ab61f5b04058242c16363038a405c20041ab61f5b37f98202c12166e7305c05bfce1aba0d5b0fad8202c12160b1b0fe5953cc2fb96bf3862f8e29297e7164905a9859742d3a1e9d0599858a418a2408126795d7ced3e645f2aaf9c31c443660a70a2f9c35741a1634491eec5a7ce1aba1ff304058356c445161f384008357411320c991ec05bbce3ff23f3305475dbce1762) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70a70fac824c43d421e053401973cc15e21f230599825443d7a0a1d26795bb9ef66a52e7041287bccd5ce476732b39bd6cad816ae7bc6d9b0e295cf0a9505618fe12a5cf0b5d041287bcce9ce09bd0f5e9ed9cc6cd74e784009239c430265670ba082e04dfe64120a473c354caece48493c6d87f64f1f60959058d9759c10162dd2abb3c8e9418b24767b9dd8787af6cf0c0110c09fc7418423ce5225987cfac6cf740b24249e36cd8d15d6786ae85f741636080b0f4d87b0acacf3b013f8e912cc13dd596786ae8354c174617a30fd18218c3da609d306e98343c105e0b3f0fae87d4c136e0bf904129919ad4cf0d5b05ad85d6c10160a0b0f0587fcc3c96099b06c5990b4d73a1ec2b233d619c3f265b2306ad5619eda4e77a6b433c2004136251c70f585419e1b160d4b06cd826c43d62642d362e87b0aef4f44a70ff79629cdb4e7fcd0fa6823342c760a7f04df828ec14f62cb33e7698622db4f5ea7064a878541a2a51810fc95169e100208390fec9869c1b161e0b0fb59afa2c34f080104d897a4c3d615ea7ab5387f2c12161f5b0fc955a9e100208390fec9729c17020b210f90822843d621e8b04058286c3e595ca7840082b0413620d8b0f0585d6c3f2544a7b11c97c9cb14f1ff304058356c3f2570a7860082d04430209090b5085d12be4f1f9306ad82d6c2eb61f5b04058282c3c16090b0f258266c1b161fcb15b4919743d621f4d0f615b49e144a1e25044f87fbc3f260d5b0fad8202c12161ff30fe59af4aa24f75f315a25849ecb3a55513a285f89e16926eb0af13c97ac1ab96e27ab10820029c4f1ff306858202c16160b6b0fcd8326c66ad6a2786a99d2d4984e080b0f45990b4f84f0b4b2a348330c63114c278f258336ccd8d542786858ae5c8d6a4e2abc13de9ec67bd582786b4858a2d04f4ab504d15209e1b3e40cd0bcf5409e14920d530b928eb12ff8f08a704b393742df8f0d5d0bee9a3d42bfa31a0b3e3c357419fa09fd2de3d984413456bc7b4cd822fa978f0bc106005cf1e108e0d271670879742c920b533e16881443ee63ae2aae3c356c3eb608db04058242c16161ff30fe59434aa38f16c131da5871e3c960d4b04058782c1b964ec78f8d9e3eaed8f2b69321655b1e805a0946b363c354cec6a642cbd63c278c2dc64ee8b563c7e6c2cb6080b058585e2cd73942c7860082d7419aa0ad50afa85b7ae98f0bf531bd877d2c98f17f906475131e18020b5d0b989ececb7f60d41048c82c642f6e084f04678373c105e1f810620858f4167a094f0412877e43fc26d47363a54d1e5536164917658ffcc10d20c70b6a3c2004132a1795042a87fe4100a168f06479401ca20e7447048a8fa6419b60adb0b6d87b6c6d32080b05058782c12160dcb055582cac2c1608ab0f8d858ac840e0c591f0582264674e5dccba23c3574b50e1f1906d29c61c8032478730238202c1b965786b023c35743e56368b147a85aac14160bcb2bc3cf82c2cb22bd8a3c3c35743eca0c591f058372c2f96080b0f05834ac1bb617eb24c38348c5dbe0a7904618d2a4191a17dd0489825ca930f1fff11945c61e1636089b064d8202c12160b0b06e582aac19560d0b1f05820e418b24206ad43c263c7a8a0af1224382e3c3eca0c59324382c6c10160dcb1f058226444f16487bc4390062890f160924035e21e3ffe1f65062c94c1cede61e9d0f2e891a4124e0b2705f8830ec12763a79065d82eec101617b10ef582d44101a0ccca983c35741a4668f305a78230ceec617dd0b1d829ec18920bf11d3c8202c2f6a0dcb274d8f82aa20f1f9b042d8316c10160a0b0f0587fcc3e560b1b0b5585f2c407242070fb2831647c1608990f8c8bbe2840f080105c78da2c900e1609340387c641b4a3e0b0b8282964c2416807935c8263a900f0c49133485d12a00f0aa33fe6858ec128e16a70fc182fd42c6a16c305a759fee14621779150a831c2b7f70a4936fd83324159208f705078343c104a1df932e55b7ee18020b5d26dd94bec19aa0ad50420967ee2dbe69fb8b2487f842bea3f190b238791c128e08050fed830ec2c76097b0bb3832ec1b760d2716708797411523d98a97dd21ec2d8a08552abd9beec53022c1b0b1d828ec128e4b7b2c7d5e3eef8d20d5cac7dc30042c920b531aeb8ee5c3d3a169d0599878742c52097b0fed822ec3d760a71063888a6cdc656b7b85128247a96f70c012fe594eecf0e5637b860082d7418ea7650aebdc7f6410721e5904ac9c102aaf70d9f0b5f822fc3de658f30630905ea92f70a250f0f83164f1b61fd8a0bdc77e4100275f30512878943c3e7b5b0f77599ee2c1627a12ccd5e9ee19267e9cad3dc31bc3e7e1ff92ced5c9eed992427b2d598592284f716490b14825ec3fb61e27294687972a8f71f9b062d8202c3c160b1b0be5880e290f7570d3fe6954e4c0f7163b37cd97e6c42166874b7ddd5c34cf594fbb86ae8354c2d860cc30fa1830e42fa617dd0b2c8c172e7774b533ae854eee2c3a1e0d0fc88cac48aa615f4b6ddcf5cc2fa54dbb86ae8354c174617a3059f826fc95764f3b063097b34100a3c790f5782094444a1ef305c982d6c141616ab20168ec043fde1f71245952aee2d8a08550efc952ec18c22c1b05128889416de361b2fcd552ee10021ef305c98356c3eb6080b048587fcc3f961e25051287fbccdb6089eb79dd46c414754f3b8efc97b34100a3c79271d87abaf6770d5d06a987ffce3b60da305d185e8c3da60ad70f6b8343c2e1e082f046f82cfc15fe17ff056e8334c2bfe17e9361d87be4100a3c790f57948ec9c7708010f798209417260d5b0fad8202c12161ff30fe589b62a47725250ff98202c1ab61ef305c95b0ee104a1df9321d950ee14aa61dab21dd776c3de60c5306ad85d6c3eb6080b0f058242c3fe60b9b062d87f2c11d6096d21ed89494a7b60a25364d829fc444a174d21d654f6e10020d4d34ed50f6eae1a55393d9a5776e3cda770d2c795376e3bca0be50b249be6cbf3679691d285676ea93a7ad2b4edcd4fcef660b80b8edc96248db5) (ReplayFast.packedGroup 6 0xbd30efb8347c2bde698106ad87d6c1016090b0ff987f2c9565692fb3c7930bc3bee0d7f045b820943de64e2f236782efa9c5f080d35e393104942a17f90b379773c568a1ff306858202c16161f9b064d8268c3e863220a617c29241aa66b4f0b928229412ee1e5f0f1b99b3c101a4827250a97b042ff21ef305d782094c39e50272ee78ad143e621ff306059175410160a0b3fc082cac13b22d00aee7dd73c3f3624493f995d73e13461f43191082c6ce416080b054887a2c1b9620a105585873e10d60a6b04058782c3fe60b1b0be58ad14407166cf8bcf91b3eeec67acf8b1d97d3ab59f088b0f458372c16d609b11a9f83642859f29053c6787fcc10160dcb05b5820e42dea0c9937e35e33e100245a705c085f2c10561e0b05858362c19d62914afa7c7fb48312210b04ae5dd3e10d6166b04058242c16360a5b200c5ad3e1aba0d5321278310ca49e5d4f39dd85cdaba9f7e4f30a75b53eaa9e2b4528899534aaa9f1ff30b058342c10161e0b058587e6c2db60c9b37115853e3de6512723995f93e2e2a1f1504e282f14949e7a4f2d519193ee9c66e52bd27c7bbc3c3e5c9b0f9f5293ed44e724fba5a8ad12a49f080121c782922849f0801052489624e71e438f04e282f14ef1e3d713bda9fe3c2c760a7b32b39a104123e44b3378e5fe3eeec673c728949282413dd778f8b1b92824146d678f8b2485f6c5eca25290fed829a48e81738f8400829249b1e438f8f38825c41ae20b713f135363e3de675f312929dad2cb1f2e7106709444c56d252b52bae91d74b1ba3e98b0c7c7bcc488d418fbfe6858ec14760a7b0f7d877ec2e0e0a8704c38251c1b8e0827045385a9c2cce09670efc9383c3c6e0dd7059b87f5c116e16b7298785cdcb322174d22599bc3c18c20825104b87bccccf65f5ab787dfc74de3a1637051b87b14961d470f8fad9202c12161fcb1b1552c3e3de6667b216d54c3efaa26e0f0406830042c926f9b04f885bc4bf360b410f13829d43fb6097b05a385b1c2c521ff50f4e878c418995e0f8f129ceeadc1f5f1d0f9b5383e3e9a08cd22079683c2f6e08cf24075683ef81e620f240782f7ca41f7d51045f5883e11ee7d510b7b5f03e858e08252a07822fcbe3a0bbeaa07d203c141e65caa207c213c2d3e0d9f337b85e7a901f67f7063090b1c9fee0dcf041295fdabfef1ee50b8e87ea29fef08253b7b95fde8c562b44b3fbd27dc192a1e15068a85c5456d251810f258352c10161e0b06e587c6c4b120d5d041c87f6418a608530fde827f42fb949f7bebb85b143d2a0a250f129f3dc1b9e098f217b82e3aedef087f0b5f99bdefaa25f1ca37bc300416ba0aa3066a82b54147a0d3d29b985b7a85ef1ef32c7b5f3de17121e89216385bc4c6ee1ef3247b9adec13de58f7baf99e36cd7a548f7860085924896674730b148789c124e1e9d0fed830ec11f608c706b4878c41a620b410be0895c492f60c6eb1bbc21fcbe3a16bebebbc30042c920b5d055190edc19aa0ad50b6a85af414820a3d069e85b7c13be42c704fa9390c896674730f1387e0c3fb617a7203b9e9de2d1272770b1485ca45e2172778b2482d4c15461e9d042683134104617510698859a410de16d90651835cc158a161f062c87f6467722edea03bc2714178a161f0b778592415460af10b44858a43d3a1de50426831341a6216d923798328a876f0c0105ae9435c3c320919068c82c641b9e0c41059e8253c169e4e4322599d1ccbc7a1e27049387f6c187616bb0bd385d9c100e08250b249e75cefae3e993c9b82e3cfe6e16290b549462c149252b335e99871c2f9609c90f0582e9414d60a950bb287d942d1e0d3132eb5fcde1492164906a982d4c3c520af10b9487ca4131e52b335e99871c2f9609c90f058239414d63701054a85f4c1b4a17b306479a8dc166579378b248354c16a6403704c7940dc2c521e290b9487ca4e86e1f45044982ccc2e6617d3251b8323cd46f0bc304dc528de14920da50f8c820e4530a17cb04e48782c3dca33bcba1bc5d94132a7fcb0647836943e320a95041c8a1a414d550378b04877942e8940378b2482bc4643216290ef2884e2efaf1649066d85b6cd4ba469704058782c131e0b8f06e58582c3e360af1190c99ccc2c5221390bf285a3acbaf1779294b9931af3af1ef33af99eb5c2d1274d7055185d14198a15e505f287794166216930651821d4113a1e4cbd6bc5924189274d70b04858a415e2098f37ad904841ab6080b058d98b02e9af0b8f3c6d91a5cd5ce6bd3064792e5c131e45170b475435e81ae73bb0b5f5035e852e65cd0f9f9390c896674730f138249c2e4e1fdb061d82cec11f6176704038369c2dce0a4736e89555c3c3e09c53b2b5555e978e0c0105a0824242d420ca12f2b8592415e24e570b14826545ca15e578f029376ce14d4e57b5f385922ecaf1e1f234b8fa64a8ae1ff329598202c3dde0dcb041c87f6418b21e5904ac831bcc3e645170f975515e1802164905a982f0416820ca10f509565c3e5e4b970637973cc2ff20b33050e82f0c1aca5441112c899cc3f32172906dc52e5e18b21fd906e585f2c10161e0b0615834ac14d60c3928595565e1aa60b53049c9b0e4c05617cb0f05829ac158617d30bd98339416660a95050e826941b4a22590f7751a5e19b616db04058782c1b96160b276354a5e1aa60da5257350a5ea92e160b0f0585b6c7d3208253af95525eddce7d510f9f978f459667473272187bcc104a1e27049382c9c2e4e1fdb061d824ec167608fb05fd85d9c197608c70b738341c148e78170f979a45c3c3e78db35e989f143dde0c6f228bc29942ff20af113395a45e1802164925e382d0412120ca12b0b82654e14e1e053b0bc2bc475d156178600835741aa60ca10f509505c18de740b11d2859642fba0b1b040587a6c1ab65e5306295505e16a615e52e798c3caf02f080106008592412726ae70b1c8787ce7ce0bc10b4482d04144216a105c08226410726f5b0f779af9e15e230811ff45cf9e154609950bca8301418020b5d05a982f041682))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161305df931042f961fcb0b6196c7cbb9e1e0b04858316c3eb66f9b2fcd8268c2f261e27049382c8c16861e630fed830ec11fa0bfb065d8201c2dce1e9304f885bc45b9e0d51102d7d40614920d530f84949fc14aa1e9505ca828943c4a76ff0f669d7442c760a3b04a38371c104e08a72f8ea30048bfe17250f9285d7c1a9216d3040f823bc2f3eca0129599af4cbb9e0dcb0be58202c3c161eab058d82e6c18b65e2704d182c8c2c260959052272806568a0d61053087fcc1816160b04058282c3c161f8b0555821ac13560d4b04789409cac3e5a40c600c35741aa61f4d27e099acc14fe179f352e8584ccffe2b450ff98302c1a16080b050582c2c1ab609ab05ed8326c2f260b630bb185f4c2fba0ce504ac8308c128a162d04b959ffe1aa652b335e99871c2f961fcb15b48782c12160a6b0fad85e4c16c617630be983394913a0a94a2ffd19fcf282089f06ad85d6c3eb6080b0f058242c3fe61e4b06c587f2c995176ff84008292412e20d7106648343c3cee167705a99d7442c760a3b04a38371c104e08a70b3397c7413ee1f4d3c99828b42c2617930f3182d8c9afe080b0fcd8268c10460b4337cd97e6c3c4e09270fed830ec168e16c70f7385b9c3fea2dcf059985a7460b608f2a6bfc7aac19b676711e20595fe2c6a6232a2bfc300416ba75d10b1d8251c114e6a3320e98227410ea36ef3ed688ea42ffa0b4104d08d6a28cff473315a29d2d4d8656a7f85a69ec7c568a4732a93fd09fc797a73baa13fc7dec16760ae719009ceea98ff705f06798365414aa1e55190085fcc2be617670fb38239c15ce1fdb061d858ec16761ebb043d8591c2f8e0aa7067d87a1c14ce0a3b06e38229c3ef647df249f82fe4119a1f4d365f90b1cd37e17b70b7b97c7413ed69bfb8df8373cc6ed71bfb43a8300416ba0aa3048c82c64109e08cf0417858f4167a094f05a7820943f0675f30efa8ad1410ea473f0b4987d14171d6cbf860082d7418c246f7359f82464163217b704278233c1b9e082f059e82d3c104a75f3239f82e3c2e8a0b090b4987d128e7f78db35e991d7c131d6b3fb10790cfcc67e7d5104df58cfea41e7d3ea19fdf5442d7d7d3fbea88367c104a0c013af982f0416820a2127ef87bbcdeb65640a49fd0d7cfc7e17b706eb9b37c46957e3f8efc85924947e1fd73d9d8253c3fc20a71063883124d47f17291b4d528fed0ea643f261f9f0fc116e683ebe1fdececcf5a08bf2c1f530fe136e7b3b33d6826fac87f16b73d9d99eb42d7d583faa9c9a0fe3c6e7d510b9b85d34104a75f3216d828dc44024fdf86008592419420aa13b0b51f7e1aba0d533f6f82e8c2f461ed304e98374c1a1e082f059f87d743ea60b9306ad8202c3fe61e4b28ef826dcf676575f04df5477e17f22b6915a29a99afdbf080105249537c3ce2097106b882dc419920ac90bdb823dc141e0b49375883184d9be0bf930af9883ad9bf0dd73d9d99eb42ded54dfbbaf8233c17be0d7f286f822dcf6766373045f5437e17f24f5f045f9a1d418c208253e7753d7efaa26874bbafc9624cebd575fb3d69cacacebf1df939af51d7e2c921fed1dd087a743be21628b9afd597cfcbe5d5f21afc2cdcf67646f6aeafda57c3fae7b3b04a790dcc2d1e2115041296ecca315695fb43a83184faa2415f30afc2094ed69415faa9c85cdafcbf084f0b4f878dcf676637306cf5597ea4be084f0b4f9a1d418c27d5106cf82094bcdd525fbecf83184e49e745f06709193c129e6874ba2fc300416ba0cd5056a8277ccac616df390f8a282e0bf0c0105ae9131c3e12596720c79767ce83e0919068c85edc109e08cf06e787f5c17f27d9f392798e7e169e5e3d34815f67ee9c66f92aecfc300416ba0cd5056a85b5411ee169f05ef858fc166e0bf9204f8277c9c862cb33bb19d1cc2c761e2704938251c3fb60c3b0bb38231c893e529f3b8f85b7aa53f521f331a9fad49c4e17512e778293456d208231833913ba893f0c6121638a284572e489f85a18208c121a58b104265027eef6a791f0b6f83184ad8e15f4bb8fc277ccac674e306309be4af63f542706ae56c7ebc4e1f9b042d8316c10160a0b0f0587fcc2d961eeb0be5820e4c58242190fa182662f23f74b5370f832547d320cdb04ed8202c16161e8b05a5990b2dc3f0d5335139f09c56d1561f84ac82c4c1489461f8b8a82714fbdd5a1f8f8a8325481de521eb90fc9cdc72ed521f864a8fa6419b616db04058782c2c1663eeba0fc35743bf25c6f063089624a7de1e3706eb822dc85de173739f787c547d325fe9066d8202c1b960b6b041c8d4fc3dea16f5043e9bf1ae7df0825295a54fbe104a7aeeb1f7c7a2c16d644eebef7c20041aba70433f5a998d489de0b6b0bb5833ac60ce080b050582c2c3d960b1b0b65820accdde175d0bde85f6416421758b377c3574408a28bebd77c2924e5de0cc905649972ae5df58ef3e77822fc85df570d3ea85f3be3de65e6eae77c792c1a96080b0f0582dac3e3632d8a277c7bd4d0ce16f4ac77c7bcceadd68ef86a995d749ea617d323ae9637281df0801052483524904e0d9f040697fa4859e5acf040587fcc8b4e78cf0be5820ac3c160b0b06c5833ac136216c10f7a5d5beccde47332f378367cfaa27ced051d85e7cbd82163b2ee79cf1c2ff20baeaf37c3574bfd24e273ca29202cc35d666f86ae828943c4a7eaf3e7691ccc103e08ef06cf94accbfd271aeae37da4bc2d8a08550512878944b1267af0f1b8375c116e0a370f799a604ebe679330f9b90b6ceec617370b1d8251cf86567af8f79820041492632f3ed7879c412e20d7105b883324c3957daf86ae9fabceec6163b04a39853c986608ef06cf83384bfd24e2738d7de5148e1e61af8bee99f1c10a57eaf85248354cc29e0b250b9287c941a9216d30bcf8207c11de543328578ad1414c20d610ff98582c10161e0b0fc582aac10d60d5b06a5823c4152a0853050996902a15f52b32ee79af4c1b9617cb0fe58202c3c16090b058d82e6c18b61f5b04d19789c10a667c7059158cbe1aa6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8e1ffb08368c161e1f5f067f82ffdc1c317ad4070b0386104a618ec070d056c1b6dff618bd6931fb7ec3fb6119f277d8614921ec90bab82b5cd669cf61aa9c9610412b9f76185ae82d4c3e7a164304a190d2c3d6dc7618fcc82ae30ec39b6106db7ed862e62c360ddb0c354c19ca35dacdb0c2d7416a60c63053187f3c1a7e0c3d049eab5841b7e1e8361b0c5eb4f67583619d6f94b83fac34b730b3f6f586f2e61fc6eeb0c7f6c2fb638eef6b0c7e0c17e9ad61860082a8dd2c20855052a824947502163b051d8251c2d4e1f8305fa877d4184238eef4b0ed9843caa9e6144b0f7985e2c316490bed828ec3fb6163b0f5d82dec18e26a3f05386f9862e521628ef30dc9d475799e618624821ec14f61fdb0b1d85f6ccb35b6618551afe842ca6fc6106248ff1c10f60a7b0b3d826543fb6163b049d836ec1a4e0d470f53879743f061df512a487e3450b617b0fe30ec18538c298614190671861546087b053d859ec3fb6163b049d836ec1a4e0d470f53879743f0690610efa6e187cf42080569506618612f60b7b0fed858ec2c8e43d0f830c7e0cea65b0618bed8f684a2a5906186008592414d217a119f487e342f61bfa18b248259c5476163b06938e6039f431fff0eff8355c101e08250f79bee83cf430c010b24833c42f823fd0fdd0c7ffc1b269f2104b7b8285e7420abf0bd6bfc83e7430c010fff82dd583421f4d0fdf858d413e2f5a10624821ec2cf61fdb049d85f6c1a8e2628fad0c30043ffe0bf16cd0a1684168209090b8f6168618b216131bf29eacbb34316490fff828ec2c760b7b0b78857c42c520bef0b049a9751182171ee0d0c7ffc156e080505578223418020b5d05a982a8ce4ea94a104f8b4a841892087b0b3d87f6c127617db05a385b1c2f4e0d4705a087fd414ea1fd17a5082933a5430c010b2485bc5d9421fdb045d82d442f621fd1043488d23d9430c010b2485f6c12f65730fa50c31343bea17732239652863ffe080d0666877ac17d6080b050587cac163616ab0fff87dc42be20bef06d287c648f0e5c74f050c7ffc1b5aff2106b682afbfe431fff5f609ecec156d9f218fff87fe42ff20ab7046687d34157e1fbf06b68300526420c49043d859ec3fb6093b0bed85cec3e4e0d477bc083004126a5c331a7864c873a421fdb0bed825ed064316490b78858a47b6a0c00ce90c592416ba0b530551822ec2c8e1f470553ad8842de209f11a37858d412a25763041d828ec1a763ce50afa830ec2c760b3b0fc18299c13ce0b7b04738329c18fa16293aa082c342c120a69048e836343d263cb2db10c300410ea0d090afa824d48881c6218afa8f39414ea178d16ed7688618020b5d25fc8313414060a7531bd87b643d7a0b411d7290bcc2f326474c110de47ce96a28a0de10cf8f42fa5dc21ab38a7087584217ad06cf6b0861aba0d536de082e8c2f4609d304df9476d3042e821046685d34136e91c1053f66086da722524f410c20053f820a250f128227c3fde179306ad87d6c1016090b0ff987f2ccdb5bfc186a58ada4a0cd9fc18bc98356c2eb61f5b04058782c12161ff30f258362c3f961fd9041ca6f04e4f609b6ede0c5eb58d819bc195b49869bd78308cd0ba685adc10fea58122156cf06a8f6a640e9e0ef7044a4a1ff306058fa84572e554f7ea06f7068d2e52b32b748268c95f2cd4106e587f2d2a82080b048582c6c17361f5b1a50908d3f3830d4d3d5a9ec7c4a4a56e904d19a09d3d824af90405b070419e991c1d0e094a2bc38358f350e0c2154e4f5c1c186e587ad4e0820838df60c3384119a4732cf60c20041aba09a3341382ef41446080b4aa0879ac10720dc1051a71b06117e16bf28edaeb075a82085505ca828943c4a1e1f0f77b5d04b1e61737352e9dacc3e9a74730f138249c3fb60c3b0bb385b9d1982161333ff633061aa60b5315a2832c43fe6080b04358356ca52e1f2f0ff68584c2f261e6305b189ac4db7588c186a9831643eca61cf77a08ad1411620cb106058dc04141617d305958d403de830d5329599871ccffe2b69040995a03ae83ab41353f8941cf63e17375da0ae904b4f5bb4186918268c3f369241062d6ad07168258f30b9b62d069ea6473336a783584568a5f010ff98302ce96afd4184058282c3d360d5b0bcd9e14b5a83607b3ae87350610721fd90f2c9c1036a8316250af2978932a830d5d06e58202c163625890bee7e50616ea8940dca0dd2d5b2832b453c8f665065302163b051da66039283163b3ece625061b261df958a0c96252281d14195a29db1b2283a9817320826ddbc820a7f284d908cca515de41840685b0c3d5e08056720c8d2c530232010b1d95c34128e58faf320d476df881a6419c2087d0c19865f40fd20fde041801ba4186a99a3cc3f361613040585e4c19b60b630be983394c8d1924184058782c1a560b1b0be5b9603f8838d810406bb1058b0208b6f620dd7442c760a3b053d8251c114e84410f1b9be6cb1f608552538611061802c58137cd97e6c3c4e09270fed830ec12f60bfb05a385b1c197608072f079ceecfe3a1ff5051b82154172a16375dc0830ddaf02f7818afa829d47f01d781860082d741a6a0b350f5e82d041262269addc0c30042c920bb9062c878e5fb023e0b0b8c87c64106e0ab9065c8eb943f82172906a87f6061b96bd818405830ac1a560b1b066d93eeb9b030d050502636072b0264d30f9b6d606a93a163b30b965606b2e6c580f2c0d58ccf1f5a5818f2a9af938b03570d3fe6929c42c7608554cc0c251c583658fad4c0c5cc414920d537a80833b43dda1df7047f82b4d7d021f4d2cf182efb7d031ecd06ae82d74a3b675d139dd858ec10aa0b950512878941476094706e38209c114e0d1f0af797c74177e4c4162408ad141ac21ff306858202c16161e6b0b758326c3e8617dd061a9be6cbf3608fd0b068249c3d7a1f11061d834d4100e42e305fa71206a5666bd306e58202c16360b9b05169d744e776163b042a87a54172a0a250f12828ec128e0dc704138229c2cce0d1f0af797c74d7a6) (ReplayFast.packedGroup 6 0x7b3b06eb742c612da4c7ec858c7bcdfe6280b14e98afcc30163bd310b7b7fcc77a6216bedf98ef4c41b3e082523999dacc3e9a44b33bb1952742c76170704c3accc43c3e46976d98857c43ddddb3186a9975eccffe0813050985f4c2e869540d998c30042c9215f105e085bc43c0a16290ef29c29b7a6308cd66e8774c66ae2add0ce98c7ffc11da0a570f2b85fdc119e0c5f0aef82f7c3cfe0b7f067fa58c5fc6208bedc98c260db26308254c98e250498fde9318400835747e021fd9064c82264b4a1d13186e585f2c10161e0b0fd5829ac6365fe3184c18c7addc629e3185f4931fbdc6308250f7982fa48ce2f940fb18d5274faa1b63185e182433ac63f941263f658c616ea0be94ea8822dc17f208cd5d18c25b59ba1da31b5639b88c97061eb1236e826c31463675b05ae7c8c62c920b7b4918748c6e6667762c918c349ce6662b40d118c260c949dc231e418af0c55862167ede18c5d343e9a0dbf56b0836db586387610466836fc1b26c431062492dcc3fb617db34a9710c61546087b0b3d87f6c127617db06a387a9de0c1c8318efcb80c50ec2173140189198c8c9de03184c19d2d5b2828760c018e0f441b7dffd1860082d7419aa0ad50bef878fc13be65630b6f7df461492abd104e475f462c9216e904f4858a34fa30d5306d282a542dca30a8dde8c300417ea1df506108c1bb57a31e91357872f46cb1e4e27230f7cf46180209a10bd08313327a30af30b7987c54192a68eec1e8c7ffc1b460bff0effb55459f22167ed6e8c3384df25cdd18f66ad7441b06df60dae8c592416a6bcd1069282a943d4a0d770fc78317c1abe0b5f046f820cc2c661ef30f41a6b45dda216c5042a87894144a0cef060fafb04126ed6d153a87bb47eda2a2d10fcf85eb48719f6d1fd6885eb518a1d6d1ba5a89495d5a2b3c10b038ec642f5dfad1eaa887e7c3fdae150cd68c318525a1ead1d9e085ebc14620cf90bbc8208c10b25bc6c968c20942f5a7ceed168ea5445f021e27223a8349b79a3ed514ba89476c1b06a4d106aea2345a9a209dd7ea87534788a2178f0ba7acb8349a3df515ba8aa54511a2c4510bc785d3c1a9e1ef30bd69833311a30d5d05eea0d4361a3080106ae8206418320a190bc785d3c2fae0825377977d461aba09dd0507931fc3de6f750c7a8c7fcd7f81f7518412a70836ea35f0941b075d463fdab8e0cba8c3184145a9b50d3a8fe705a781c751bca08356cd4ce080b0f258ada336a3c4510f6785f3c3de61e830bd6949cc1a9e1fed54a8857cc17e6fe50c1a8d3b857aa1fd51bb70af5463d064c7eeea8dbcecaa719d5186c1bed83daa308430b078273c12be0b7f0bffbc543aaa38221132c82c6c3e360c9b04058782c16161e8b06a58342d12a1a951840687fb5fb21895194509db1be2a31e830bd6b038522a3415b0f5b78547fca21fe906278593d88a1fe518400835750ca29a51040c830642f1e1f8f0ba787b3c2f9e51db0f4185eb418c24c4cc328c24fc3d0617ad04129b98334a3a25128ed834941aee0c5f06af8237c3d0617ad6070a314344a30c617a28834941aee0c5f06af8237c3d0617ad4388a314682b60936fa28c592416a60b33057382cec3ef67eaae228c7a0dfec1845185ae82d4c2c86094306998f1ac3e8e4c2d06636214618020b412595829d45e320dbaf028c5f6c3c760d3b0fed824ec167616470be382f1c194e4f1ce7c8c2d7416a60cbd055e8368c18c616630b6b82c3c3f9e1f5f069f833fc17fe839106df9aa742f8e1fc70fed830ec2fb60c7b3ea89a54c189183918f41b8383fb23098306008592416a6df617548823b42bda1ded04ab82fdc3e9e0ccf042f8777c2fbe177f0fbf82bfc2dfe17c9052e8789c124e0d270fed830ec2c7617db0b6387c9c197608c704a3827c416829a91065f82d75b52217311738879bc1262269b0f5e87cd41a1a090d06e182543b523c361065b66a46faa26dd2f548c30042c92bf110f208250412220d11058885c44105217e7060b85a5c1b2e1e57046b8335c3dae09d76a4887e5c2c6a2310ea48f924586c21de6f248c2d745ce20d1717c09390c59c21e270493858ec3fb60c3b04538581c118e170d0686835f43d7a1f2305268340cd005bf11c188834941aee1f8f062787a7c133e0c5f06af82d7c11be0cdf4d88bec44173d871197389be4bf623db1161b0824dbb62317ad607066c4612ba1e2704938349c3fb60c3b0b1d85f6c138e1f270fe38251ccded8311860082d75dbc283e16c88bc44416aa0cd5056a823dc149e169f05ef858fc167e16df32b187f84ee3e0b36ec88c2d7416a60c630b31836fd7ac26a9cf888f38454222811106e7820bdec21a111861f824fdec218111a63fa7845ec22ee110b5f67846137eee11be7682095cfc1ce118ff4b40443c9df61186008592416ba0aa34408824641a3217b704278593c119e1f810b1e82cf4129e163504ae8b3842de21e270493858ec3fb60c3b06e38209c2d4e097b04638369c2d9a0c2d0b14b20443fae1fe134fd976743f061e9d04928294c15c63a351a05836348755c811b1cf9f67b1023b8e1700882b7da0237ced5ac08b383c0234c7f7ff0abf857fc21736fff0c367d7fc378dd3e76820943de6b140d7f0eef842d8a0a256bf0a5f84117dd7e1d3f0a5f86f9dae7e18f79be5034fc316f70f0f87bccd4fe8b40ddf0dceec2dee08bf04ae8b3843c4e163b0fed825ecd0ea15f1063087bbc178a4732c1f0c2d7416a6164304a19c3cc3d7dede1860082d7416a60b754f7087cf4117a08430f218250c1a86160f04e78257c147e0b7f0bffbdd845ce20d6f17c0990ac3c4e1fdb0b0385b1c13e20b4104989a00c3f420a4ccf70c20041abaa2e10ff48206418320a190b0c82edc2f1e0a4f0ba787b3c2f9e1fcf048087c0419bab2e10bd687bcc104a3732d970c5b14e19a1ef30bd69513345c30d5d647082d543eee164f054f8577c187e093f069f8237571c20d37627085b143de617ad373071387f1c27acf16707e38618c2639cdc70ddd8d9ec2163b3c3982154be9d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1704ee64c7ffdf742b8c9055b87fe4100a096f055789764ee9e40190fcd8202c19b6a7d1226d6e3263ffe473328b19b53c12de17f90557623272e920c016be8825ec16f61fdb0b1d8591c1476cd48ffa4c21b4ab8e2d093af98314c10a647cd0ff18304c1b96080b104565d271a928349062487ffdd29216490fff857c413e216f105f7bb2843fb616471a37828ec2c760b7b0b1485825f4918349843d859ec3fb6093b0bed8351c1802cd498b1abde031a931fff54a4ae52410f60a7b0fed858ec2fb684497a2482adb72931fff0624bd125d2938961055b6a5263ffe44dae4a4cd82410da1e4b04058356c18a608530ff18304c77e58149842a831543bf2da490bed87f6c3d7609830fffb59243c4a0beeeb24c7ffccf660ab752248ada4144afa498b8f8584d2491da498fff828943c4a171f05f78260c2c268c495a24a4926d4ba67ff15a287fcc1016086b0f4d8356c2f26176305b194a5c3d858c49da24bd12748922b68da24c7ffc156e163504f8a214348931e4b30108352b08930dbb05bd830049aa61648cc24f212580921e9f5024721263f1e1f4f5dc485fcdb712d231062ab250340938f896024f0e25bf120c556dc4aee23bf13ef895dc467e2617d273baf7c4d93f4fb3a163b691863e262c920a2905f4b1e242fe60925374d9f6738f131ef304c1a0223f7131ef340c46ee263de6fd88edc4c592416a6612704f6825743c4e0d270fed858ec2fb61f2704a3923cb87130cf30bf9bf62613068188dec4c2d7416a61fff0b218250c12660d33041e878f413feb98916a0825ec3fb61f471e357e6263fda83e0dcc4c2a8d08a20a550492aa627e462642b0b1d8251c2d4ef060e8c4c5f6c455e0c49583087955e2c181898b2482d4de51209ed0af6877b43fee0ccf0befa6a243c4e09270693aaa243fb60c3b0b1d87c9c118e094732bf66a2618ba0955042e6aa263c4e1fdb0bed9f543e5138c8905aa833dc2c9e0a9f0f4f8577c187e093f76f8b12242fd21df9069b82095cae18c89c04487fa43f6e1f8f0527bb7c59be2c489aa4e9dd8ca6c6163b04a38371c104e0b5d0ff6858d483a6fff10afa8ee8414fa6a9d0b5685b3301139d317b8483494192e0b77042785a7ddbe20be96c987dc27d6120997057b8267d7612ffd12163825546e327332dd84c2fa43fc2082572787ac26104a9309056b85c3c105e08df4ef8ab7c32613164905a9b3fc4154a16a50f5282a5c1aee177706278357c1066163305f4877e5a81209376b04830043fda16354d88829543caa09f1588482fd42bea0a75702882d0362130c010b238351c3fb6093b0bed8581c2cf60b410624826841742090905f885de4183e85a10bd77582618c27d510bed820ec3c761fdb061d824ec2f8e1e270fd387a1c14ce0bc705ae87fb42c6a9b11062e82954113a16cd061685a242be20cef0ef19a975b6621fdd060f85a4c1189d4098ff0a90243caa50f2d204e102414aa50f2c204c30042c6ad00905fa857d413e2dd610f5d821ec1892e0511d5e740262c8e09470fed858ec2fb60dbb25957ffc616ba0aa31e7282fd43d7a20cb0fc173fc63bf20b5d0551b0fc4102e17b7043b8373c2c7a0b3d0b1ab4fc557e2095545f89cccb57e30aa33bb1a2fc62c7609470b53bb583a7e31fe10febb93c416d2b1f0e1f8f77c4a6fa0be92cf16f7c76ae2efb0eef8d4df53be30be923387b7c617d2f630d6f8e64c59be309553999858ec147671e2eaf8c7fb42c6a0d0d0fa38231c198e1fdb061d858ec138e1f270f238209c9e3a0bf4f8f8c7f6c3e8db1f186008592505e21e4104a0824442e220be95d78831848e661f4d062bb9bc4640220b30493830ec118e86f0f378c5d9c3fb61f474378c7fb42c6a0d0cdd78f0bc4b1c6163b04a38371c104e08a7697893c74bb39d2f1990085d9c3fb61f4732bf70bc7eae20c56c178c300416bad4f146788335415aa0be925279dc7b19e30be9233f831848e65d4f18fa682fa5c9e3d8f104ef9638d09e3163b7c78c251c2d4e46f6ec78ea3c4169ee8f1a68ea64c351e30c010b2482d7416a6549d3bb1858ec128e0dc7041385a9c10ce8d710f0c834643f02163d059e912cddae216350ff6a75c410ea16cd061685bc42be21de30b1482fcc3d660ab30f4e9d1cc853a0927061d832ec100e08c704a88f1ac15720b8d04cab05c33ae30aa329b97b5c62d120aa30b1abb5831ae37d514c987d5c63e9a4a4edab8c59543caa08555838795c63ffe0b5506cb87ddc19ee164f0f4f8777c3fbe0a3f069f82fa5e2e3d1712248a66c3a2e3c87106d6bb9c414aaddb0e0b8c592414ba1e270fed825ec11f65826f738f61c5ece2300b3ea8915fbece3a95139dd9d7443dbe085505ca878942c7616c3051d87bec128e08a705979f5442c920b5d37cd97e6df4821e27049382cd4c6f60d350fed830ec3f321df50f5e825ec17f60b470b638201c17fa1ff56bc0821343c721e9d5f30832e3b0e31f4d268e9ff356b021edee438fbec43caa085540386c1c7ff62081704cbb7d84119a17974038c5db4e775ffb1e858820041aba1fe965587bec7cf621fe9040b821dc2c9e9ab1263fa5ec62eda094ef3d8e2ec417ce09976fb0823343e9a1797042b85db4b1c64d1d34f162ec610020d5d435882d543eaa08d5067ba66c42eda8db176d882bbbbb6379895cd88c803db63c5b10512ba6c4143d8db18f12a96c41b2a15f33cc4bd2c4faa1a5b1a5169ecd38b6373bb19009476d736308e71aa49f5433363726937307a6c614920d53170a8584c1ab60b5b0bad8202c14161e0b0f258286c19b616ab05358ada41a5a1f2d06d482724174a0a95067287e142fa60b630fb8822130d630c010b2485dc5d562d0b0cd58c2334c31deab184008357595630819060c828642c320a4f048087c0419bafcb0e158cad15d26182b18412bf2c66e660a250f129c3341b1e2e0b0f47732c6104a20e338667d2c616a617db051d87f6c2c76178704738c80455f9f8b1efb09222c119a7e9b0af37a2c79162739b364d722c62e9a1edf284d9b26b6163) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010f79bf2641b020a4f4db4928b43c9dfc9986ae8354d51320ddd0f6982b5c1a1e0b3f0fae87d4d36d209bf428c826dc17f2082504c1ba2643e9abb89053f7a2677fd2c750d44cc357521321edd0b1fa6da48ce216bec84cf4c653832bb194b8cb1c65ee320adf0f6f952743bf28f192a9c834db1e3308cd728c7dc6736d209835ff4b8aa32e3308010b40a6da42f2dc719fd8c8260dd631fb1985fcb0c637633080104c0a6da42dedeb19dff4b3ea41a6e0adf0ba6877e498d9d31985ba928b509e273c6d18ceffa531d1c319dff487d35ca32791f1b7582c6c3e360c9b04058782c16161e8b06a58342ced8de51986aeaffa411ba639cc28cd9eb46a9273c6dc8cc7fa4102e17b704278593c1b9e082f4db48253c3bf20983608c87f843fadc119dff4ad7a30233bb8905a77f86616baa2190ff48205c2f6e084f0b278373c105e163d059ea6da4129e1df90551affa4130673c70b1d829ec128e16a70fc182fd42c6a0b4f4ae487f5ca68e0c48d10cef064149ecf68c10cc354d7fd253acde0ceb0659ed29c1985aaa6da42dbdac19dff482dd5a0324a1505aa8265c11ee169f0b1f82cfc10deffd1640c827e43e9a1ef33b31bfda390330c0105ae8335415aac018e80cf80642d3ecf68f00cf3da4167e8018e00ccfc64166d8019dff4b7fa3ffd3080d4c246ffa62e9e9d30eff4c35754fd21edd06e7858fc17fecf69361685afdd7821df95d1869fa616ba0b535fb4acfa4197a0abd06318298c2cc616d7058787f3df6d1b3e9860082d7575d21fe9048c83464102e17b70b2782cf43fae0bf97d7482dd52bd209835af4e5725f7120b4ecaf4f47a4160685e974749198b0bd37fcd0fa6afe842c760b4f053d8251c2cce7473062488e851dd1d1e98b24a5724169e7fcd2f1e8b2cc2c760a7b062485bc42c5217e5043485de31dd30b5304a98794c3bea3feb0f5682ccc13261eb35aa07eba736d2094edd74c300416bab0e905aa8335415aa16d504cb823dc149e0b3705fcae3a42dbe08cd75b48277c9c862cb33a398789c124e1fdb061d85d9c118ebd6955b485cbc1b060ce149e8b54a371d30b757fe8a63a63e9ae8e9cae48cf6416361f1b68748326b61d3400967b4743a610161e0b058587a2c1a960d0b68a07fda656d2a230dfb4ebda43fd20a4f0fe79b1b35ed38f69363a73da613067b34c7b4c2d7416a60cbd055e8318c14c616630b6b82c3df6d30d3f061e824f584619b6985baa55a3d6d30bf96aa86ada616a6d369045182ccc143ab630e9b4c5924149a084d0698962c42c521e5106866f5a6192a2b690f258352c10161e0b0fcd87c6c4cb2489f04d1655a610020d5d0fff8364c3de61e83693487fa410320c19050c858643fce0c1705db87edc2f1e1f8f052785d3c3e9e0acf0f678273c2f9e1fcf048087c0419ba0be9633485f5c17f208cd6694b32c38cd317310efcb69a41b5a82b0ed34ec9a42e9a0d4f2a4e954e4a136b0d129456c9a79a5282b0e934c35741aa61fff4e98ba1a41b460ba30bd187b4c1ba60ad70f6b8343c2e1e082f059f82bfc3eba1f530aff82fa5b0d209b727709ecebb0d30bf90466a8ca3d0d325894fd4bfea520d216577db0bdea4196d90698fffb3ea41aaef7a961b082adbff531fff042fb3ea414bd9fa98fff82fdc101ecfa9f15482fa56f51f7a985fcb5aa36f539ba90f4b85ddc189e099f066f825b50752093705fcaf4c337531df9060085925e75217717ed47cea62d2ea3a90bd69056d53521de6d1d4c23343bce83a98bd69056bfb53aaa960d4ab6a411ee169f4b546b6a78b52084f04afae8c4119a174d0f1b85e7dc352415ae2d4e5aa42f6e160f78d4a26a41baead2954d4c209419c276b4c4d4fd4a482b5f1a984669facc1baeb0b170d4c36b4a876d750e0d4c205c132e1f576fb0be2c4911608cd06d6952742bce55392a1db8703ad5308cd6e9865aa7f55217ad20adb42c5ba621eb6fd54c233412daeaa90bd6a4543d553bf61263f6aaa62dae0b0f0fafb8384119a17ad407064aa614aac230f154c5bdc2f2e1ebf0f7b8253c2dbe0dbf05cf87e5c1b3e0be97b9485cc417f2df296c548215571520dad56a0831857e61b8a98412af7c3b15308254358836b501520a250f12bfca5b7821e1f0f7787d3418c2c0a9a34bb6cc301538f293d9a7fca62d8a0a2553f077ca614aa08254358836b4a3b68f298630a42c3ee5317370efcbeca43caa08256858836b5baa2bac0fd94f2ca4640208e70b1d828ecaa72a580e594ecca5a1620dad21ed6cca62d8ad0b106d69dc35b841a329fa9482e4c1ab6175b192a8202c3c160b6147a86b4a61b5a80b0e694c7b341b5ab5d0fa94c36b59ba1b529dec4831fbaa53554f1450b68c416361f1b04058782c3d160d4b36ae664a616f608470473b5f4486b5892985bab84a50252d1298fffa67243f7de1298406b6f25fc52812985f4b58c3fc531fff47e48215418aa1e9505caa5724156ee5c90fff828943c4a171f05f78584d5f921ebb04dd836ec3fb60c3b0b1d827ec17f6160705a385b1c3e4e080704a387fd4e98ef82904b787d9418b2c8290ff98302ca566fd8104058282c17b2170b04d582a64dc4e16e0fc14c2d7414628a316d1087af42cfac620e414c200418021fff05dc831643c72fd8105ec85c643e320a99055782e0419720a2123426bf263ffe229b272063f263ffe85c96ae4bef24e4ea0c010638829c43fa239e8fde4c7ffc100a4e40ede4c5f6c14761fdb0b1d87aec10f60b7b71e482554e66685c8f1e4f58c5eb9208550b2487ffc144a171f46e482adc14e217291534637263e9a8b40fae4c7ffd4b92d5c9855ba57263e9ab940f2e4f2525fe91a5c98624ae185e2c185c98fff82da5eae21de9055b66726101a814968e46a7261b3a1de506b485d141a6216d8e8e4c260d119216550f2a82655b9920d1564a4bbb259f42b8c8f764c20043ffe0ab70ffc820159f42096f0557897648ea640190fcd8216c18b6080b05058782c3e5616ab0f8585f2c2be20bef0f8c82f6418b209211b4585b843e82) (ReplayFast.packedGroup 6 0x1f4d0b24affa5d7f23201057382cec130608250fbd9c3341b9617cb04058782c15161e4b066d8362c18b62b69410c8330cafe2f7d10b548f8fbd7f3bfe97ccc85b143c4a0a250f478363c13060bd906e582f2c10160a0b066da03e576c24468f6fcf22e43eeec5f97ccc85b1532829f795ff48364c1306f170e2fceffa42fe609830412a9605a2e29f78f4fcc35dc3f1e1e9f73bc627e63ffe0be7054b8355dffd2085705f4a7be41306df610fa6a96053ef19ef9d77c8260dbec1aef9842b87d3532829f78fb7cc7ffc3df216550f2a82155b5f2081105f382a5c94e20d56ed7cd4df43ffef0f9467c8305c3f1e0acf5ff48364c104a09833866b12241b960d4f040585b0c111e0cc30bfc95fc4151d8cf98fffb93e416aed4f98b2f87f7d6ef1e4f986008592591f209110b888365dabe20c57518c9cecc3bcdc8f9f3bc87a7c94e1f0f9840087ffc3d0209810bf3835dd7262080ec07cc354d7fd216ab056daf0833ef317d7069b8579c1bae09b70b5bb9de36ef308250f798260d5ab1e77986008592416a6d9790af6877b42f920cbf5cbcab4e43c4e0927069382c9c3fb60c3b0b1d824ec2fb616c7065d829ec1776f9790406a8c64196e17e952bc8215414e2229b0be082d434af30c010624bcf447f01f979d02485efb72f3aa89569c765e62c920b53545c83294154a1ea505e4820cc2c660b9f60dcad9e43f3ea04963c485fcdecf216c504e282f14183e7c7106777d9e6124ac7d8db3cc20343e9a09370bf487f85cf7216c5042a82954144a1e25060f833bc13061e8905aea91e42f5e33192699828c43e461ebb06dd82eec3fb6163b049d827ec2c0e1f2704a382c9c3d7a1e5d069ab188348f30bb9062cadee41a5e0b5d403c858ec14761f3b0efd8251c114e7f013a6387f4414ea0861040182b6300f30dbb0693831c445361e5d04ae87e342fb61fcd11bc857d36f73bfe90f8cbf60417b1e7b9ee5c8300416bab4b972dc858ec15760dbb060382e9c14e20c710fe8a56e416820b510bed834ec3fb60b3b0b7d8591c194e15f15adc834d475ca0bf50f3e82ae36b730aa30be1b1d832b7317c10600796e618020a3b053d8251c114e74c706248eaf43d761fdb05a385b1c2f4e1ff570dc9654c7f01e1b985ae82a8c88e5c1b98f798364c13060be9745c82035463209370ff0af2e410aa0a550512bf2e42f5e3319051887aec1b760bbb0fed858ec127617db04fd8581c168e16c70f938251c164e1ff50f2eb5e058c41fcb9dff4b32e37973ecb96e5cc20142d860d2ef65ceffa5e972ccb9d320af6043f35f4b98bd7ad2e61802331933fd87aec1b761fdb0b1d85f6c14f60c4905d08fe03d173bb890fcf6a2e63de6c8b985f4ac2e49a3ab930d85ceffa41b26098367d4782e618020b5d0fff8335415aa16d504cf85f7c107e08410520834f42dbe0be97e9ca8c6413beffd13bb1831842c761dfb04c38251df1e209f50bf982494160644b33a399390c3c4e1fdb0bd3901dd1d31fd39859b967ec3fc21e551f8c7b4e66402570cd69cc592416a609ed0af6a6a236a730b5d05a98790c1a860d6f269987adb0a730c0105ae87ffc3c320d19050b821dc189e0ccf0b6782f3c185e1f810b1ea04e536d297b0c09cea8e410aa0c55052a824942c929b6904a7a046546321fd70ff08b06cbf361e27059387f6c1276097b05dd831c418623e3ed51cfe0e43f2a1e5504aa85fcc17e632010bb3a6da43fb6094f045d87aec3ff609a70efc85924154681190406a8c642f861fd7055c87f8414e2172905a87e0e61b269b6904a7b00e50232080d518c87f5c2fd2ba990402859243fc2dfd91b65700e63df20bf95d4c85fa43faddfd98b248372418621e9d0f2e8249c164e0c3b049d832ec17760b510bd871f6618c20c010b2487ffd13b20911068885c4410520c1706cb82d5c2fe693d98ff082fa43bcea319062b9638c9c86163b04538c77cff8e0b5d05a9a676573b21ebd0671878d412fa0b330586bc7c42ecdb9d985a982dcd93b199d985ae831d418060a4ce4ecc35cc2c9989d985a987ffd03b217f30ef9827cc2cbeb9b10599607678db2ded90fc7970b3bdb3eed90f4fa7e23ddb35c2d3ea887f8417d217db049b87f6d46321e2717c087e7b8db31fff5ff482b3c2cbe1fdf416c8fa6419b616db04058782c1b96160b0f8dad6642e3e33d93c7d60b663ffebfe961ac9f5443fc2b59905818cf642fb6083b051d834ec67be7827055b85c7c1636171b0f8d8226c3fb60c3b0b1d82cec17c6080b05058782c121617870f33833ec2bf61e070f638589c14ce09e705bd8239c194e0dcb043587d2c13560d4b0b6d832ac12a6d7d115b4a1a65ad320bef04b794a5c155e17f90b24bb9642c5217e506989f56b86b31fff5eaca35643f7dbd598fffa8c64156e1fe156aceffa4111a8928c6acc7ffd7fd20b7568949f5443fc215e1041d828ec3c760d3b055b830ec2c76093b059d833ec2bf61e87053382dec11ce1f070653b5f4514b2729d3a28824954331ee5985248592416ba0d535ff4837243c5209c9047287fc46e0217d30bd997fdc2f3a09930ba8831d418061e4cc52ce76642c6a16f10b2487ffd7fd216297c2c821d418ea15f105f787814d4badb310b8f87794592a0b9d0b04835a41a6215f10b6c87814a06df85985248592416ba1fff5ff49f5443fc215e10bed820ec14761e3b055b87f6c1876163b049d8591c19f615fb0f438299c16f61f0704fa858a5afa216a94ecc857c42d120bef0f02a9124d4badb3104e48ada42e3e0ba50ef2940dc118a0859040185b643fb2a9c905dcb44c42f661692ceccc7ffd7fd20a250f1285c7d81520beedaccdf54573320a3b06ca87e543caa163b4c947e6661b26ba98dcccc2d4cfaa270b10bed828ec67be1fdb0b1d8224c3cce08e72dc082ccb433317db051d834ec67be1fdb0b1d82cec3cce08e70653917a31d337a770b247da661a9625f11e1c75a6618b21f650522837659b020a94c34cc2d74f58e0b52dd4cff86418c2b919594c82a7c2d3e9b6923388367b6533))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef706c1b6c9482b60bf905eb65e963ffec3a57dd28368d454a15fefdd2c7ffdd74a1eff0fefb5693d74be6a50bb6a6da42d7e0dbf04c1b1d13a74b0b5d6552af694117ac3a58421828fc2ffed5a4ded2e7694199e82a4ced2f3695db4b164f0417af2939b4b95a5067b8783c2e1ed5a58efcbec932b4b1fff44d287bfc2bfe1fdf041fafa94156ec2a50fffb6a143fc20abec4d2fba95bd4aa1a5069f834dc17f2f4a4d0d2e8a941b460bff06dbafa9617f2fb24ef52c365d3d4b098362a27ba96180296a504a08365d8a8a0d8368e287e5b2d4ba6a57352c34fd4549a6a585aea8a94197a0da305ff877e5b64a0d8368e2836fb954b1fff040882f9c102e0d570fab85b5d454b1df97a5270a963bf2e724c152c7dfc3bf29ca4de52c77e41b9e8538ce52c7ffc12ae1ff704bf85bfde94bd8a50b2b82fdc3e9e1ddf0bef85dfc15fedb2506c1a3313b14b08014452836043d9e17cf7d92622961abaff2506ee8237c167ec0a54db4826fb814b0b7514f5bf493fe4b0801779285a042eaefb24f792c35754e4a1edd06af858fc17d29b69686285afbce4b0d836d9269c961002bb2504c0bec961306db24dd92c260d7c49db25ec12a2094a6fa1fff6e9287e3c149e1f4f05678273c3f9e9b690f2785db5fa4bcf0505f493473ba4b0b5d05a987ffd424a173d0f9e8590c12860933069987d5c2c1e09ff0f5bb24958e8a1ebf06d68233417d2cdd0e492c2dd5718a0c7f0bb687bcd784a17f35fa2684963ffede2506ab8203d7c4b08255c1277897cc4a165705fb85f7c2dfe962506d6b1d1416eaacc4cb12e6da5cef1e625dd12835dc11ee0b0f4db4b7e13744be4256e12a6da416ba0b530f79abd159e8a0cbd06318598c3c660db75c62859fd018abc258412a8f13b84b0a9704cb85b5dbec215e70fa68233410ae179776f8bffa3c84b0dad7c1285b5c2edac744fc12e6da5e049b8258f79b4f13b04b0c010b248590418520c1753a2620963de6b024f812c59b59e89b02585a9b80941266ffc4f012fff143e9e17df4db4ab313ff8b08250fffadf150f8a0a4f05678273d36d2d1c50f276df163ffe099706ab87d5d36d2d1c54b8c61f17778a08f769e26ef163ffecbc549e2b4f142cda080ee5e2f4f142c1e9b6948e2a4f13a78b0d9351e264f161b26bb1951e2c7ffd738a0b55067b87a7c3bbe1fdf051f834fdf38a17e942e282dd489226e610ba687b7cfdd6e8b0c2e2f471415bdf9c5c262834db738b9b6944e287ffc107e1e3f4a6285b7b138bb1c50fbfab313638b537d70e2747162eda91c58ff0b3c13c38b1fff5ff4bfb15c5520abeff62c2d7416a61fff4d628590c3c86094306a1834cc13fe176d05f4beb143fc27d51546287adbf58bb5296342bbd1531099ac5e16282d7416a6096d57a2b3c1418c616630ff09f545b18a0db6e162c7ffc3bfe165f04c1835b59e0a0c6161ac6b3162dfef4c5065f63317ab0a0cbefa62c595c17ee085f70626531616aa0b97057b85cfd7f0984c5dff48364dcae1b8c58fa6b5e13b18b17db0feda8c65fac1a8c58bed87f6d46321f471e35831fba18b176d268eb3c13c18b1fff0ffbb561412fd80c58bf982db5da09bf459e35be62454521f46f7a2c20152509af45f05cb9de39e8b1fff055f85b7c3d7e0cbf0f7b836fda689a745866bb15138e8b93450b6f87afc173e0cbf04a785e5da68a0bf90b9b85fa56a8a4c7ee9a2ed515b2f19345a0adb751518a215e748a8832dd6a8a9e30eea2c2fe4119adf615ff483384b43ecbd0faa2e6da41b3db545cdb485afd7fd21f6d0f79b3ea38a8b0c010b2487ffc3c8209410408824441a220b110b88820a42fce169705ab8235c3dae09d76f22a6da42cda1f96ef22c77e5608a9b690fcbb841418c2d2450bf9ac915ecf216c505e2827142e2e08970ff09d7f43bce163b0fa68349c11ce20b3062b6c91618aa93d8e922c7bcc104aff855ff485cc563e22b690f258352d4892f69914c28202c3c161717068b85c641b96160b0f8d87f65856261c7042c8785c112e17f9053285794197237610bbc6c11736d21f976782831857fd208252399bfe163fc21de6dfc2c59b5c171df858b7b859b59e0a0be93107828ec2c7608e7769c75e162c92bfe90f79b6e143f92090f0f7b85db5ad09db8585a9a7615670a0933066b87afc16dae584d9c2e4e15fd0a1f96c9c2e0e142dfe0cbf05b6b9de3070b1f6d4542aa2e5a30a0dbecec2effa59b0a0cbf67d473617fd0a95850fbf85bfdab0b176d73bc6561612dae58585aea2a15a30a083d0f1e82fa5930aa3196342b7c15f109c985dff4831843fc2791f0f5b746177fd2a8b96782831843fc2791f06db7fa162c92bfe906148335c13ae176d5a82831843fc2791f0ef375a179e0a0c613c8f87f8417adc685fd42a8c643d6dfa85f3bcb3c141b7dda858fff827fc3bfe097f5a8282afb150b1fff0b2f82d7c19bee9f8c942c5925050a306506e48a9a3050b0c01114d87aec13761fdb061d825ec2d8e080738d9836543f2a32150f5c82d0410a2595312a47e217a312e8850402a62162d8616aef442c364c1306d0850b1da0215f9720d6ee842c2a8c14f609470b53afc141891808586dd82dec4779bf058fc1aef43be0b08550f4a8260df972b538e782c2d7416a61fff5a828368c18c60a630b31878cc2dae09d7058787c3c3f9e1f5f069f82ffc187a093d0effa341417f20be95ff4a8c642cfe9d05495482a8d53119d058bf9bb417e462163b04139aa731a0b0db70bf4a6d836a0b1fff6c8283494192e169705bb85e3c153ece05052f764161aba1fff70828377417ba0ad70f6b85c3c11bece050aff784161aba1fff7b0287b7413ba1757046b8783c1abe1eff6702c7bcc17d2b930fb02c7bcdedf21df90600859243ffecc050b208204412220d110b88820a42fce0c1706cb82d5c17d2d5f1062ba8c643bce1fb1327987aec17761fdb049d85d9c164e5f9ae602c7ffd13f2e40504078303c159ed4f8f202d4df410020d5d7ff4ba7e417d2edf9040c830642c320bb706a7b39053ef2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc170fdb85e3c159e09cf0fe7a8a9394cb0a490fffbf1942ce20cc90bf385edc101e160f0587a8a93f8cb1fff743283494192e169705bb8213c153e169f042f8297c12be1f5f7aa282dd43de60983041285db417d2e8f0f432f4e941b5af065040bbb693e0cb0c010b24a01942c820c2906cb8335d3d4980658fffa5e9419ee0c0f0f0785c3c2eda) (ReplayFast.packedGroup 0 0xfffb29943fd2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b74 : f 74 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 109, 113, 121, 149, 153, 168, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 149 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h149 : (2 ^ 149 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h87, h109, h113, h121, h149, h153, h168, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 149/2=74 by decide, show 149%2=1 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b74 : CertH5.Sinz.extAssign p w 74 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (74 : Nat) = CertH5.slot 9 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (9, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 9 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b60 b74 b76 b84 b96 b103 b104 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x36e0d6e82b7405b839bb066e026e8237401b83ebb83d701d7436ba0b5c035d8757035740aba095c015de1e5c0e5d032e869702976025c1c5d062e811702177002e0fce83e740f38373b05ce01ce876741b380b3be099c019d0f4e83a701a761a9c0a9d014e872703277024e044e802743e381e3b038e0d8e82c7406383a3bc1a380a3a091d008e0f0ec1c380c3a0a1d010e0e0ee041c081d000e87fb03fb607ec1bed05f680fb077b7e0dec05ed00f683bb01bb61aec0aed0176873b033b70276007687db41ed80edb0db605b680db43ad81adbc0ad812da016d07360336c34d814da026d0e360636e046c086d003687eb06eb60bac03ad0ed6836b016b7c1358035a1ead07560356c3558155a02ad0e560656e04ac08ad005687cb03cb6072c1b2d059680cb074b7834b014b4125a012c1e2d838b018b4345a0a2c022dc3858185a042d04160016c3f981f9a07cc1bcdfc1798079a1dcd06e602e6c1398039a1ecd07660366e1acc0acd0ffe873303ff60ccc00cd0fa683d301d3786d302d34069a1d4c0d4d815302534029a1e4c0e4dc0c98349a0a4d01260e26c1898089a084d00260fc6f83e301e34371a0b8c038d8763036340b1a098c018dc3d181d1a068d0d460546c0518391a0c8d02460446f00460f8683c340e18361b05860186874341a180a1b8243004343c1a0e0c060d828300834381a0c0c040df8203000340ffa1ff40ff581fd06ff437ea0bf403f5c3be81bea05f500fa05fec3de81dea06f50d7a01fef0e7a027a823d401e83eeb07ba03ba877f436e816eb80dd075d41aea05740975805d037f43cea0e740675f0d3a053a809d438e818eb023a043a87ed41f680f6b86ed02ed4076a1db40db5816d017f4136a01b41eb5e0eb406b5055a827f007f602b41cb5065a812d022d7005a0f9a83cd40e68166b019a0e9a824d004d7f878d07bf41c6a1a340a35808d070d4186a04340835c1df80dfa1afd001a07eac0fa837aa0bd501ea0eeaf06ea02ea8275403a815fb0f6a076a81b5435a839ab833500bf439fa08d40cfd803507d541eaa07541b55f05aa01aa875541aa80aab04aa00aa879541ca80cab86950295404aa1c540c558115021541f2a07941b95e0b9403950eca83650165609940195074a81a506a57054a014a872541928092b044a004a87c541e2809fbf058a068a814541228022b0f0a070a818541428042b8705023f4082a0814001587f901f9417ca0de405e5e09e401e50f7281b902b9602e41ce506728139003970fb207b281d9436c816cb01b20eb2835940ac812cbe01641e65033286990299602641c65063281190219700320fd283e940f48374b05d201d2876941b480b4bc01f8034a1ea507520352c3548154a02a50e520652e04a41f7d0452802907c960f2407250d920592fe03241d2506928149024960f7c01250f1281df0389705120112870940848104b00120fe283f140f88378bc178836fa03c50ee206e2c0b88138a01c50f620762e06c41ac50162873102df60cc404c50462803107d17c1e880e8a1b4505a201a2c3a881a8a054504a200a2e1e4406450d228291009161c44037d06228111021178011075f41afa057c1f8583e101e14370a0b840385c1b080b0a098500c20f42c1d080d0a1a840a85f80a1025f402fa1c841e7d839f03214090a08840085c3e080e0a1b0505820e82c1a080a0a090500820f02f07020302828140408380b06020402800143ff01ff381fe06fe417f203f81df9837e017e413f201f81ef9f077c037c86be415f005f30e7c067c813e411f001f387de03de40ef21b780b7980de019f43af20d780579e1a7c097900bc879e039e606781a79053c809e071e7063c023c821e400f03f7303dc0ddc82ee00ee7fc3b701b7205b904dc00dcc3d701d7206b90d5c055ce02b81cb9065c812e022e600b81f39079c81ce06ce782ce00ce43a720d380539824e004e43c720e380639c3470147202390e1c061cc0870107200390fec07ecf81f606f6417b203d81dd983760176413b201d81ed9c0db035b20ad9016c0e6cc19b009b208d9006c0facf07ac03ac829f436b016b30eac06ac8156412b002b38796039640cb21a580a59809f071f418fa02581c59f83160116410b200581f9983e606e6408fa0b980399c3b301b32059904cc00ccc3d301d320699043e0d4cf054c014c8726419300933003e044c802643e301e3381c606c6416321fbc0fbd80c6074641a3205180919f008c0f0c838640430383303de0dde82ef40778183387fa03fa437d20be803e9877a037a40bd209e801e9e1ee80ee9037486ba02ba602e81ce90674813a076f707b40db482da406d03ad306b402b4825a005a7f0f340734819a434d014d301340e34831a408d01b7b821a001a43f520fa807a986ea02ea40b7a03a809bde0da801bd02d4826a006a61ea80ea9035486aa02aa701540e54832a40950115300540f9487af40e503653e0b2803290e94834a014a6092801290f14838a028a701140614810a4105000530fe407e481f2437901793c07903b920dc902e404e4c03903d920ec903640d64e0ebc0ac9016487320332604c808c900640fa4fc0e9036920b4901a406a4c0a90129201490f240724e06480a49012487120312604480849002481af07e2783e201e2437120b8803898762036240b1209880189c3d101d12068905440144c39101912048904440044f87c203c240e121b080b0980c2074241a1205080909c02103c120e0903040504c041038120c0902040404f00040ff883fc40fe037e30d5e05f8877c41578057b872f017c4197a04bc1ef181bc06bc415e005e3fc39e019e204f1045e0478c01e03ee207710db805b8e03701d7106b8815c025c601701e710738819c069c7829c071c418e204700871801c07ec40f621bb00bb1c07601b6205b104d800d8c01783d620eb103580558f80ac072c4196204b008b1802c07cc41e6207301b31c06600a6209310f9e0f18c1e781c62073d03180d18f05180118870c4186008630d9e059e800c43fa01fa381f406f4417a203d01dd183740174413a201d01ed1f83b401b4435a20ad002d187340334409a208d000d1c3ea01ea207510da805a8c06a03aa20d5102a804a8f00a80f28839440ca034a3052801288714408a010a3801403e44067a07901b91874f0264403221e900e91f03480d4882a441a780a7b049e0148804f4192009238224002443e220f10071186c402c4406221d100d11e051009110088878f078460e3c063d0d1e828f03847011e0e08870f400203fc307f003f086f802f87f01f00ef0837840bc013c300f00770830f40dc035c387d8010f4107a1b600b6180d8075841ac205600961e01601e610730800f069861fdc0a61013087180318707ee023087e840f40374305d00ed0836840b401343e01a01ea1075081a806a8607dc0aa1015087280328702500450802843e401e4303900dee82f7416400643c3a401a42052104900090c3c401c42062105100110e1c200c2102108208000861fc00fc103e00de0fc1780078203dd0ee006e0c0b80138201c10f600760e06c01ac1056080b0073060cc004c10460803007d0783d001d0436820b4003418750035040a8209401e41c1c800c821a4105200120c38801882044104200020f87e00777437020ddc05dd8277007743b0205800981c03001d021a8105400f6ec1db839020c8102400f80f03800d8082c0406003a03068002808240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92704738ee027b9309d914804b72672121e329ae4c35042d6a1f749ce4c59ec12f60ddb041d85f1c1b8e28b09b64cf32444822561041d8371c104e30c89e64c59ec12f60ddb041d85f1c1b8e30c986a68333241931ecd122485f1c5d02224093a4c222c5f113b498f5e85d4a56930ad306918ef047a933aa10f194b5261116179a9aa4c26f412b9254986008958410761fdb06a085e4418e20cbb0f5d8376c147617670b938a582789308710638828c467e1244992b087b345093083b04134c12610620d409024c7f6c1a813f898b8c87b625f13092b0f6c4de2610020921059085ae257131e210f5c4ce26185208551b70859ea5b130d630f194d626180217891e448376c19760c71043885e441462083106148350412f62289841d87f6a791330890bc44b2262dd60b8b0f9587b627113088b0495833626113167b047d830a42d3a0a310fd449c263fda0b289d84c2e2413721eb90654837427a1331f105694b42611161f0a9a84c78cc182608f29c84c222c2eb52909856985e6c10b6088b0f4585d6c12b61e33060982d4a6413095d062182b4a78130d730f194b0263c660b8b056d4902616ca0d2304ae836e43d5609ab044582a2c2cb6171b1b384afc63d7a095c99f8c2144185123f1844587aaa7be30b230fc68268a6be3088b0f458596c3e36367098f8c7c2c2d16088b0f458596c11b620f09d78c9dc415a60acb0b658222c1716175b05ad883c271e30b890b34831a4119120f185a985d4c1826377184d9878ca4ee3095d05658f4c412ba16cb05c587af416b6175292b8c25743e160d8b044582e2c2cb60c9b1b38c5d4c3d7a0ddc9d38c258c3c652a718f4587c6a64e30d5d1b9087c8c72612c7186ae82ed41b420a0305c64a1c61aba1e7d1ed8481c618020d5d06ea827541a820abd06da836843ffa0cf49ed8c35f43ce52db186ae8228c171a09030f3c4a6c618020ca305c682fcc3d420b2d0bda49ac617860a99059c4aac61002168b05958f2c6644217809658c35641a8934b18b268c2c249630b1b06ee4e2c6130630b09458c3534119930b190608fb0447822f318f2585d2c11160b8b058d85d6c14b62e209e98c377411160b1a9a98cfa4412b5253184898377272630e0305f94a4c63d160d4a9898c222c2cb521318b2d8f8c61116086a9718c35741c0608030b464e8c62da616a31f904c8c62f861e729118c7a2c78630b2b0b6c4b0c63d763711051d85fb4506317270f2e4c0c677a21fed0f2e8349c2fb627d18bbd82ca277a30c010bc48c74411c216e106a087f6c62a2083b04bd830a263a3178912688c1042cba0989049385c9c1bb60a3b0b3d87aec185216a905d8493462f1216d311a8830a42cf60d7b06ed878ec124e0ae715a8c79742fda369091a8c5e24175209a905d8826242d762951841d821ea62a316d304ed87f6c1bb6083b04938239c65c225609928c357417fa0dfd05f94b1463e4208709a28c5b4c2cf60d7b06ed878ec2f0e09270573821543cba165d0bf68d782672317890bd48978410aa17ed0523879743c761f2698c8c5a743f5121918461837727d231e8b042d4ba465d020c289b48c2a742d6526918bc485b4c12f6084705938239c4ac20c290b2e85ea43d3a08551048c59cc2d653f118423821525e233611042a4dc462f1216d3065d87aec1bb60a3b0b3d85d9c2e4e0c290b5987a742cb9311186ba884462db216eb05c587caa6c2316e50b594984618020d5d04aa82d542dbe1fed1608c797457420c0c9208c5e242da626e10f2e859742fda25e10614859ec1af60ddb0f1d85e1c15ce08551af0c37cc2d6525e18bc485b4c3d3a17a90b59821542ece36e186ed85e1a4dc320e10bc44eb8610760b269570cb3842f1132e18b2e85fb479c31e9d0b594b3862d76097b059387ec418520ba90b2e48386124e17270f938376c14761e3b0b3d87aec148e0c290fd8836a410a9256185938239c52c334010f2e4c5861aba0ca706b382af46cc31f5305fe8334a74c308071530c376c140d32618bc485aec12f636010fd84d18610020b890bc08232412420a6905584fe8610020b890ff08204411613ba196c0878ca5743222106634ce862eb6088b049582b625b430b890569878cc2eb60adb044582e2c2d360bcb04e189a862d2208c89d50c7c6c55431e8b046d4ca862f4a0bed0594831744442177a9250c7e546802085d1850c5d9c41430ddb04934fc863f6608229790c5f6c3f8d3721854e87c8c17193b218f5985aca5643088b1990c24ac2db1232184ae82b4c18863ec09a90c257415a60c4310604a4861aba1fbd0b3e8334a7c430b650f5c4b8865b022c209b10c20043f4231809d10c2ae42db12a218bed8301a64430b990b6c488862fb60d269e10c5f6c110d2c2184ae82b4c40420a431de087d0c3c65202184ae82b4c13460c4313e0c202c3c653bc184ae82b4c1486214091e0c2004171224c10bc0823443f420ab11a20879a411913ec184ae82b4c3e16168b06c58222c3d160b8b0bcd8236c193635409260c2e242cc238411a20823224183095d056987b2c1b960bcb044587a2c1716179b0f8d82b6c6a832d810f198202c3e8609a310a0c788c1bb93e418b4e830a25c8316b10fa087b624c83165d0f2e8a9062d3a32418ff6830a24483178905b487da418513441853482b44156138418f3487c442d6130418bdd821ec1bb6083b0bb382c9c770334010b2e4ae0617120ad306a482d243c652d818ff98348c1345258184f68797273031661066a82dd2630316610bc04860611160a1a9f40c27442f012e8186ed859ea6d030ddd0bc08326c17160d8a9940c239c680228809e40c30043fb6087b06a085fc4131128818b5d825ec164e3f018638821c42f12165d0f2e82ea412520c289180c376c13b53d018f6287a0c3db13501865285d1412293901843d8362252030d790b5c4c40616ca0d2305dc4f80612f608711b00c28c418512601861485f441a812a0185bc858e26403096d0fcf835fc11fe3401980085b4a48030b070643837e41609300187058342c2d65) (ReplayFast.packedGroup 6 0x87b041d8211c77ca08550bd48939277cb172504d289a943d1d23e5856982b14114a175305a9824541ac60b730f19487962d3a24e512b285e3c158a38691572c23c41be222e584278c094162621310bc2493962f1216d30f5487b94131217bb043d8376c10761767059385acc1bda0c5c9eb2cc09416263cb90b2d4959618020d5d16c085d0c2d3a33a50f478269410aa17870fc38376c2fb609db069d82fec2d8e08a7060385f641a720899064c83504157a09f10f188b1c2674b0b89056985b0c3c66175b056d8222c17160aab05e58232415220aa50b1c49a961712179b0fcd8222c15161ecb0b558232415222a009c52c7df41bb928a584008596c12b60d5b044587a2c13162a249d92c20042f36085b052d8222c3d160b8b0f8587b2c19d6174b1612484963c663e259d50837725c4b1e2105584d89656d20ab09312c5e6c47e209b89512c7c2c3d960d4b05758b0962f02362115b48e0961aea092105584c096118a0b1305a94ff1610e20a791be2ca984197527c593a282e4415762a210b9c48f1618020871065d8376c13b608fb06a0827c43f5121c586358b2e415160c8b1afc49b16195a0cb69d62c597410aa1f270f1d8291a798b0c47051d87aea698b0d5d057a8c3143f7a0abc9862c35743eea17fd057a4bd161ab617529ba2c25f43f85274585c8831c2768b17bb043d8c1041bb6083b0bb38fae26a8b16d306c485eec10f60ddb041d85d9c108e34e912b0499162f1209db0fed8376c10760cbb04bd831c43f220c289c22c8e1415a528458bc485b4c3fb637c9041d8227412f608e712b089da4185123858b6c824ac2e563a8504458262c16ca175b06ad8ff227d0b09b30ba94ba1612c20c61170c8fc12750b092b0b958222c131608ab0f5582c6c1ab609d90f5c85d4c57e23bc09f82c200412c22db89b82c30dc15f21e8e9d82c2d4c2cb6088b06d5821ac2df20d849a82c5f9c15f20d169c82c200412ba0a550b2a8237c16c233b89b02c257415a60ba30bd187c7c18161e830f62859941b32095310988bae2600b08ab0f558f7227ff30b89056983094181609149dfcc5e243fb6083b04bd8239c63720c289afcc20042f420a610bc04a7e675b23ed898fcc5eec10f60a7b06ed820ec3c7608a70bb382c9c16ce32389e7cc200417121f0b0f658e3e644b21780947cc25747db21ed904d185b646ef30dbd13bcc33f41bb93b7984b2878ca56f309830f3a4cde62c9a08de91bcc7b2c1b96088b0f45824ac3e363ed90f6c4c5e656421f0a90bcc588c1bb93e79867e8268a5cf3095d0f858362c11160b8b04958326c3db20dbd06ee4d1e61b160b8b064d8864250f3095d0f258222c118624b097dccb9042f0137b98f0c822445f321ed895dcc5a9c157933b984c18593442221e7496dcc31842f0135b9840087c2c7e720c210bc04c6e62da637c91f5cca2644ac12eb984ae82b4c2f46086306c24aae613b632b986ed88ae62f760d889e5ccf8c41b092cb98435831ac11160a8b049585c6c7db216d89f9cc36ac10d616f904c249ce62f6e0cf90bb74ace67fb20800999cc5e242da617bb18208376c2cf61767144c830a262731789101c830a42cf60ddb0bdd8c0e274730b210bc04a8e613262cb0991cc357414da1e5d0b2e8a06448730d8305c182af2507316e3055e4c0e63cda0d88901cc5eb47d313fd98f858a1a42f0137d98f658372c11161e8b049585a2c5bb13dd98b958b7662db235d98400825742f32322119d48377243b30cc306ee4fb6612ba1f0310cc4db66171626d9864d8377275b30b8b064d4ab6615a60b1b0f8d8222c3d16179b046d8b6045c5128d9991087b6441b31e190bc04fd6612ba3a5905ba835d4137a265895acc21542f0e0c4706ed828ec5bd21ebb06384e566166a178094acc2a2c2c361fcc90acc26f411fa0ddc972ccc2c478b23a58932cc34d41bb93a5984ae8320c2e060ddc912cc7d4411913c59858d87c6c1936088b0f4582e2c3c960dcb06c588f025f330b2b149885ac24f3316d90f198e4241255339986ae85b4c2d2609931accc5acc157a08e7041d8329a63333e1912b04866615060ddc9f4cc2fb45d33366912b04da662ece16b2934cc362459323c210fdd4ca663d56175b1880878ca59330c0106ae85fa418320b04944cc20746d213099856987fcc4f813f198bad8236c11161e8b04958aac43c321ed8918cc222c2db53d1984f6820325a3309350bc04d46671521eba928cc5a8c198e17a711f44c46665021f751f0cc20ec1a8d2e199e84888a26c330ddb065d8e8662c620870950cc59b43eea0b471e0cc28ec18f60d889a0cc249c15ce381995a885972503316d306698234c10e616f30b594dfa61116175b17144efa63f5a2be986c48a544650123e98411820327bd32a6906a04b7a61802178904ed859ec53d30d4106c8830a243d30c0105ed8221c1a820dc105824eba61bc60dc30f394cba62f12097b057d8c644185134e9840e8215419ca16b29474c5b4c16520a5d04328da425ed31699051a85f024ed3081d0b594eda63fda256095b4c85a4171133698bc485d9c15ce0ddb0f1d85eec1af60c2918b4c37c42d1121698f34829a411912e698b4e859726cd3083b1c80499a62f760ddb05434a9a62f1209db0fed8376c10760cbb1f00491a62fda16b29c34cc1041311286984008257415a61eab058d837747782164315c4836e267533f890bc048ea62f121fdb1be4820ec2d3a097b12b082fb4185121a9859085b627d530bad0bea87dd26d5321810b2d49aa6135a0cb50b968309c144e0ddb0bed8249c3ece3b809c54c28ec2e4d28a98ff68b0c261530c010bb38239c1bb6083b065d87f6c18e233298bc883502465309ed1d144f4a63cba30a10b594d4a62cba0c9d06144e4a61bb617669494c2b4c1156175b04ec8b8a62d861e329b14c78cc158616d49d14c2eb43daa36c89914c2cac3db1222984008257415a617810621895c270531ec30f264a0a613660ad29814c2004464217809fe4cddc42ea52fc984fc879126f9309db0fed8376c1076)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xded14184d80e12ba0ad306e582f2c3d160b8b0f8d82b6c68073a7106ee4900e12ba175305a982d8c18260ddc9ffec5b4c108e08e7139e8215277fb16b30f728215267fb333d056948ff617660ad29efec2d4c6a6209a29afec25cc2d6525fd8b6985e1c148e0ddb0f1d85d9c3e4e36fd8b59837b43cb93afd8bc48d14418520ae519c88eb1259fb357d06004d3f61ae609a2927ec2e2415a61e4b0b3585e6c156216b1048a8268c19521f7316d04cdf615a61eab0bad8e1d25afb175b0f194d5f610e20c710fe88cca252fb175b18becb5241345217d84188cca27cfb0c01043889d143fa20d409d3ec2b94186208551e62821c278fb0bf30b594b1f62cf60d7b06ed878ec124e0ae7103ece0642da53fbd85698c6f46e0937bd85698ef74767a33150bbc8fbb455ba3abd061b8dc1419f20d8f18dec33641256088b0f5585d6c4b6a2e289d5ec5e242da6164d052685d3c119e166d179e830a42cf60d7b06ed878ec68312f3d957285a7470d1273d8fd285aca767b1779119e8fbb2667b165b1f4248cf61802178911f68d8741a8209db0fed8376c1076092704bd8239c18523401173485b4c2cda17090ba785934189a0c37046785a7414620a5d197485fb43dca16b29deec30042f120cc9196e8d0042ece08e706ed820ec2f761fdb1a8a85de419b22eed11f68d8741a812add93668a9d265bb2e5d04bc8b5747dda235d0b3685d3c2c9a1f8d061b8bf5419f2088b06c78292c3d561ea31d8448d762da63b4506c44b57618023eed11f68d8741a823bf90b368b1742e9d2e5d914e8363c1af22a751ace859b42e9e3eed162ec300447da361d0b26831341a820c3704678276c3fb608510ff68376c10760b7b04938239c51d1359d860085b4c7dda23ed1b0e835043fb63a1d1be4820ec1be62a9d84738ca764ed22560914eca874693a1fad17564d276180217791c8e859b42e9e3eed11f68d8742c9a0c4d06a0830dc119e09db0b18821441bb60cbb0fd84e4767dda0c0111f68d8741a8229cd1d0e4d87611c20ae116f64e8767fda1788950ec30042f1208f11b66883b42e1217791f76897b447da0d411ff6c276c3fb60ddb041d85e1c4ac233ed86948215247db09e10b708b7b62e9e164d061b497b614ca1f650427826147112086a9f76c33645ddb0ad3049582cac2e56088b0f458262c2eb6085b06ad8268c71db175305a9835cc6ee120ed8fd68fc547d9a236d05bc87a3c2f4a29cd042a48db615a616d315d685e3c55ea226d042a821941b1217bb06ed85d9c2d6609730f198e2242eb5226d8569829943eca084f1fe68261411160c6b0bcd8596c151609a305a987d6c78112bad8b69836941b1217bb0fdd821ec1bb617db041d85d9c3dce084717964bab62da609890bdd87eec10f60ddb0bed820ec1a0e0a870bb387b9c108e0b271d96836945e5b08551b1685b9476413b2d8bc485b4c2f1e09f9157a8d8b41a2a0d290432831742d6616f315e687914109d362d8b698215414ca16e50fb285acc109e081d1fe68222c2cb617530ba18798c3ce53fcd8569821ac2eb60d851de6c384c3c652bcd856982c4c604a165b0445821ac2eb63b7906c24a73614ca1f651eb28213a7d9b3075198a89ed26d9b17f118fa49b362f1216d31cfa833246e9a1f2d06c485eec10f60ddb041d85d9c108e25611a008fe326e9b33150bc485b4c751a178f0562899347dea1fad04c485eec10f60ddb041d85d9c108e3f8d12b0499366f1a258d0fd685e242da609890bdd821ec1bb6083b174c85d9c108e3f8d8694820745e21378d8b69836b41b122e990bdd8c104103a0ddb044e8da624b1b17890fd6836245d3217bb06948376c6a8a09bb06044ea361b4a1ec51d068bc3411e2308d042a8211c711b083b1446c21ec6a29308d853287d9479ea084e9786c5b4c53ea0c89041d85eec3f761f7b04238239c1bb617db042a8341c2dca1f650b59837e4103a21e905944e8361aba3ef5064485eec3f76087b06ed85f6c10760d3b06838229c110e0847042a87d941bf20b050f8282df4157a0bb505ac824c41b4139f5998a8dbd253eb087b06444c7d6109e08c51f7ac23c42fe222e49b7ac7eb44f6926f5842a82e942d652af586b18f1d45aea17529e7ac261410d634f598988c09249eb0a9d05f94e3d61aba16d3053c831e41a2a16e505ac85acc157a17ed1d744cdd615160d2a91bac5d4c1c0a2d758f2d82a2c3f552575860085a841942167898bac79ac12292175860085e2410e20c710fe8830c453d12a7586c78eed4662a24749e3ac2b141ac60ca50602491d63f5a28749c3ac96d43c65287593da8c1d657d22e99061b87fb4149a08ce93dacd9a44d213bb5924a8e354616a39b5042d87a2c165637d492dac348c7c4139b58bc48b6043f5a36b51f5ac30a45d6b32b90b3d4dad617120ad305148232417960b8b056d878cc158608cf0ff68ba62516b0c5106384c2d6171217890fc483594526a0c37181a830a42cf60ddb065d821c42ea216b91fea87aaa526b0ad30568829a42d721eab04d58222c1516084b0f2585e6c3eb60cb116c0878cc2d860ac304c84c0d6186e27d51feac222c5fab092b1beac7b1419b127d5856985b4c3d56175b148087ae42ea20c230691878cc3d660871065d87aec1bb60a3b0ba385b1c2ece17270b5982a741b1a0a5d0ff687bd271ab0b890bc485a546802176704738339c15ce0ddb041d828ec3c760cbb040387f6c3ff60d7b0bec830a41452399504648359468aa0c37152ac300410e20c710418836441a81345585698ada415a216b90f55826ac11160a8b0f2585e6c3eb60cb116c085c442e861e330b9c85b0c3d1d3995856987b2c1796088b05c585e6c15b62d810ba1878cc2d860ac30f478233c3ca21738924ac5ca44e2a1f2d178a4c25668022095995c85d9a7e2b366904234bc562d3a304106c449c56662a25151df4830da662b3401118ac5d9c1bb617bb1a8ac7eb41b11251585c485e243f5a21e50bcd8216c18b6088b0f458262c3d96175b04ad825ac11922b6911f285e3c1b12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b1056c82ac43e823cf9054887c6260d71ec51b15481ae1002096105ba82b043db127ab862b82d847f412bab86ae85eec14f60ddb0f1d8229c16ce2cca9cd5c357413b6163b06ed878ec3cce16a7166549aae12ba0d8b193982e2c3efa26d89e55c29ec51561e3b06c182d9c11a528ab86ae85eec14f60ddb0f1d8229c16ce0abd05c18234a66570d5d04ed858ec1bb61e3b0f3385a9c487208d29895c359c65960d8304694b8ae2cca0bb89b15cd7e42db1262b8578879947e712a2b85f8830a2645708910b1c488ae100208c105608235413861f250b1c4a0ae168a0dc50be289f2c6d960b13048f49f2e12ba1f7d04d185e6c10b6088b0f4585d6c12b60ad306898304c2ea6091f16c487dba6d97208b056949b2e12260a1312794ab2e3e6a082c9965c3574194e0d671665c2af411a6087d0fa94e32e1aba0cb50f8e87dd419ea165d063e8249c76970abd06ed8229a669716b506a048d2e1aba1f1d065a85974124e0b2706ed820ec114e0d47055e827543ee9264b8b8e87f3274971ee30fa98c92e1b120b670f1d829ea5897084506f285e1248970d3504164e12e12ba0ad312458be2c3d8a3a0a97c5c257415a60ddd058d85c6c3e36088b054587a2c2f36165b0b0d8236c134634f319458794c1ae61e3305618d1cc17ed328b8569826cc2ca61e330bb987f3249170ad305a28bbb45e16208b927987b4c47e52f0b84ae82b4c516623fd0b61826cc2ea61e5b04ad82a2c3d160a2b0fd58216c140a09a30f8c833f419b1260b86f6879ca741728b30561826cc1b6617530f2d8256c1ab60a8b0f458262c16d60c1b042d82bac3e9a09a30b6a823f42ce923f39859825727be7095d06ee82c6c1116179b04d187b1469e521f38b698230c19861657068b831443d8a24f304b985acc2fda31b29a79ccff4614524f391998bcca71e708db0f194a3ce1002095d19d98c9cc13460b7506ba85e6c126a088b0bc082c6c19aa0ddc9ab9c7a2c2d163f049cb9c808c3cb929738bad8236c42e7088b0f4587dac2f361f1b1d39cf0cc13452a7390118597264e71f0b1bd985a2a78e7171304fe4b1ce4cb20d749a39c27b43f5a2e989c39c25743e8609bd0f5e82dd4726633b29bd9c222c3d16179b046d8e6ca67671f6b06758222c3d16175b042d8e6ce613209a294d9c20842f0131b38bc4831c419760abb0f5d8376c2fb60a3b0b3d85d9c2ef61727052e85a7451d20c289459ca424622530b386ee8c28c62fa0b1a9799c257415a61e3319fe8222c16362f929199c25742eb635f1046d4d4ce5102295104c44e4ce15a61f6b05758222c1316175b06ad878cc1ae61e529519c588c12462a530f194f0ce12ba0b7510ac835d248670ddd0511878ca50672b530b3089f4c11161ecb15b488f4a4fa71f6b0bcd8cff47302311291e9c257415a60b1b116982dd419d60aeb0f458262c10b60d5b04d182d4c2ea60d730fbe8860a45a7080104ae8d52411820ddd0b588352c2e961e8b05c5833ac14b60d75047e8268a56a7095d05698a294764a175304d1826cc3d7a30a294a9c596c12b6088b0f4582c6c2eb6085b1d29ce14c13452a5384ae8236c3d161f1b10c84b14e118a0b529a29c377448a70a2304d14e14e12ba0ad304918588c3c662f938fa1837726f27085906ee49e4e10360a1b15c14ae4e13da0c35066648e4e3d42098c9ec9c5b4c19260af312c9c7d642cf139938561878ca532717db0fdd836224327178904948ba4e1b121e5d1d70821ea75272e3104294aa4e3f223c929949c2fb43cb922938f7a87a3279270c71055d85f6c17da27d09c49c2ed41146098c9849c300410e2274518244bc4e2d3a1ee5123482972762716d30f5d8dc441476167314184b44e13b6167b13004944e14aa16550b3a4a44e7a62179a9889cc28c134521139d3e8215456b20c470fe8828ec4f852a13849388c047cc522139f318f9f43cba0cbb17408c68a7027176705738376c3c760cbb0493835ec7e0127e3844587a2c1636085b11f1c268c1186217896f1c2eb43d7d35e385d687cfa4bc70bad046f4e78e12ba226318f1cbb8c12b921e384ae8900c5dc708830581837724dc71767047382b9c1bb6083b0f1d832ec3fb60d7b10ba4e38e18020d5d0b69858c410e20cbb0f5d8376c14760a070ba385b1c2ece09e7062385c9c6802346294b1c314410a20c6490b1c586413853e63849385c9c1bb60a3b0b3d87aec42e932638f6a8f46244c7175305a982d8c4a6134638b598a18c16aa26a29431c5e242da616b3054e85b94194626a3052e8f40c10aa167919388aa8c4e861ef50622834a46b1131a38bc485b4c103a16731d3e830a24d470a9d06518363255470c0106ae87fa410320b8f0b18821c46f8a0c789451c214418e130a384ae82b4c5a461e330bad8236c11161e8b0b2d87c6c714a0b529691c257415a60a2306b98377465860b529091cfc1416321ed89711c34642f013623856987aac2eb61e33069182d941b713c239a008b08e3cba165d1211c37b46d213823856982c6c2eb628829011c5c9c67860a3b041889f0e3d7608709de1c7c743d5a165c99e1c249c2e4e0ddb051d87aec10e20c7105188b7a263870c130f194870e114e0ddb0f534bb0e1802179104288f7a275870ac505a94ab0e65320ad29961cc4c4163522c38bc485d9c11ce0ae706ed820ec3c760cbb0fed835ec5e870871152a8d8024e8716310b698c90c10e21f1d065d87aec1bb60a3b0b6385d9c13ce172705c68d0042d66165d0b1685b9417e532438b69858c410e20cbb06ed8319c2ece09e704298d0042d6616e5127a4de0e17120ad30b1287be25707094d04164ce0e59fa0abb161885f6c3fda085113e84e60e2df20b8494c1c2a5c138a089690c1c257415a60b1b0bad8d00a4d070ad3049585cac1116098b058d85d6c1ab628829241c2d8c46e938838f8685c8a510724030f194c20e2ef20cd89041c2b4c1256172b04458262c2eb60d5b0ba98940c16a53d038b6985d9c13ce3c7c9281c358c779939039422832746f9131038f5d8dc441476) (ReplayFast.packedGroup 6 0x1ebe997bc32b4157d22f784008257415a60a550b2a8227c3dbe083f046f859d467661f6b05758222c1316175b06ad8e3b27aef0ad30ba982d4c73c60d6305098f52262ef0c21051087e127cef08011b158d7e43f322fb89d3bc222c3d16092b0b4587c6c656d2c77869b829343c3d247784d18b524737528778f2c827f260ef178906f887d9467112fb786cf87b0c165d27b786ae85df412260abd04a982f543cc616cc9adbc5e2419920a2906058a2da636f080104ae8848c7e0a0ddd0b6c87b6418b22e22995bc25747a8e362b1afc831643db20b1906ee4a2de2f1216d315ab834a41b4a17a50432878a41b1217bb0fdd821ec18f60a7b06ed85f6c10760a3b0f1d8276c138e08a70bb3824ec3f8e08670b5d82c9c168e0b670b59825cc43ae0c0106ae8d75c79560c93055e82e0c19a60d7d05be823d42f82334a9aebc27341a9a0ccd056682f543fc521d78fff89d5c2dfe09ff06e78217c2fbe167f0f5782fbc197e0b79196d832b461ad28d7863e8334a61af095d0562893cc16ba16c31bad49d5e153a0c5c9dabc2b1477b52b5799038a69c139a3e99060082e242f120d5d0b6987ffc2dfe09ff0fab8383c1b9e085f0bef859fc195a0cbf06c485eec3f76087b06ed85f6c107609db05fd8341c170e17470b638271c2c4e08a70bb3824ec180e1fc70bd38219c3dce16bb04238353410aa0a6517d387bd42f7e31db1d0b83504168217d50bbc833342d9a09290b0e8798c2f8216b305be85b9419ca1fe306b782c7c17f23521181482314162608c9052c898ac4c2f313104a94e85e3ffe301706bc82de43ef20d6f0f57826dc3fa21f9106d84c05e17120d5d056985b4c3ffe34e7067285fc43eca16b306b787acc2c3a23a71a9082b34157a08c905f185df42eb209f915298b06c3c660813069182c74674d34e785c485e242da61fff058f8231416262267049985b941ade17d91a90823242de2396704948aeec558d3967866682b3417aa1e630ff18254c17f2165b0445836ac10d639829133c35742da616b306ce827942c3a23a7055e82ad41146168c97d3c7b54143a0ccc93d3c2b4c3c662b4914be4ce9e49b60ad291d3ca1c413c61ecc96d3c257415a60ba30bd18254a534f1fff106d85bfc13fe1f5707078373c10be17df0b3f85de44f8e2c2719938811c668e0d5d1d938dc9c157a2f27995c8229a6e4f1f6315c387d4a764f318715d583622664f324b0fff8a49c1926262704698360c690d292786c485b4c10f62bab041d87bcc7e2126278fff8324c7e2a08551d258df1c1b112c2786c485eec10f60ddb041d85d9c2d7608471963821526f8f3f0705f749f1e1b1217bb0fdd821ec1bb617db041d85d9c2ef616bb0423821543ffe32c705948594414a217bf1563c7b0c3d5d32c78bc485b4c3ffe09290638826dc6e8e1ef30b728f2ac1ade34b1065f4dd1e2da6161d0b594ed1e769617ba95a3cd1e412b9334799258911c508d3d4784008d7e42f020d190f6c4e51e3fca0a6905c482b4c11921625044f8297c11de2f8704024c91e1b7e1ec30b574f11e3ec629210f394d11e19c60c849223c238c408d3847868e8ce6a508f366106ae4c11e414209da9023c5b4c412a16b297c3c200412ba0b19068c8da02570f31871490879cc53261ee696c3c2b4c2d1632730f458248c71e5318786008799c16ce0ddb0f1d8276c18ce0a7b06a0826243fe217f106294d21e197e32db1c43cd9a42d752887851d82d1a610f1f6305c18334a7e0f16d30fff825cc19ca16e50f7982c7c1ade3cab0ba28fb04197e3f0506cc85b6412560b2b044587a2c1636175b042d8b082640f0d890bdd87eec10f60c7b06ed85f6c10760a3b04ed85d9c2ef60c070b5d8211c168e0855053287b141002095d0fff8d3ec3dd209e906f482fa4142e0877052782b3c1b9e17cf051783404110237bc9a7dc30043ffe275b0b7f827fc1c1e085f0bef859fc2ef2217b196d8c76c197e17bf050e82ca42ca20d410b5a87b543ee9217b8b698daec70f616b30f598dd6c2c3a1fff05948230c2f7e1e51066187aba70f71fff04b9833942dca24f3058f835bc1a2616591d824aeee1aba16d30b5185ce412720a731ba2496ee2f7217d89cddc257415a60b1b0bad85b6c6a120ddc9b5dc5b4c3ffe16ff04ff8383c10be17df0b3f8f4ec1af20b790fbc835bc3d5e09b70b7287e441b6216b3059485ee414e617389e9dc25742da61fff1ded8596c12b6088b0f4582c6c10b609a3181d82d7411860cc3127985efc3d5e09730f2885acc3c3a0b28981dc5b4c3ffe375b1de087acc6c220d6e9dedc5d4c16a60b6316cd48f6e2cb6095b044587a2c3d961e6b15b48245263b71fff0526826dc18e2087104188b7a275b71e51156dc2874165132db8fff831342c9a17bf1451826da49b709a319cd8b7242f3530db951982b4a41b73f15042a89d6c1b11375b94598db2a4eb716d30bdd821ec60820ddb041d837cc2ece329c92adc5f6c3f0d395b84008268c64e6085b0bc08d7e43d161f991e184e96e75862c530fb74c96e2da6084704738eff258b70c010b508302248b717890b4e85974124e0b2706ed820ec2d8e087b06c685aa41311339b84d1823cc4632179a96cdc204c5056371b06bf8c06a533709890bdd8376c1a0e0a8717e44da6e2f12390106d2820ec12f60c2906f8826242f760a7b06ed878ec150e0b670f22834143ea5371b8fff88c6c6036167f118a8c80246372d1b047f8c06a5a37291b180d87ffc3f5a167e948dc5e242da61fff190d823b419da1e7f062e8a86e6cd20b26990dc906c3d9e1ec513654b06e1312266904a24906e3ffe201b0b3f8c06e12263df2900dc257412260ddd058d85c6c1936088b054582e2c1256161b06c58bdac131217bb043d8376c10760d07054385d9c108e0b131ef98247c4d2216d31fb585acc19ca1e45042a8369413f13f6b840e895825ed708f105898f7cc18020b89056982db42eda0957048f85f342fe2216b18b5caae41a81216b840082d042f021ec50b10886a274d708011b158d7e4198a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36cabae0c97fc10020b8904ae82b4c3ffe5541054085d2413ae0e010b80821242c92574104d19f0042d862b4906ee82c6c2e361f1b044d8222c15161e8b04c58792c3f96092b0b35878ac18d608db05d589eac2db21ed90f19825642c320c3906b987dcc2df2091505c2833c412d1574184ae85e6c3f36085b044582a2c3d160b1b05b582cac19d60ddd0b6c87bf43cea1ec31a5f5550612ba0ad3238091e042f461fa3046e82f4c808216d90f6c878643d86080126208268ce48217812320c7c2c1116165b16d35a906180208e137c05c90610020b2124208222c1ad61f6b1a5f879d2988308010bcd8222c3e160a1b0bc08348416420a2ca420c7bac17d60d9b0b7a8e0fa8083172b04c58356c5b4d6f818b70835029f0308010b6c87b643f3220d8a3c0c2574870209a336c08db7c1bba3c33067e884428703095d0bcd892fc7a616d8185c48257415a609a30f6195204f8020cfd047e830943c4a0c490f2485b6412560d2b059587cac11160a8b0f4582e2c163616ab05b5820ac2dd664010f3a87ffc155a0969045685b543c32322aaa40c200412ba0ddd058d8326c11160b8b0495835ac3ed60d8b0b6c87b643c3217810590879d4ce0308ad0b6a51c0610020b890569879c412e20d7106a48223c3e027601058d85c6c3e362ad9044582a2c3d16092b0bcd878ac18d608db0b6c8268cf80216c304ac8ae041ae626aebb00c25741bba7c010bcd8216c11161e8b050d82cac2db216fd0f7e828b2f803095d05698268c2d860cfd051189e62c803095d06ee892fc134616c305c48257415a60ddd0511833f42db2092b05958222c3d16175b0f35878cc184a0a25048a497fe1712095d056987ffc12da0d6d0fb6858cc12ae0b570ffb8303c3d9e1f9f06ef859fc1afe1f7f047f825241ba617d3159f8a37c1bba1e6f125f8268c3d860c23067e8588c11fa0dbf0b6c824ac1a560b2b0f958222c15161e8b05c58292c115616ab05b587a6c1a9616eb06ec879d419d2350f12c08249c1a4e0ddb0bed8276c17f60a070bb387b9c17b234bf04008300414020b4111158230417a20d4106f7822c4126216b7067c8e3d2697f0b4d0b6a492fe1002179b042d8222c3d161f0b059585b643db20c59106c4acfe1002095d058d85c6c1936088b054582e2c125609eb0b4d85e6c2fd60b9b06c585b643db209a3067e8e0fc2f021e191fef8270a707f08010f1082c84173238829fefc200415821f410bfa49f7e16c23f050b5b87c2c1b160af9067c8222c171616af0f3785e6c19363edf84d18330c778136df840082c6c1936088b05c5824ac3ed60d8b0b6c8937e1aea206b1d1c4a37e12ba3bc106ee8268c2f323af69bafc5e242cba0a9d0b4e8cd7e703e0c2891afcd57c19a53d5f84698c57c19a5355f86ae85b4c15261e9310fb4c57e1aba16d305718238c6cbf0abd064985aca74bf179b042d8222c3d160b1b05958c6da68bf09a305618c36a70bf379f042a8c17e2f1216d30432834a47a51379f8b6985e1c148e0ddb0f1d85d9c3e4e16b3040e879724b3f0b89056982d843cea1f6b0475833ac2dd633b3044582a2c3d160b8b06b987b2c10d60a6b06a5879ac3e5608c915b482ac4122a1ed90f9487a942ff226ae918fc5b4c17da1e5d04938349c1bb617db0bb387b9c2d66086504718f11c62c13a1f858d8326c11160b8b0f25824ac1b162f6e920fccde43e6d381f954e85b4a503f178904bd8241c18520ae50618829e24fdf0b070643837e42e0933ef8b6c88fbe6f263def840085b647f12240e92f7c230c735d39ef84918e11a53df0ad3049582cac11161e8b04358216c69fa0d849577cc2544ede16d306c485eec1bb617670b59820745d3130ef978a830a241df0aaf047c859ba5edf2b691f3b4ddbe1942239293b7c5e242da62f150614859ec1af60ddb0f1d8249c15ce36fc94b7c2ebc11f20d2e90b7c36643f093e6f9adb89ed25cdf174b143c82e2c14460a5b04d14c9be5b022d491b114f1be1002362b1afc8b89412b1386f8fb28c1dc10aa098914a88211a5f5f1ee904f4833624f5f080104ae827a41bd2337c91d7c5b4c404622c31089882443cb939af84ae87b2c1b96088b0f4585e6c3e3634529357c259417093aaf8656827da555f25fd042a4cabe47522b0e9157c5d8c12a53caf912788ea410762a4e9257c371c104e272e9457c5eec3f760ddb0bed8271c3f8e272f86a685b32765f282f158785b8c170609db06698376c3ccd252f9b178e402725f095d056987d0c3c661ebd130b85d6a6c5f083b1127498be2ef230951e174a8be5e421fba9917c5e24541e16d29e17c7b144f9d2c2f86ae8e92c1b1209931da34a0be1aba2b0f0b1d8ccac3c76099315dc49f3e469e0ce91127820ec3fb6087b0605825747e9e28cf06ee82c6c3e36088b0f458596c11b617c506e2879dc1aee0b530ba98358c1c262b809c67c36d41a8128cf8be2879dc419f0b1912414fd3e549e09f71da782e841b113b4f99a78e1cc6d95334f94c783622469f0ce917c78893c10761fdb13278853c1b8a0d7690a7c21641a262c4b109882d4a4c9f388f04fb8a93e561e39009927c97dc19a5224f8bc485b4c12f60b270473895842cba0ded05f68883a7f1f2b0f1f874be3e12ba1fff0ff98c2643eb60a8b0b0d8346c491e3c0f057e8992a731f3e790b6c4a63e180217890b26831343fae0bf70b708238458fa0d410fed8c54410763b6906144923e1226082c9c47c244c411e36a905a94823e1226244a9f87cc7e41b112f0f8f5a826d4157a1fd506a04ac3e18020ae104f0835027a1f0ca706b389fda6a1f17890b698229c194e0ddb041d8249c12f608e712b085974541f1fed0bf68883e79c20c289e07c244c55952c0f855e87f546695240f8fcc85e02701f0ce11407c7b841a81300f868c82c647fef1781062c837726fef2645110949fde1aba25f718958334c19ea0af50701835f4157925f7921c8357273ef08010430879842f0121f7855e87d8c2d652ef7865b83134156d26f786568237a75ef2231042d4abde195a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62898f258352c2e96088b0f4582e2c16360ceb052d8e9ca8913095d056982d743d7a5c110b915c226c9620ba134b8833a48a121f2d0f368302c3d8a375b37048db2c82121eb30bbe85c5cc6127d090bf358c2616c2166d062b5f4262da626e30b598e38c1b8a0dad06518c90a8a130c0b263893024c2120b610bf39482457d161099e578315a821317990f118989413456e09b9988dd6c2d8633fd068b8222c11f21eab058d85c5c778209b8a904c2cc419f235050b8b85b0c64de27a6a604c257415a61fff05a287a54f3e20ddd058d87c6c11161e8b06b5827ac3c36179b0b2d8236c134636cb26f8878cc1ae60cad062b85f14112e22af0f7682b542fea09cd11948595a9be30ad304d98254c1b8a0b13054b5e7c62efa16d306e285f14152e0897042c8344cd1e20b610bf38e04ce5e2088b043585d6c9ae21eb30b5982a7454e572f1856987ffc125609eb0f0d85a6c2cb630831d2d8254c455e1619063a826cc96e168f1856987ffc18ae53710445824ac1ad609eb0f0d85a6c2cb6308304a988abc2c3209b3056a92dc63dda17f504e154dc610d6175b26b882b0c2cae234b1194535c615a61e331459825941446247706e687e12d2e3095d05ae85af4f36217e705b08358418ae0ce90b36825741b7a1ebd046187d0c2cae0c0b06ae931c46a1e7471055e87a54156a1ed5150c531c61b2a3094ba38c2b4c3d8a3e6f06e285f148f620a97044b8e4bc3c66175b04458792c125617ab06588c20c3fca1685060251ec61b8a17c5054b8225c1c2609530f2d8256c15161e8b046587eac1a960cb10ff282414169a1f70bcd8c2cc415d246b10f968302c3d8a24f3120485c5c19f226e31a00887caed6322c31a0055ac61116175b184c51ac6198608c3068b8d4142cae0c510638832ec3d760ddb051d85d9c2e4e3401145487972c9631ec53f98512c612ba179b042d8222c3d160b1b06758b1cac163083b0fed9a902fe630c0b30888315ccc623fa10bf382ba4e2224ed13e988bbb42db2733184ae8db2c19fa16fd1efe5f4c63e5a1743211885a546802176706739fc441bb60a3b0b8b8201c3ff628df156c85f6416360d170445834e412560a190f6c598c63c960d4b0ba58222c3d160b8b058d82cac14b628f8a118c5e2416624ed1236882c54192a59d1068b97f441116092b0bcd85b643db209a304cc8286418465060afe8c257415a60b1b0bad8377451be17173f889974416561e8b042d8268c14461e330b1882b0c2cae0c51103e8d4643f6165d18b6c821641b8a0a96ace8c25742d8659910b6c87b642c320c3914c19c14410b22912a768cd41419f21717156c8a37a8da3095d0569905442cae1ec305618345cf1a2092b05958222c3d160b1b0bad8216c1bba24530f195e34612ba0ad30b6985b6486a2088b0bcd8268c19fa2b49152985c5c3c667f1104b985acc3f4a4b511d3e8dfda96a30c010f708338447520d40a1a8c257415a616d3058d85d6c6c460ddd0f1985c5c10b209733f8882a5c2d661f650fd28aaba82a3095d056985b4cbd220d170b61966442db21ed90b0c830e4112e70510bcd8222c1636175b1b11837743c661717042c825ccfe220a970b5987d94174a385f1d7e5c14612ba0ad30fff8268cf8022b4906ee82c6c2e361f1b044d8222c15161e8b04c587f2c2cd61e2b06358236c175609590f1985be412ca0d73048a89abc1c120968acc8c257412560b2b044587a2c1636085b3e0083772bd230c5134489ac4448220a190ff687b643cba092b069385c9c3e4e088b0bed828ec3c760b1b060387aec148e28df0b9c87ec410aa17b90b8b5a246180217a50fd28ab846e22083b33885fc46180208e71371820ec3dc20ce1102459c463fb61fb1063885c84501d6b11920887fb43cba0927069385c9c3e4e0ddb0bed828ec3c760bfb060387aec148e09390fd8896ec10a9711184ae9b84415a5611184ae82b4c3f6a64113708c7d0c3d7a0dbd0f6c824ac1656172b044587a2c1316175b042d8356c3c6609a32e08c35cc12a56c1184ae826f41b7a2c8905ba59046ea420d1733f087cb4d02336cb2408c2574802208fd067e8c4428023095d04d18cecc10b60d750f4587bf4786167e184ae99284d2c27b6104d18cecc2f361f9b042d8296c11160a8b0f4582e2c1b560b1b0bad828ac3f560b6b059585d2c51be16d90f6c89eac2e2e09990f7e821643e3217e71a82879d41aea3783054b82fe415d21f650b188371415a66f610f19825cc7ffa083b11d482c1c3d0e09f906008e17c475e0a45188187c843f625f6185c883502dec30ad305d9826cc15860a050ba685b52f6c3095d0569823f419fa0a230b6c824ac1a561f2b044582a2c1716175b05b585bac3c661e7505618d2fad2c3178904ae837741636171b0f8d8222c15161e8b0f2587f2c1256166b06b587dac2f3617eb068d82e6c11b627ab0b6c87b64134617e71a828266414321743061182ba4b3426ea1058a83254a0c363a10b2b82b0c569217170b18859e4140e0e0706ed85f6c197609270f3d87ec42cba1f911f2058e8618a21f3904038301c1bb617db0b3d85d9c1a4e45a18f2e9e686645e165cacd0c2b4c3ffe17730b8e85c343c661e7506ba82b0cce016ea19b6582ab48d4176a18ba385b1c3dea0d8ca350c2b4c3ffe09692150878cc12e62aef11d49a90285430ad30f6982ecc122a0cb90b91858d43e1964a18bca87e54680208e7041d87f6cc64209a33f90832b46d957f2184ae82b4c19fa0a230fbe85b641256172b04458262c2eb60d5b0f1994c8613660952b190c296c1716174b13d585f9c9a436a4111615d4863fb267c13010822542f2a34010fb38339c2fb60a3b070387fec17b26c210bcd8216c14b6088b0f4582e2c16360b2b0ba58a37c2db227ab0b8b826642fce16310fdc5b08612ba09a33e0085b0c18462b4906ee85c5c163608790445826646641602184ae82b4ceb82574137e0c268cf80216c30bb988492cf83095d0f96937042f36085b044587a2c16360b2b0675837742db21efd06ba53706f802) (ReplayFast.packedGroup 6 0x6eb98f9287fe413861ed919ba87a6a8d730dc506c45eae6d5724cb8ad5cc5f141b116ab986ae827b43daa1f751862832d4157a0d4d043e8233299730c0106ae82bd419ea09d506ea8e33c157968b98bc48ac3c3fb637c9041d82a742d3a5a58af9cc2b4cf072653915b487b2c1796088b05c587dac2f360adb2a9c9176415be1ec30f97823e410de0ac30f418ee82aa732b79046f594e6887209f522ec8237c3d8a4c3904c18ade43ed608eb067585bac6766088b054587a2c17160a4b0f65858ac18960a2b0fd58352c3cd6085b0f9585ac4cbb20ab0a61ccc2642eb6088b0fb58ade2887350d9056f5e0e63d060c0b34ec9336413ea45d9046f879d43ed608eb067585bac6766088b054587a2c17160a4b0f65858ac18960a2b0fd58352c3cd6085b0f9585ac415621ec532ecdfb64e5b145d9958787f6c107658d8b4eccada43d96088b0fb5879d4a13208debf6cc2e2415a63df10b6897564119216a504d985b0c2c5274e93a6c85b62e5b30b890b6c87b6415720a3905e887e2413214cd9a3ac82b7ae9b309150f6c82564150a0a050f8c5636612f60b2704739e6844ac150d9a3ac95d64deb20af90f6187cbadeb31f3738ac8f2bc11bd57598f969f5644bc54759acac87cdcb6b31e83060587b14c6b25359aed48f9bac6b31f2d0b3688bdafab30983280c5756615a6098315bc87dac6766088b04918b5f2f2b3380f0600565663f5a515905d09f962e2b30b613f2c545663d063e6eb0acc2d842cda08debf2cc7b14d4b15e598b918268adcb30cb50f8e85974124e0ddb0ba385b1c45255a5984bd8cd7ad4b35f990f6582f2c11160b8b0f25830ac1256179b0b2d82b6c2d6230990f4882b4c3d061ed904d187c6415861e33127e835cc83315f99856983434fd321e4b04a58352c1696174b044582a2c3d16098b05c585d6c14560b2b04ad825ac14b630990f4187b0c3db209a3056187c643c661f7306b98245483331ff904a95fa6617120ad3055885ac496321e910b48821bc3e5e08c9047c832a4913208df1c828260c3cea1f6b19d98222c2c560d9b0bad825642e4630990f698967a91331e83384ccf9bca1332b0f304cc7f6c6f92083b054e9bc66703e2690a78cc7f1419d27618ab8cc200417120ab10b58832442d2238f8a58cc2e24688226a10b5858c661076431984bd9c322fa330ce90fe283174124e5919059355466f8321ed8b28cce7dc2db278190f6c564661bb6083b04ed8351c561e3d0eb08cc2ee42d723bc1048c82762dc330d1912075386663f21688bb0ccfe3c13b61fdb0b1d8376c10761e3b04938799c11ce16a7191c508661bc23e6ebe0cc200412ba16b11f3b8cadc78de1f4105ae87c62f03308010484834241a420cc10bc0540661002095d0fda9cfa4182a0a15184c85d6c1116092b0fb59afa44a265168b5f4c20045f5e095cb9f4c7b14bbd153e98fff8293c113e5169042f577a6ebd251690bbc88bdaebd3080104ae87ba413d230830bbc93da2d3d31fff07078373c2fbe3f050bbc9e122fdd3080104ae913a414aa16550f2a8227c3dbe0b750fb58222c1436175b0bbc82b4c67660ac30f1985dcc1ae60bccba74c7d14198a09593cd4513a61002095d3bb487ba413d20a4f056797da4142a33a1184c57da62ef20ad927b4c7b145dd977698fff945a41c1e085f0b3f8230c2ef26f8905ba90da417ea7d68a1b4c37d416e97d69840085de4b4d2784906629be2416ea0d75046a9ef242f02088b05909c522a2d30b8905699daa416da176d0b1982d5c3fee0c0f0fcf8377c18164868ad34c200412ba36df06ee94b243ed608eb0b758222c15160b8b0f85837ac3e5616d90f6c831647fbe1780a434c33a42ef208c304ae9f6a4174227df1f8287c2c19160d8b16cd8222c15160b8b0bcd8586c193609a306ee823f417997da98f62966a2bb536a4136d4c276c3fb60ddb041d8249c12f6375ebcd4c7c6415b159a984ae85de46dbe0ddd2964833ac2dd61e8b05c58216c3e56398ebb54c5de4cd5156a98f898a1dacd53080105c490ca414e216710f38825c41ae20d49060b831dc2eee0af7040782c3c191e09010524833a4b6520ba1285483054ec9150a984619be2489620ad304d182b0c52e63c3315c085c6c2ee60d7314ac56ca6b1920b450be2879dc181620cf1c2550ca69c520b89056987ffcdc520c250512831243c923f0505b085d843e16088b0fe5859ac12d20c0b0f6282452dc5378491f82538a610020c0b046195324a452784937c482dd41aea08d51cac548a610020b8904ae82b4c144a1e250f2487f4ce7920b7506ba82354f792088b0bcd8268c786608fd0b8d8326c15160b8b04d582e6c1b1617231bc485e02f793080104ae87c2c16366f48b9e4c200412ba1fff0fb5823ac19d616eb044582a2c3d160b8b06658286c12360b1b05158216c3e56171d06ee8268c3d8608fd0fbe833f42db20ad90b6287d14198a1f19050087bc4185952c984008257416ea0d75046a85cd43dfa31790bc05532612ba6c490fb589f8c19d558c98fd6898bad1930b910f9c5232672520cbab864c2c9c6ebd50c984d28b262c19317890b69824941a4a0854b7a4c37742e6a1780bba4c20043ef278491b1090d24df127e4905ba835d411aa6349849085e0286930e15184c85d6c15b6088b05c58792c3ed60bcb0b58835d42d220c911a305c5261856092b056c87b0c3e317e49b3248ada43d96217306e55d92618166c11340859926c5120ab0a324c7d0c5b0d7a498fb58cecc11164a49858d85d6c70a55249840082dd41aea0cd5168c57126d8225848b624c200412ba0b7506ba87d5411aa4b88bc24c2b0ce091584984ae920446dbe0ddcb824c2b4c2d162b47193987a2c144638f2b7c4c257415a61f6b19d98222c1636175b2dc4c230c15862432a5c4c24d43c6a3680a9c4c200417121fff054085a043d0217e10ff08204418220a110ba48205c2c2e09970bcb8355c3eae0ad706eb838042e0208490b2485de4e111668984ae82b4c1bba08fd05118d8a43ce9728985618b9bc3c65))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfd055158a562f121e5d12a48249c2e4e0ddb051d859ec3d7644958438831c42fa233f0b44ac7fb42fda0c290b5982b9464e229b11e4457c563f1a093506ba53c5618e208712b8ac20c45d85671586a088c0416757b1585ec87ee2b62b7e150b695ac56180217890b6983844122217c90fe485f5c17621fad065d87aec1bb60a3b0bb385c9c784569158bc48e5cc54e6511585f68f902c22b0bf70626827dafc2b397312118a9cadc2b164d052685cfaec2b09ef0526824dacc2b166510b75185612ba0937235c87dbc604a165b06ad8222c13161f0b058d85cac6bf223ef1b1555056410664159afc90d92882b095d0f858362c11160b8b04958326c3db216d9058c8de4abfcb0d7b163e878ec15ce3400abf2c5e6c10b6088b0f4582c6c165635d91b155cf96ff4a4324a9f2c5e242da6097b05938890411da0ced0fce5d7962c623fc4aaf2c300415ea0cf506ea8cd2ab3cb095d05698596c12b6088b0f4582c6c2eb6085b2dc48268a9dcb33831f318b3f4eb4a3b12a372c2a3416a20bc10fba5ab9610020d99066c8b8ac2e823e80a172c30041aba0af51787833d299cb34c519315d3963d2a5264aa72c7adcb1c964e584988350289cb7fa521525e3962f3e58e5b8dc9d992d1cb0dc50be287fbc11de176327b28344c10b221c506c253d9612ba5d65173c90d9412560d2b044582a2c16361fab06ee82c64180943658b6c87e647a8d5d659afc85e843e162f87044585eac180945658bc485b4c11da16ed0f2e8249c1a4e0ddb0bed87b54114e0cc71a6282032eccb09ed0f2e8249c1a4e0ddb0bed8271c114e1fc73d5c5499690ca17890b699319411da2e92b632cada4b9f14c65b8dc9fe146a1e083b06a38371c104e7ab8b432c5b2cca31486586ae85b4c12860d4306599de92ff4b2f311a9097614a6f23624bbd2d1e94af4b083b0fed8a93a8f4b178904bd82c9c3cba1fed122d830a2a74b0c710438821442f222600aed2c21c415420d40a6d2c32d43ee975a58ff687972ab4b376f06005969612ba0ad30f658272c1b960bcb044582a2c3d160b8b0b4d85e6c2cb60b9b0f8d82b6c134651851c299aa92b54b0b2712c05aa96891209c306ee826cc3efa0952a152dac946bf232090f858322c2d160d8b044582a2c3d160b8b0b4d85e6c2cb60b9b046d8326c61323ed904d18e14ca30a5725856987b14891226ab29908270ad64b1e832192820bc3cbe0bff3e1250c9618161ec5377c9671456d216b1055893014c24a179b042d8222c3d161f0b059592892c24b095d04d19fc845cf24a25049585cac1116098b058d8366c1ab6448906ee5289610023d011835988963e821e210bc05f096bf8a76c505df87efc18161e830f6296714ddf22b6926029dbe4928a20ef0f0f83714612a3e6eafe2c35742da6084304a182d0c16de0c0b0f4187b14ddf259c515b482ac4980a76f90ba892514135e171f047c837143eca0a79195c8281ab38b1ecb06e582f2c11161e8b05c5824ac2f36168b0f8d82b6ca98976c5b46287b2c1b960bcb044587a2c1716092b0bcd85a2c3e360adb0f6287a0c12ba0ad3062195316613209a304ae88de46ef2362ab462cada4641217890b698302c3d061ec526029bbe42d62171124a29d51411da0ced0b768347c10ba0dc5069382c9c2fb6083b06638f2041baa0c0cbaa2dfe14aa8b71b9041d915161a8e0dc704138329cf571494584ae943e4743e092b059585cac11161e8b04c58366c10b60d5b04d191224fe420ddcb522c3574618a34c5055e829f43e71424599049e614eb0a2b692ec29e112e88b083b2a22c2c9c11ce3401103e5e11617120ab11a2082344119255791c208c78c60517f8584739f612bf0b427938dc8d0042ece08e706ed820ec3c8e0ca7265c5ae163eea1e4706a38376c107617673ec2cd004b1b15d859afc8362c53f22320bac2c792c5e62088b058d8c78af30b0dcb1a908a9c463c54985844587c2c6bf15185ba8282b4ac30b09db0fed8376c1076092704bd89902ed0b2a410b2e55a162d8e1ec706ed85f6c124e1f67103e52a165e624285055854a16e7f24504b142c37c46271428585c48d10411a255791f6c8d4849af154858bc482b4c6bf20a610f8585a2c1b16088b0f4582e2c10961e4b0bcd8372c11b60c9b15b48c2647db22321193982e3c18462c7d2a8285d441a620cb10614828a413227505b9fc8b8a2aa0b0c790b8a879e28a0b0ad31bf48792ab20b0d5d06538359c625625f704c98a0e419a57e058bc485b4c11da0ced0bab8283c139e0bdf0bbf82bfcfa316a05860085e243c82094105b8837243e1e168f0fe293862980b76f9377c9cde42d620ab132fc85b4419a255791f6c8e14c100209a319398216c2f021e8b0fa08c8a2aff30a0707038376c2fb609270f3d87d9c8b4173f984ae8268c144621d8a1fcc236c15b61e8b05c585a2c17967b78aafcc7f14ec3165f98bad87d6c11b6088b054587a2c1856092b0f1585a2c3e363ed92a8c5bbe63c9656b133185dbe6b9f230990bad8236c15b6088b0f4582e2c3c96168b05e590be62d627b790558573e6cc6216b10558913e47db20cc33200513e63e360c9b0f4582e2c1b960d8b3dbc543e67cee16d9042c8b9e2fef3175b046d8222c3d16092b0b4587c6c7db232b6bdbcc200417120a9104488e3e2e6f30ab129bcc2e24688208d12abc8fb646fb24d7998148e10411915579840082e243e360c9b0f4582e2c1b960d8b04648e1042f0141798b5882ac4152208911e7c539e61002747904ae559e61aba16d305718238c6b315a7986a38f43ad4f309ed0f6a8797415ea62799f0c82c9a84f3350f2c6c9c6e410760d47265c5d1e614aa165505808320419ba5f38ac3cc35743cce096706ed85f6c138e08a70fe383534157a0ae3041a82332af7309db0fed858ec73560ddb041d878ec3cce08e70b5388d7a877316b33adc8c21c15796db984f687b54119975b98b698242c141616b2a2dcc20ec625579b98f2e8ae84121969b986a6827b4199971b98fed8df241076097b04738c8bc4ac1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb1065d87aec1bb60a3b0bb385c9ce05944ad8bbc9fcb2f15b1f0b06c58222c1716165b064d85d4c43c62d88bf96c5e242da64a2d0476833b42dda09cf05ef85dfc1a6617332b1682974124e0d2706ed85f6c13b616c70fd38331c2f4e792d35209ab32f25b0d5d0b51833e415f27e2d0606838343cfa0822bf16c30042d46179104d8956541a81562d8bca9e8b4d59a5a2cbd16da8b4b45b1fad042e5a8b686ea0926a516d40b4104a1e4f064f8597c16be5c2dba169a9043f5a71b8ba16d60b4a85b1795054a87a543f5a700cac16d67d4ae9a34013816c7eb440f9502dbe8685fcc112a169506ca85e541c160d0b32e682e84bb9a1777286a56f362f12176705738c2a41bb61e3b065d835ec89295dcdaba68c8045d0a0b0f06478d002cb9b16d32d8699b3418ee1777057b82c3c191e16b30bb38239cbd9b0ddb041d832ec3fb66a41278a59b36969a5a4d386691d54f9996acd849385c9c1bb60a3b04ed87aecf6197ccd8fd68e404107616bb0438831c42c620c510fd7937d42e5d68cd8bc88e21c18e170cd86ae90334117a4f4ca066c3574ae9a34010b9e93d369e2a388d0b5d55d362ece0ae706ed878ec19760d7b3f9a52d361802178906ae85b4c12aa0d5505aa85a7c2c7e0b3f041e85acc2ece1f6705738376c2fb61e3b046382e9c3d8e0d7b332687fb42f3a0c29051887a32cc9b16a306069da5410195a4da3aa9ba342f1216d330269a904185e092f0b5985d9c15ce0ddb0f1d82dec1af61fad04f6892842d3a40b50614541368dea1752b026c35742da609db05ed87f6c1bb617db041d8231c2f8e09270f63825ec11ce718d0b598790c12860d4326c687eb4f3194d8d8bc487fb42f3a0c29051883632f31b1789042e838342d3a33f0b8c6c35742da60c630b3187eb413da0accb746c5e242da60b2504a78257c3ebe6a4104ed82f6c1876163b06ed85f6c14761e3b0be38249c1c0e0bc70b5387eb413da085d0f8e83534be1a1faf2b6a9cb542ea61e63056657c361aba16310fdc829e414060abd041a83332f61b7b55060056c363d9e1f9f06ef8c80411ce083b0fed93482fa1b590d0f6787e7c1bbe0d7f047f87eb4e372660d319a56436bbea1fad308685ddcec19510db06a82572c21b0c0106ae908349c195e0d85c58588c4db14e0dbd069d8367e0a560d860591d52cc1b0a950f4a9c032f41b0c7730fa5683612ba0b2311908a3cca4923e25184c508361aaa0b550b1f82cfcd7e94c0d8bad8236c11161e8b049587dac3e364995155852036c30a1788b806c5e24e3725fe518189a90410a230eeb7fac5b643db232210bcc97552cfeb29211d188c582f7eb0c71145498a52d7eb5f950bc497f94ad0a0c29051885a743d195df5860591d54c5e94df5ab6a9cb5416a61753329a82572f3eb0c350f66567d6124e172706ed828ec3d764154b0fac2004171216710f38825c41ae20b0f064799bd6149227cea37ac2d8c1ac6382313418222c3db2169b10b158bd6baea177704a785a7c3f5a09ed0f2e8249c164e17270f938376c10760a3b0f1d8276c10f61ebb05239a90496ea60c9063885f141b8a0c5106778207cbd6a172ea5bac7a541b117375b0649f5d42f0e437591809a902faeb3f153064575d61aba16d3313a82cf42e7a1e4306a187eb4b2eb09ed0f2e8249c1a4e0b270b938376c2fb6083b051d8276c198e1ebb3520820341c1a288d061a821443d2a4e550438589d618020d5d0fd6827b43cba0927069382c9c2e4e0ddb0bed820ec147609db0b3d8281c150e09c70bbd8221c198e1fc70bd3821ec3d7677352f9a85fa43fd20819060c831dc125e6eb50b8a82a543d2a0cf9057c82e3c131e56d5396a82d4c2ea608130f31859142e0a0c4f0fc797ad641064f80b75ac2b4cfe6a48b52b4a82e3cadaa72d50ba98798cd16a1f1d225a82144165232a104428c17c131e1f8f04b98fc645b1144b58bc4830a417e21688b45ac3534159948b5858a8325416123c89205ac214416517f359e2485e22be6b6a41144687a544045773586008357412aa0b550baa820f4101a0c0d04668314474616335b52090cd62f123973278a8a9cc3fda0cbb0b4e8ba42ca6b091305098377443065bd50445878645f115135a9c4831342cad41358bc49f7549e2a20231161832ec15761ebb06ed85f6c1476167b05fd8591c2d8e08a704f3824ec2ef60c0706c38311c92aa4f550bc4835742da60b9d0bf687fb4f2aa16b3061485f643dca3c89193888f143e120abd0bc89335410a95bd5840082c6c1936088b05c5824ac1b163cb0beeac5e24d482170904ed87f6c1bb6083b065d82dec124e097b04739075414621eb130aa507562f1216d30fd88214418522f13197455b5657e217530b2d8356c1116098b058d8f762e5ab08010b2d8356ca9aa088b04c59e6542f014cd593588bda418c954d584ae8596c1ab6088b04c582c6c2e565a5506ee543563f3e2e84b06ac3774778217991d84820e461054f55852e85a74185208513d2a51d56a6aa6b54bdaac21c442fa0c70b5aac25741b163d091b6c54d5612ba1f0b04458596c76915d558400825743c3209191b405555619f23fbd06c751556174a3446bcaac5e242da60b9d344a525562f120a312b8a98556f4aa0c28a0aac21c418e2179104289395618022d130bc455956189a76a8b32ac2fec140e7b14bd2ac7fb451d15a55862c85b62d4ab17951a00923243f6152559c0996c52c4ab178d1a2f50956196a1e8cbe2ac97dc99715c55bdca8c98ad8ab09ed0f2e8249c1a4e0b2706ed85f6c107609db04e38229c3f8e0d473cac9eae2ff2b17c736dc57e5610a22610b7cac5e0c2ee94f95bcac88b0aef2b0c010bc485dc42d1e6b94bdcac331cb72b22210f2e5ae5613da0bad0f6a8333450922560a1cac2eb4b1b271b9041d9e564eb2b0d473b32556561b1a1e8d05da82a8af32b0b1b0b9582bac932b080104ae8fe243db216d906ee82b043dfa0974a74ac3134fdd1769586288208aad2b16310fdc87ec41a2a08511d7e5aa562f121e5d163e9da12a52b) (ReplayFast.packedGroup 6 0x308306cc99a0acb0726990fc75160e1be27a82bcc1c5e6c10b6088b0f4587c2c16360b2b16ec99a0c2cca0d991841878642c3235b8b341c313cc50a7a8384c4899a414896a838b5190c6410760d4704d385e0c15ea1ed50f618333a990716310fdc8df1410e1648385c49020c1a920b49057b8343c111e1ec50bbc987d281070c0106ae97bf49606095506aa95c0e19be0de10fba8c464168e1e951e0c52c0ea7fa0b450f4a9300cfbfa32811c09820ec3fb60d472d019140aca0733ef04ae5140e180217890b698e5cc54e6169d054e85acc103a0c290b3d8376c3e760cbb0638821c4612646e4bd01c37143c3d5a0386009efd493fa6294b901c30041aba0ab516075080e2db21ed90fcc821645f0d4c038f4f82afc3e7e0c0b292a82e842ef2080123aa837142f8a161f3fae87bbafffb168b15509c5b2dffb1e932bdc53ff614de173f067c976f2cffb179b042d8222c3d160b1b05958b762e7fb0cc321c054ff6db52431935208e232fbfb6da93cac577f612ba0ad30f6182b0c118609d90f19837742f3225b4b4fed5e94449d49fd8ff687fd42f222c312ed287dd2fdfb35fd0f1957bf612ba0ad305d185e8c1a7e1ebf257e95df417426afdb18c8e40295fb0b450f4a85de489fa0ba11c09837146c0a176f150991db2a9fb09a906968302289fb080106058794c2cb60d5b04458262c3e16172b0be2837142fde49bd0f8f5ddf66c5e1fdaabbec5de484320af9139c999f41b5d6b7d84ae82b4c3ffe1fb53ade8368c174617a304198275c17ae088f0547878bc2ebe0d3f067f85ffc11ba0bd304ff82ba4a8fa0979057c89ce41b5e7c7d333ec200418161ec50f298596c1ab6088b04c587c2c2e5628d8be3ecfc143e16088b0b2d8302c3ca5547d8f6285de4b0fa787d86ca996f2b0fb0c0b0ba98596c12b60d5b044587a2c13161f0b06cd8216c2e560aeb0fd694d647e0a43bd06e2909b418fe3605062697962877b08010fc69b6f2bb7b71b927725b6f640d65f150bc05d6f6641271bcaadec3654662965bd9a008239c10761fdb35208a232937b6f5d0f6c5c6f63ffe56ed0f7f837fc3eae08d707078243c179e085f062f87f7c2cfe1e7f0bbc9b8f419f20af906b787abc897a48bcae5ec25742f320b9906ee975544e920b1aa25ec3054613208db1ab993032917b1ec5205e5c2f6163e0bef305ec31b4927940bda19e8fc1418c21f0b06458362c7d82088b054582e2c3f1a092b0b25826ac19360cc3288650cf612ba3f1923aa95b54e5aa175305a99c6742db21ed9191085bf4baa9493d961787b8c74960d89041a8364c515d5e3d863e8a2badc7b5d5d06059137411d26fdd068a87ffcb87a0bef056291d54847a623d9f8298b72847b0c4d2cf28ed5ab87b1fff05d2826941b4a1eaf381e82c7c118a61dd23aa8fc149f01703db26e87ffc9d2a17bf0bc491d742da56fdd8fff93d743d8a09f523aa8fc149e2a0cbb055d85aec1bb617db041d859ec2ef6087b316e82fbc8dba1fff058f987747a023def050c9cb544fde1e630ba9587761256172b04458262c1ab6175305a98344c1c262182a36ec5e24a5ba2ec314fa837c455b60c28a96ec5fc4191162ddb2d690b762e56268304c58358c5e894cdd841883682e9bb08a30ffe859e2c9bb1ec517425137610021fff05a291d542f8a0dc505f782c7c7e0a7f5d90418f404debb6e190b6c53d763ffe17bf274a83134d3d1475da78a95d34197616b306ed859ec11f60c290518837c4ba395d5d8fff82e849d2a17bf368e835bcccda1ec53b4e87ffc981a309904749a90413b60ddb0f8385e1cc73a4a5d0be28371417de0b1f1041836642db14a5dbfce82152e4bb0c510bd28c982c4bb178906ae85b4c735608d30fa982f7418e616b3192882674185208510bd2834a43f623a31044683832ff3b1fff23aa95b54e5aa175305a991bd4e33a0bef16ec87b64134a5bd50f0c87abac73b1fff0b4a836548eaa56d5396a85d4c16a61e63237a82fbce33a1ed9050c83212e33b095d0569824ac11160b1b14148c70c1bb94e9d8f6083212ed3b0a65068a82c543e2a089526069b274d48209db0fed8376c10760b7b156d8c982d93b08010bc482b4c3ffe0c51042887abcd4821fdb041d825ec1852172904728c96c163e1eb306cc878cc2db20d2304958222c14960a9b15618374414020921066195aa456715d1d84ce87ea2da3b1ec50b18823a42f12095d06ae82b4c2da66a4104ed82f6c3fb6163b06ed85f6c10761e3b065d8381c12f617fb047385a9c3f620c51042882f641852281f05728308c11460ca30fdc82af42d6609990b5e87acc2db2092b044582c6c1536175b06ee878cc1a6a3c72b7f6dd6e410a94fed8bc485b4ceb7208550bd287e94185216b304ce8328c3f520bf30b3c895d4188a3d92b6f6c5e2413b60bdb0fed8376c2fb6083b065d85e1c1c0e097b06d887e4418520ae51ffe8215419461e39053c55bb615d24e6d3f36945b4a26a56550b6f829fc17ee0ccf05cf821fc177e0d9f0f2b9c3b43d2a0d95347688b0c3f5a5b14b476da90411126da8b876c5de4ceda0cf9057c859bc155e0c0b0f6291d545d0a4df4b3b6d75b4cad9476d961185b4af6db17890bb382b9c1bb61e3b0493835ec2cba51150f2e575b6eada6d6d9a00982c411cd756db52087eb4c131656d91618d0043f5a3e6eacb6c5e242d76097b17a15c5b6f15a0ad2a8b6c255c1b7e0c4d28b45f9b6102e0c0f2b2a85fda9cdb09f50f62971b2acdb083b2d52599b63f1a7a492d06878d41ae96a6d860087c8411420d44a936c300419422c50a136d04d4e3726334ae36dc1b42fc208170b0b8265c2f2e0d57056b8375cb859686d8bca95d346801706d860085e24d35a44ad053882dc41b920bc90fbb8303c3e1e168f060587eb42ef247551f82951141076087b0b4485f141b8a097705bb8820ccb5b2123396a94132f35b16893a22821ead35b0c010bc483844122217c90fe48305c1b2e0b570f6b85f5cd4aa7cad04bc833e415f21f17058b9d834981a309923aa937d2f95b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91929115f6ce10025da30bc082cac3e561e8b05c58352c2dd63824acd9dc6cc6bf259c536325c6ce3e16168b06c58222c3d160b8b0bcd8236c19365184ab59c302c814673e4a359d091485497ab3a59196acef09235f8b559cc2c416c259c515b497124ddf276f932fc8c262d9670c0b1419532ce8632083b0fed85cec10f61efb05838321c1a8e0dc704138329c134e177932e982cdc3fae08b7051b85adc1b6e4c33065b8bbdc189a6a95069385f6c2f4e7a3305d087b14cc6609370be2994ce180209ed0b4487c841a822b933cfa85b043d8209c106a685f8cf37208091d18826944801663386059fff4c5b97a33a35c96ae41a6e09370ba2970caa4670d5b396a8262c2e562122ae19c302cfffa623ca619c7ed4561e0c0b0f6291d54aba6178d3ae9824dc85ba69fd06e2834dc151208f105a6820047aee0b130b2d8356c1116098b0bb582c6c4f261f8b3281858843ec208b5068c82164610575d38be29a7f2aba77ab9055b5974e149a164d35699c74c18ee1ecf31695c74e9da65ed331698377cfda72b0f0f9f57b4e15ee2b0f04fb53b4edd861ec53d6987cfcf5720dbebd69d8b4c1a1e61f4b569c793c193e1e9f32298367ac5a758d305d09bb0cc9a6082f0f629e34ae9a71765058e82aa2c9a71ec53a299e34eac1a35f8ac69de94c1c2a0be50ff28205456d223db0f658372c11161e8b049587c6c6412095d0f6c85b642ea60b5305de85bf41bb963538600835742da6415306aa82d542dde0c6f2b429aa54124e0ddb0bb3915542d660a9d065185a3282a73f8f0b0f97f94d52a46b9069385f6c2ef617a732095e94eed260b45064a87f141b8a17c530299314c105e1f8f2f498313a98a744533a29c7efc157e645395879eae288a74193060597f94d52a0d270bed85deccf2560538600835742d46095506aa820f43c7a6f95066f59e4eb7261eef158791852b7275393158798f8c9d26161ea9c9c30042f120a8924c9830a43fda0b290b28835043fe20d4d34c9910549d256993b5ca8587a93270c0104f882fc489c60d40a0c9de80c13de5e93860591d549d2761dd21b25da4e18020d5d0b519a44c12aa0d5505aa832f4147e0841041e878f419be16df0bba95a14bfca6a95069385e0c2fb6177b31899224e2f1216892f89830a42d3a16a90f4657c4e15a60a290ff69e84c115e1e99128c87acc8aaa16ef3fbc8c26482261e32b189c5e243e8a0cc5050f85bbc2d120df1061487fb4f4261e9922aa89462d2277413041787d3c199e1ec52d095044e17121f250b0c87b6446f20b2b046487a2c2eca3174bd09c7944c5c55a13860591d542d12421306278202446514213b0ee90d94c1c61f8f28648263ae8275be334fe82afac8270c010bc49ff8c2d8209c13d7185a24cfea0df119209e6e2ffc766e3060057f8e2eb608db044587a2c1256168b29e151f8e15a61f25207156f8e87c6168b0f458236c613263e38f6291d5287c778e3158785cfc58fa6a95060587b141a4e17db0bbd9f38c195e76e306fc8587cc3ba43650f6c87bbc143209a505825db8e18027ae33371c35042fe21688bd71c30042f1216c10b44837c4185262e38ff685e9416517ce3b0718587c180216890f908202417c244e386a68ae4af1c73e6f2fb187b14181660e3235c9b58ac1c761dd27c05038e122a16c31dbc57d8e3d8a0c0b2bb191ae49ac55763a35c82b4cfac6296f30ee85b64ca060859058d9958c1116333cbeb1ce1141b326d63b4fe8587a9ac756d514b7987747bdd656384ae837741636088b0b4d8270a92c7095d056982e8c2f461fa30619828cc111e1e2f069f85edc3ef21ec53a315e98e2cb61e5b04ad8222c15161e8b0f8587b2c3d360d4b2b8c905e413857463a2318354c930a165aa231dd28cdf457863840085ac48f860ab0a431c352c1b96099b0b5882ac4ae327b7904e15be8eb94673a3218c829342c9a083b063f87afc10f645d906c45ce8e93460e1505f287f9447b60d52aed1c20043db216d93cd18352c3d160ceb126f5e68e100216b1311282ac2934741a30b958262c1ab60d52a0d1c20043db216d9255185e043c420d21059082ac43c96088b050d820b2954708010fa085ac41a961e8b04ad8354ab9471f0b04458596c1aa574a386e285f143e3e17ef06a98596c1ab6088b04c587c2c2e564364a051d1d546bf17f23a13c8d43c4bed6f2391f1825729e47317704005dc8e3e160d8b044582e2c3ed6179b064d8e9ca96470ad33c249d48c11161e4b2b8c9748e179625ef05618b022ea471ecb0bad9970aca470d8b193991924bc195923b7fe8ccaad2472b690f658372c1796088b0f4582e2c2f361f1b056d8e94aec474a4904d15588e3d3e53e906cf5188e17120ad305128ffe2d4470ddb0be35288e194e0d6719275488e12ba0ddd3de487bf456415c2384ae87df42dfa74239d7b8268aa8474e9d06005908e108e0b2712b0859742f1216d3378c89a441be633eca011c596c1ab60b5b04458262c17161f0b0b959a1928f8708c131a45ef0e3d960dcb044587a2c125653c38f8d9940ac7872b692b8c50f0ec6320d46bee1c2e2411921f111c2087cc4109a0bd0b2e1c2b4ce5125718bce1c5b8c19c6365eb4e1c5e6c14b6088b05c585d2c82f141c3842687b445e620ab0b761c30041aba095506aa87dd419bd46c3857a9c80c19e95ac386008357416626b7d324187fa410320c19063b8793c3d9e082f0f17830f4127a1f4f0f6285de41bc24d432fa182e3c57d20b15264157d0e10022be906e285f14189e1f8f060591d5485ba166506cc8c20c2db217410b0c85e04104234f518025350e10021715054a87a5419f20af905c78263cd5067983262185f946132175b0fad8236c19b63f19044582a2c3d16098b0495826ac2d161f1b065599a0c1b3230830f0c8a6ccc2314c43b2c185864bb063edf38218313c8b060d89199c8ba62e087095d0b32836646106092b05958222c3d161eab0b6d87facfb060b23171587ae4198629290586837743e2608f2bec1c7ffc70515d83858d8222c1256) (ReplayFast.packedGroup 6 0x166b06358372c3ee2462324258e51a8ab7095d05698293458ee7615063f8367cfef20b13322d8d7e43e160c8b06c58222c15160b8b0b2d831ac3db60c9b04a98358c16c61e3306ee8259410b20a230fc28373411e5645b85699105486ca7bc3059585cac56d21e8b04c5879ac1ab6095306b182d8c3c660965375c824528f37781b16d387c7c2cb6095b06ad8222c3d16098b0f8587b2c1a96172b17b75d66e10020b890f38825c41a92088f06bb879dc2da6224f041d87f6c1a8e0dc704138329c2cce7ab905fb82934b3ca09cd05898254c3cc60d63278d8222c2f3609a3061185d0cf6da476d04938349c1bb617db0ba385b1c13ce1ee70f7a8982c2d660a9d1d4982fca9e37086b0bad89abc5701671b9c819e86c680217670fb38239c19ce0ae706ed85f6c10760a3b0f1d8791c2f8e1ec706e38329c3e8e0d7b388d90b9292371ed526725c46e180217890f8e832d4d57224a11f5487bd417da0d410f46878c418517a1b860083574449e083b06a38329c85ca76653e0dc7c74196a38cb372c8faa417fa0d41065089aa2f03773e51afc9e12489c9481b842690b2c6bf273e4b00dccc54d3f9401ba71585fcc112a169506ca85e5468020b0b070585d9c3ece08e705738376c2fb6083b0f1d85eec16f61e470f5385a1c14ce1fdb06bd901ac9ad61f790b2682934511a0c0106ae82e84c0a664eb0ff48306418ee1e4f0f67820bc3c5e093d066787b148eaa4ceb06278291410121f930b22533aec3ba4f8120558263ac9d75ed324759a3ac561e1ebeb475dfb4ce1d548eb958782afae1d72b0f0b9f87a7c3d8a475537b557daea0d60d40b7b5c30042f1216890f90835043d8216c13eb587fb418520df112008587c9d261eeebeb5c5e2449420b291f20535ae8e56796b063b87f5cd55622c2bcb5c5de4c2d60a3735be87d3ca2d70de115f4585ae511a5a6b3335939ac2d6e526aa735dadf4f2b21f3f3935599ae2f6e6b7d3cac87afab4d70db735be9e564157d726bb520949ae18020b371587832dc5dee0c4d0f6291d54c47a09372835835043d8216c1120089c2466d1506b860087c842d11406b84ae82b4cf3560ba30bd1820cc18660a330447878bc1a7e175d04e98794c2cb6088b0f8587b2cab5617b735be942ac3d7d55ab8fbc8ada46bf27a62bcd5c2004171252ab0b38879c412e20d7106a482d2418ee0af70687829244c5e0ba1355587de4da565ed2b555c7f5cd6fa795904fb54aaee1561ecf06ef825fca95616b735be93e543e7d54ab8fbc922ac3e7e288d05d087b14d61548ab95878a232e15732093055542aef2b22be8b055c5de4ee5540ab8bc4827b44942169d1d6d830a2ee57592b3a9596cac8e5708b735be9814ab657632b051b9adf43e9e0de11df458cae511a0ba11587934acda571ec53b24534aed4820cb6ba95c793c193e0b3735be93e543d3d592baf158793c193e288d05d08ac3c3d3e1ec52405578ae88560ba11446538ae18020d5d2d618282492c64cb33c1596e2c3fd20819063b8793c3d9e082f051b87de488565ab3066795fe4a909442ba12290c92f0570c0106ae825541aaa0b55057b8327c1bbe0a3f045b87de4cd9616df2b428b1f4ff0a6a95041d8249c1a4e0d4706ed85f6c2ece0cc730e59d72c95960cdebae5dbe2cc5127e493b9185d449616098d15b48308c67665d0ab0e5c2e84dd863621193985d0c1846080d191785a32cd97774931258337c174243c30fba52b2e2dbe6b85212282e84864942cbb29182572f9976f230bcd87e6c10b6088b054587a2c3e160a2b06f582cac3db232b71fef8230c3e3140cba4a593a2cd246080104ae9070c15620cd10b68955e48a96088b0bcd8268c70a616230fad82b6c1bba0a8b05c5919242c960bcb29255152e10021f0b052587b2ca495494b84008202c1c2a309916c39070c2eb61f5b056d8222c15160b8b0f258592c17960ab1066885b44a4977dc30bc05892ef092784b070a8c2642eb60adb044582e2c3c960bcb2b8c5e12e15a64b232e918ada290970859044983612a09708150fa29aa2a80970c15070a9642cdf170e15184c85d6c11b6088b0f4585a2cf5155b8b84ae85de497e60ba119049ba2c166e1fd70b5b96c2c196e5e8b060a8c2646dbe175b0445824ac3ed61ed9103582dd41aea17bd291157a2e3d8a5c48b745c7b14de154e8b8f2585d2c11160b8b052d9d88af5171e4b0fb59742ad517080104ae92a14fc9262892e8587dac11d616eb19d98222c15160b8b0b1582c6c14561f2b3f8582d741b7a0ad90f1082562fe17095d13bc8e9aade170b89338583524169261f4b385d342cd6161f3f2d85db6a4561d6b0b86059202a96171ecb06e58222c3d161f6b0f8d8fd62ba170b753c31835d29a170c0b31055d42e15a66ef93fd2878ccedf265f8ac85c200417120c492b1187a7c13ea36df23d997ecc11161f0b2ed19f6cc16561f2b0f4582e2c1a9616eb0b588230416e9620bbff99cf9490161e9f1587917643fb60d9f17db820ece8e66423047c85eba9017095d1b6f9dc8cd82272d53c795ffce12ba0dc50be29a3cc8bb273e50ff7823bc3d3e44151b6f993ca97e76afd05a287a541b8a17c519049fbcc166e1fd70b5b824dc18163bdb23aa96794156e623d3fc2832dc10760d472a725fbce1816080105c49e9ccd5e616710f38825c41ae20d49337a5abce12ba68f33fc2820ec1a8e56b33c72823bc3d3e0b611b6f9dc8cc9e76c1129199e3ce1bba5c2305a95a3ce17120ad32b5983094144a1625062487f4c1b3e1fef04779a3948ae635f90bd0829843e16168b044587a2c3e9617ab0b358596c1b961f71048a82d4c1a263946a2b9d1054e8e64365049582cac2e56088b0f458262c16360d9b042d8356c13466f2305a99708c2e457a738569858cc3fee091f06f78ef6c2cb60d5b04458262c3e16172b320a5d1ce88e6179b168495f9288e709a304618ef0416365bd50445832443c96092b1d10822c2bf67084b0f25824ac3ed616b11035826428f6737b93ed987c2c1116092b0fb587b641aea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4105e0831c43d760a3b0b93953f42cb946e7a47385e54a9ce0d890bc485eec10f60ddb041d85aec10e20c71293685aa45bd154e784c485eec10f60ddb041d8276cb2d948e78b518c92c3ea66d6704c48d4cc2f76087b063d85c541bb6083b051d85aec164e0b4706d3859742f060cf51e4482a3443260bb0b6b3c36242d4617bb043d831ec1bb6083b051d85aec164e0b4706d3859742f066e67067a5799e2f0655e4b733c30042f1209a90f508b7a4151a0bb0bd33c7ffc1bfe1f57070787b14ff4d526786ae8276c2c76332b06ed878ec3c8e16a712fb82bd419ea09d5070182af2d0cf17bb063d8376c147608a705a39f152ff4f1fff05299371c1ade73c73dd3832fc195a7dc6bdd3c30043ffe52a7052685efcdd4e1ed536139e69c131217bb063d8376c147609db05a38d722f34f0c010fff823c4557241a706a085fc4163d41a786cc82c4c438a6614b753c32d4d54e1ff12d538276c1bb61e4724a356a9ebe8e0c00b553c262418f61ed52ba354a9e18020d5d0fff826dcce4e2f27155c836242f760c7b06ed828ec1a760b47217295c9c196a1f75063e85f54157a0d41289387ff499b957278f6a93692ce4f0c0106ae85b4c2d46702736139c49c131217bb063d8376c147609db0ba385b1c3f4e0b4706a087bd42d6a0831211382632e24f0d892893c30041aba16d30b5185eec18f60ddb051d8276c2e8e16c70fd382d1c1a821ef5065085ad4ab4a42278f46833d413e65294b613c35742d4617d506c48a2bc18f60a3b05a38369cd78e0af4b813c35742d461ed506c48a2bc2f760c7b06ed828ec13b608a705a38369c99726bc79862821f42f0573c78fff87cb4fb8e086d065f5f71e3ffe788735be826da9b8f1fff067c823e4136e164d0526832fc2f7e086d06ae9731c131217bb063d8376c147609db069d8229c168e55e5316387dd4618a0cb5055e821f4515d62c7860083754c9ca2070ae63c300445720ddb04ed859ec13f60bfb050385b1c138e08a70bb382f64ce8e0cb50ff897d1e1a820d8906ea831ecae8f28870fba59d1e2f120d4d0f6a9cd1c185209a931a35cd1e1b122a2f17d358d1e1aba16d30698837c413e22db10fac82af4aa0a0ca306c485acc13c628aea4a3c3004196a1ff10fba8375462d57e478fba8c3142d6a0c8d12c95d91e18020d5d3b5087a34180616b5390187d64157a0d411a6299954153268c8ae23c21ec15116c47b1259e1246c4174479e3a878caa88f3aaf3c23832b43d3d784784ae82b4cfb0e0ba30bd187afcab7a5f8723208fc12bf0f0801357e837142f8a1f1f0bf78254c2cb60d5b04458262c3e16172b24de58e1e1b962b6924315f61e195a7306aec3d9ff4a1f56d87acc38fc143e160c8b11908c9cce3664bfaacc3d7f8c882a3a5f04d19fc84fbf6092b0b959e7ec1116098b058d8366c1ab62e2122445ea1e3f1a7a4921658fc1474be09a33b119a21cfe42088b2a43879d2990f52550f4a9abf2a90f092b049a8be1c3db1788785b085934e7c968878400825741346762304de8588c111679fb06b587b64158216d4ab83c257415a61fd939fe8330cdf8275c0a583d37ec12b973078f9f82afcab7a4307929787a54192a0dc50be28587c3dde5407292a832dcfef26e1505269aa54124e0d2706ed85f6c2ece1ee72b0382c4cc8b55607856985b4c6bf217310f858222c2cd6165b23f1832bc13da0b1304a98798c1ac632313f7e5501efff6481b14a990b2c196e700733bd93ff2e00f0b2304d185e6ceaf6085abffddbfeca4aa0cb6b7fddfe94e7ca59b305308d7e472b61f0b06459e12497f7088b054585a6c2cb60b9b2b925f7ee3db216d90fcc8be1a9bf71f0b19398b9e411160cfd19905e7ee12ba092b044582c6c64120ddca8fdc7ed4cdf561fbbc24907ee6bf2624abf7dc7b64daf616d8b77dcca0410761fdb245d55bee10765a78b37dc294c2ef25afabd7dd748c15a55afb990492bead5f735f931e152beea17670fb0bdb9b3ec18fe686d3a7290cd2d9f709f50f61836bc15f264fb91618ca046802083b36d48351c8a0570fbaade965eaa1f72d81046182b0c4f4d7f7b86ae82bd4618a7d7b055e95dee1a9a7bbab3bdc2b4cc4aa179b05898222c12a6175b06b1878cc12ca39eebebdc3004f8360d5cb6bdc2004601e095cbabdc222c3d161eab058d82cacf975597ba55d827d4a2f664bb0b5b545ee449e083b0fed821ec1a8e0dc704138329cd4f60b373db69140c3d2a3caeb53dc3574c976671b3db691db41a9a092706938376c2fb60bfb0ba385b1c11760c070bd39d74cd3fa46b90f7a824dc3d2a0c95069b9f6ec3c6e5bbb057a8c314157a7bbb843e85b32b7770c0106ae82f542faa0abd06a0824c471257dbb860085b4c2d4608b906cc85f64ed763083050c858642c6e0d39049c8d31417820d5105ea82fb43f861fb305665daee125656bb8445822ac3d560b1b0bad977f2d57717f90b7c52aee85764c65055b54aeee372083b3aca50aee872a64babe5ddab94ca055cbb8bca9dac2d9770c01065a9b9647d523048b25ddb6a486323caf041d87a5491770d471c099140aa1770b3105c482b4cf3b60d6d0fb687fdc3efe17d32d9d82934ea8a0dbead9dc2d3412ba0d5d2ade8893cd3fa083b0f4a832541b8a17c50fed8351c1b8e082706538247c1bde7ab906df8c91cc87635f9053087c2c1b16088b05c5835ac13d60c9b04618377415aa7b6d23b685df42fea0d27055e85c442fb60bd506039a91415e9643ba20a90d941256088b058d8366c139a224f34fe820ec1b8a17c50fed8351c1b8e082706538247c1bde7ab906a690d941b7e0b2b0b9587b0cf99674730f458262c10b60d5b04d189edc2e4579db85c482b4c1412601b06ca82c54192a0dc50be29d66c169a224f041d87f6c1a8e0dc704138329cf572455b23cd828942c4a0d5f062487f4c3fde08ef06cf99d6c882a43653a39824ac1656088b0f45821ac16360d9b042d9bc8c134617230589821641b09675b9afc829842f421f0b064585a2c11160a8b0f4587d2c2f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b04ed82d1c1b4e5e66a767c5de48d9e4c1723599ab3a8d9f1e833c24907ec982d6acfb2c7826fa959f0c0106ae825541aaa0bdf0b1f85b7cd70a0cdea667c5e241ad2176906145933e3ffe1fb528c794bdc117217bf04c19e45cfe9e20953adc5fd3e16c26d8f39a79f63a9e9f17890bdd821ec1bb6083b0b3d823ec13f60a0733275cd3e2f121fff045694e3cb38a4b072a0b9bbe456d21eaf32fc82ac411f217511adb9a93c131217bb043d8376c1076167b047d827ec140e17673327c279c108e0c29057293fb2d49f08010bc4825743ffe4b8f058f8f9dc743e092b069582cac3e56088b054587a2c17160d9b05b58216c2dd609a31c80820ec12f60c290b9482b948a963ffd0500825cccd120b5d0b9152e3e2f120df11f5a54e3e3ffe0cc50fa29c2f2fb1f6ab33b919412adb1f1ff30405830541c2a750ab2c7c7ffc1b460bff06ff94bdcb76e0a7eb8c7c2d848649518f8fff85bfc13fe0e0f172c835badd1f1fff0b7f827fca5ed568f85a69ea3c13065616bd47c5e242da67e0f041283494164a17770b2787e7c3cbe095f0baf82ccc3e660c0b0b419543c9e1e0b450f4a85f141b8a0cef040f9e21c2e6e5b0f37fb53c3e8e1e410f05cf832b4a2d1470fa187832b4d4ed5b0fbc248fc14ca1e5d8705038d8643f5d430fa97b82e7c13da40f70f8e8a86c10b9550f85d09443aca1f5d870fd7858c414f21fb9061182664e845510f8f62832b4d615410f950d89602fc1f46f73ffb956f41306252f04ae9c83cb41e16dd30fb5683ef0ee0a4f05679a25ae41f095d04ee947dac41f080104ae87ba413d20de9052782b3c186e1ec52aaa5103e3e166386bc07c5eec14f60ddb0f1d8229c2ece0b671eaf5003e13da5d16bffbc2e84139a43f6b7fbdea1cdb0d4ff796d38596ca7ee7a62b3fbc300410f616890f908202483ee1ec1120054fde11161ecb15b450fdef0ee0a4f056785f3c145e0c0b0b41832b4d12e4e9504679e3dc1c160d0b27bb547de55ee5ef6b0fbccbdcbded41f7860099c5417c15ef78b419006addef777d352053bde13067416bb7bc357415c628d70b6651bde10860b0f0fe78597c1afe17ff247b54bded88e3a59058d87c6c1936088b0f4582e2c3c960dcb06c59a3daf1ef09f504f69badad1ef362131e1523de2d060cad2f0b983deadda0bb6a07bd3ddc2dd2094f05a79e1da9eef080104ae9b5dccaee1ee904f48293c2c9e0acf0be7828bcab7a1683065682e84bed16d778f1f85a0c195a1ec5117b595defcee55bd041285ddc3f3e1e5f0baf85a0c195a5e17353b5f9de17424a77041285ddc3f3e1e5f0baf85a0c195a75d7353bd5bb42e6d4a77860085b4c2d66176704738376c107617bb0be387f6c1b8e0d4d15c997daaf0ef1683270b561de1aba16d30f218350c64c6388d0563501de13b60c3b0b1d8376c14761e3b0f2385f1c178e16a7355c56ede1aba16d30f9e822f41b460c630b318375c191e162f05af824fc11fe0bff2f5b826fcdb7217c70fe38376c2fb609db0fdd8ac3c1b115eb78b419045add6f1e833b5b53ade63321774bb5bc30042f1216d32b0b964dc12da0ced057685bb42eae080f0b678273c2f3e09df05ef82dfc2efe0cff057f85b2418ba0927069382c9c1bb617db041d8276c2d8e08a7045d8331c3f8e0d4715c983504f26e08bf06ae914dc166230b104b7824c471260abd041a83034101a0bc304a8514de9fce1eb6bc9bcac3c8ac95937860085e24cfae0a410b208384412220d11058885f24182e1e1706cb87e5c16ae16d70f6b82f5c2fae4237052b87b5458214237ae1b93f9c3fcd5c3786ae8c2c43e2e25812b4289584124e0d27041d8376c2fb60ca705038331c1c1a0c0d0f3e82af41146098d048195412cfaf76d7041285ddc2c9e094f054f85a7c3f3e1e5f04af85d7c3ebe79d72aeb8267aebaf30b121925575e8bae4fe70b9b5175e195a5e16bcebc7974124e0d2705938376c2fb6083b04ed8271c114e1fc706a39914aedaf0c0106ae9fe5c90ae44d7286b8315412aa0d55057b8353c193e0ddf051f834fc19be6b8506f092b2c116d44d786ae85b4c18c6166304df9ef9cdb7150d7a5ab9bd5ceeae082f0f1794d5adeaf083f0f1f94d5aeeaf401b3dab94d5cb6ae0abebdabc7afcb6af45d90f629d95a96af16e936ab85d3aa6af43571d1487d3a86af5d173aab8237cdaaf45d9295d89582eaaf401b3cab9455cb2ae0cb6bcabc7a7cb2af55f922ec87b1418165afaa8abd695c168a0dc5372b9395c3e7d6e57ab2b9395e8bb276578605947eaacaf09f70b0f8302c90366ffaad2bda7f413ee1f3f0f2e89584e3720d27041d85f6c10f60dc7041385e9c511a653305d087bbc198a73e4a42bc35742da61e4306a1971542d7d7f978600835742da61fb52b4b834f4167a173d04218250c1a860b43058787f3c2cbe0c3f06bf85ffca42e30b105b789604901a092706938376c2fb60a070b638271c3f8e0d4d15c9835041262550504d082632ad2f080104ae9825c2dd21ee904f4837a417d2087705278353c159e17cf0517858bc1a020881344b832b418161ec51bde5a25e168a6be90605832b49ed1609784ae9945c18aa0cf705a78227c3dbe083f0f1f824fc3eba5d170f9b90c5c168a0c0b065688bda862f2e9905d0939e2ba2f7f85250b820ecc52a1e951c805945ed22e4e16a28bc30242d117917a1658d8848195691786d18323c16be08ff05ff9045e195a6e172f0bc7b14d9656e17ab7687eda9c2f0cad200d5d85ee82e26c4ab0bc2e243e920cd704eb94e22b42f085512ad85dea942f6a41182387972a42f0d5d0b6982cf43c860d432cba82eda982f78170fdb5d05e16624fe6aa0bdc6ccefcd64178569825947325781786ae85b4c18c60a630b17824fc3fba163d39f3826fc2d064fe786569adf2efcf3f052b8355f9e1bb60927194951f9eff2a0a7ebdf3d6e543f8d5be786ed8276c66954be78bc182bd2e7cf16a3237387a541b2a0dc50fe28a20410761fdb05dd821ec1a8e09a70bc182bd419ea0a89060085e243d42) (ReplayFast.packedGroup 6 0x72ffb9bf9f3fc132a7f7f207f5f3fed9fe40feae7fc33a4d3f96cffbf02969e4107673ceaa7fc5e2410520ce9387f82c2c3f8a566d2d3c5c3fe18161e83235f583fe1816467ea07fc302cc6fd7f7f8bc485b4cfe4608ed0f2e8249c164e0ddb041d8276c114e0d473e2a5cdfe2fe60b0b31bfc7a0c8cfd437f86ae85b4c3ffe1e4306a1832cc156617dd051e87bfcc2fe22410b3d8376c118e3262b0bfc5a8cb0ee0d950fe29b9fed79e480d041d8351c134e5e66a33fc5e242da67fbf0476833b42dda0a0f04e782f7c90fe0927069382c9ca0fe0ddb0bed820ec114e0cc706a39246a90ff085d0fca87e72a0ff092706ed8276c561d7fbfa1df831542dee0b4f044f82a7c3dbe083f0f1f9937ccb7e0ae90bbc87cdc3d8a571ea1dfd1afc2dd20a770b278353cc9be58df32dfdc6e4ff0a5f85041d8351c1b8e082706ae827b43daa766525ef87dd44942087d36dc878b41a9946bfb8979f2fc104a1e970fbb8793c193e64df0674928baf97f64bf0bcb87bdc2d3e0ce90f629fe7ac97f1ec5285f8275c151e1e2f0baf9537cf1bd50bf8bc485b4cbbbe0d2505928265c2eee08f704a78797c19d21779341f85cdcc47e0c0104f687b54d47e79d706ca85e54d84e593f057a87dd42d6a407706a0564fe18021e4705a38376c147609db0503831ec1a820989065085a842fe208f10fdc8207c834e1faeb51fc7c74196a085d313c87dd2c47f2b0f04ed830ec1bb60a3b0be38249c178e09ed0f6a821743e3a30c8b41fc3784a07e1795362a540fe807e0d95362a500fe18021ed52bef87dd4d19a5be7115c55f7e3c8e0d4706ed820ec13b616bb3d8652f7e1aba16a3186282bd4157a21c30bc15777e2ef20d5d0b5196b7c2c2e0c770b3b820bc187a093d0f6a95b7cfdbe1f95376f94f92fdbf16a33fc29bb7e10760d4704d392f9aadbf0de1051b9fe7c10d2735ead6fd0b7ca5be0a710b879337aa5bf0ce93aa258b7ede3e73eea16fd737c2e1e54deae6fd537c14e24cdfa26f82ba4ef2954df86748cabac9bf0ce924175137e8b3e0836bc6fdc8bcb1bf1f9529f2820ec3fb64544a86fc27b43daa0c0d04638331c158e0ddb0bed820ec138e08a704a38209cd5720af4a5afc376c118d735f860085e2498be0a410b208384416220ce93b2f82e84e7ca0a4d0f2b9057c6802207d069385f6c198e6e5ea0afc5d9c1bb608c7372fc27b43daa0c0cbb2fdb17ca88a083b06a38371c104e0ca7292f9aae4d4f1525f9a0085d9c1bb608c7248d5717e3e3a4254b62fd7c7c3cad4c5f860083574c0be485f04aa8355419d27ab325655217e19d2781b05d09cf92c0bf0a4d06749fe7ecf3e16df2a2293e7e1076779f86a38269cc0a5679fadcf8333cf73f68b9391756e7e1aba71b93fc2820ec1a8e09a732cf830f4127a1ed52acf832d44651559f8b519be52cb3f2b0f39175167e1802178905b883724102e0a770b4782eb419d26a9f0b44821ec1076449f15b496a7cf5f6352132d256a7e149a492eb54fc37142f8a0b7704bb9206cfef26ffb052685fdce65e544505d0820ecb88d449f8b4485eec10f60ddb041d85d9c164e3401103e85fdcbe3f0a4d3d595bc7e172a17950f4a9807aae3f1fff062a87e5c19ee16f705a782a7c13be17df061f824fc19d25d1fa68f89bdce1dd4d1fa40f87cb48a3e0d9525775147e883e491f1c818ac3cf435491fbc7b8893c10761fdb043d8351c1b8e082706538ac3c18020d5d3db691db4fef609270bea9c80c17aa0ddb06a0833d4157a17470b63837f43dea55a505445107e149a68b9218c94aec15bd481fb9f785e543d2a77eeb00fd5fbc2c2e17972b0b8593418ae77ef8b369a7f2afdf69af0400825742dd2446eadf7c3004d4da542306a05cfbeebde16e90b0b859dc169e746f200d937be2cda1f4ebaf7d07bc102e17972b0b85934149a0c570b2b859b4a88a68b92aa2507be1002095d32b7955bc18aa16550f2a85bdce1de166d3e7794bbc15dd4aef984a9a3bc680152efa27783714c9de0c1ebe77c5f14e132089507058c254f75e2b0eb277c820ca1dd44efb4fe8d004ab7a68ef847388a24561d70ef920f88bdaa1df0b89181282c4c2cb6095b044587a2c3d960a1b0f358ada4179a082d048e822a411e208c90452824543d0a16d905d09856460820a88aab7d45bc9cdd656f8400825743dd209e906f482fa414ee486ea8b7d1d54d35e0dc50be282ddca82a0976a737c30042f124c6f05b8829dce8de0df70b3685a242f76087b06ed820ec2ece0b271a0091db298df546f34d75d1be2c9a6cb2aa37c200412ba446f8f74827a41bd20be92437c353c1a0208813fd7581be6bf2522ea037c7b14ff5f37bd06e285f14d7d2084f104185e3acf5f1ec517769afa2f75f16d304ed87f6c1bb6083b0bc38239c680226f4bed7d585ca26a164d273685f9aeb5f65af36b6909b2cb5f0c4d056f9a1b484d959afb5be87f5ad35f1fad200d526be19a6284706ae85a8c157a21c30fc157abe1b4a67f6b757c5e242ece0ae706ed878ec124e0d7b1a9456abe181662af29579c4bc855d52afac97827dac55f592f055f50abe1802592f0f4f87b14e7ca6e15052697f94ff0a083b043d8371c104e4d2f0b0f97f8ce65e1eef0b4487c8483ee09c134dc830042f121ec1120085a241b4a2a2ab997c2b4c8406645b07098344c3c661f433cfd534be180216890f908202483ee09c134dc564be2c9a568eb497ce2c4e31d492faa2285fdae25f1fff04b68255c16ae0c0f0f6787e7c3dbe0ddf0b3f835fc11fe502f261787cfad45f1e832517c7b14e45f66fb200d548be1002095d1e8085b6412321e191ffb530be3d0635e32217833a48035442f8f628302c19d232af28fd520bee3722b0eb817d47ec8035502f8fda833a49dee16b70fbc859349f9f1fad2b475df3ed3865185294282ac487f216b0ade7dd3741ab96bcf8bc4825eca79d73cfa9f29fe12a79f0b2729f289902879f4ecf36e79973c14fd6dcf862682934137e73e70fdb5973e982e164d04df8294c1b1216a30bdd831ec1bb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaca10674abe83df431f794d506be870f420b97047b8253c2d3e1f5f0fd6bd6842e6e1f792c9761e862ef20c010bc4af6856b420a7105b88205c3eee1f0f0b4787eb4195a56ed3f36820dce8de0b453cd66f6861b2ecda1065695bb583421fe6e6d0c59343fcef5a1865695bb36b43c2a14750b168415ee0c9f75507168713421e4f0b2f93f3c2c9a0c4d059b8367d5d4256ecc4d0faa8418ee0b0f5f50bfa843faec52160d0c7b1416c27648ff50ee484add9bea18b26984543fae59af5750c7cb4f0fa400ec750c585c2f2e0ad72b0b9f6bca26a164d0f969c6e42fce6a413c3e9321b3543164d34977aa8765420cad2b769a6bcd25e0bb6d950c59343f5aa2a10656983db45437617200d70a861bae0c8f05af9045c2c9a0cad370b7b2861b2a43ced650c27dc18ae16bf06fb87d3c19be09bf04cf8295c3d3e0ce95d9082cc43ef29721485087a55a1421f2d129782e84855dd0a18f6298b7b21431ec52ab787cb5ee420dc50be2adc84fb0e161f0f778293417428f21aff19ccbbee43fb211f376dc86168a0dc52b2b65c861b2a1ec52ab787cb4ab7afb2185d096abb76430cb70bbcacc842f2a1ec534d787cb4ddee4306d990e0c84680208e7041d87f6cd4825cbac190f7484d35e1f2d29ac77486168a69af0f96976a4a88dcd21dc908794c2cb6095b14528222c3d1616612207714863e5a52aec290c2d343e5a7a8edc90c7cb4ad1dd921a1bf821fb32431fff5410826dc6962164d06b79ba3c2f7e1fc53c4382055dc421eaf047ca9884134a0cc505f77b886e36636213be782c6c3e36088b0f458792c1b9642f8d310c7ffdb0420b613ec787d14198a1f2d058f82fbd8442083b06e38209c1ace8bc16e1087e54c99dc22184bd8211c11ce4ccf37f6770863fb60c870f438371c104e0d6745e087e54eb72090b5c1087b8c495e5bef041a8ce6370435eaf19b4760863ffe1f650fa282c7b50431fff05989adf43e5a81410bdf87f15fb82ffc13adc823a56f81ffc18bb38239c15ce0ddb041d878ec2f761fdb06bdad9036f83fbc10fff87d14198a0b1f05f79a904c179fbc184ed830ec1bb60a3b0be38799c178e8bc18fff87d14198a0b1f05f787b8c3ea649af06c9a8903fb831fff6aa0829d410ea08e950e085e542e2a0cf9057c835bc3d5e6ff504958222c16360a9b04ae9e99d5c826a4104ed858ec1bb61e3b0f3385a9dfe82b5411cd5687077d8275b90473982c4b799bec1c1a087ffd5c82a34104ed82f6c3fb60c3b0b1d8376c2fb6083b051d878ec19760b7b04c385e1c118e17c705d38799c2dce0cfb06fd8381c1bce17fb05e385a9c9e2a08e147a0835bdf182b141193087abc143a6ff50594824ac1a2a088b312e82c6c1536ff40fc60c5e243ffe0c51042887abc18526ff504958222c16360a9b7fa087d4c11c61ee314b18c96bfe83081318af926bc2d7a3bc13cfd972f413f98f4186ae85b4c2c62bd410fd893fb410aa085105ec98974503e1fb9040182bcc62be0abd0fac85acc19a60c7d63c0830745161a341b5208e21d410183418b3d97b3412f5bd418bc485b4c1a2a0ae50b72830a42d660a1d5ec06d5062efa21d8eaa0c23a43ffeae413adcb4e0522826a4104ed87f6c1bb6083b2a0b82dec3d5e0c5158a0cc984e4ba2adac8a0c7ffc710e5417145a87abb02830c4d3c2487f15ac821f953adcab90611ce083b0fed9a9047201b641b520997fbac831fff04e6a8e05b8821f45066282c7c17de1ee361209a90413b60c3b06ed828ec2f8e1e6705e3926bd44830d4d3b7b709061aba0d891617978f4f01ddc41e9c087ffcd3d254172ec387abc1ade163140209a90411c209db05ed87f6c1bb617db041d85eec2f0e0dbb067d837ec1c0e0de704bd8239c9fda1f6505729145b00830c010bc48d6dc710e6ded06d882e441a822eb506148e40413e2083b04c48239c9e9dc78186c9820243ecacb8135208d6dc5336369b1c3772e0617b639ab0bed85a1c5471d3818fff82be4a82e1eaed1c0c7ffc197e0c4d3747b74037b0308e31e23926bb3b031fb55ac0a96059b031fff0bdf94ffd3a01b58184fa827353e02c58152c0c33a4e05dc5818fffaa2043d2a0995058a83255460209b7618087ffc1b8a17c5058f82fbc16269881065d82aec2d760ddb0bed820ec13f60bfb050385d1c2d8e08a706038351c3dea46c36140835bc2cca0d99764087c2c191644153b5d8222c15160cd90bc5831ac1a324f230fb070a061aba16312de79d91c157a0c7d3f237b20610020c010fff822e41b3217d93b5d8336414321619068c87abc2f0209390fe097d8331031fff18498ab1b51031fff4180b8c0521023887175aa820321031fff057c8ab1b41030c010bc4821c418e20a3104188a7a33e0309db05ed87f6c1bb617db041d832ec2f760dbb438087e54a7ca8300c380dc0bc1b121e950fff83714163e930104db821c4146208316980c30241511930185269bfebc60309b75180c2934c3f5c301fb00a640306031fff043497c7dba0308e904db6740613eaba0104e6b04041aba4ccf0b3d825ec1bb6083b0f2385f1c1b8e1ed5057a95dec97bd99018b569008c75e247550ba982d4cca320a130489824ac11162182e080c36242f760c7b06ed828ec13b60b47060087b54d84e35c8fb00ce3c42d5a1ecb04458596c2ea60b5305098244c6c05ba018f4a826542ef2ec0104ed8376c19761e830fffb88042f8a0beef100c7ffc9e2a09b723ff8ada41b8a0b1f0589b1003d8031fff06e285f14163e0bef0f41827341626d0017000b1006fef2645b1afc87c2c1116166b0b4d8596c12a60b6306b191f8c1385d001f00091ffc56d1e0018fff826dcb7fe083b06a38329c99720d5d0f6a92f7c10fa24aea3ffc7b2c74ee0dcaadffc5aec12f60c0129d285e22a7ff45ff3adc977fc132a61feaeffd499cb4f26867041d825eccbff4ccf06c4517fe2ece08e706ed820ec3c8e1fdb06539f152c3ff1fc529339a19c1b115effbb7f9cbfc153e4afebb7fc593c2d9e40ff05859fdfce79e09952b7d52bfea9fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b043d87bec190e0d4706b39de7c2eea0b0b0fe28340cbfca6a952b428349c2fb6177b31899224c56d20dcb51f088de48ffe1e8b050c98d4c2d167bc2d618d5c0c116dcc319a009b6a3186317890b69823b419da487eca18c35742da6094305a182dbcebca0bb6dc18c30041aba1fff0ff482064122e167704a78273c179e0c2f0497a00c5eac24deec018f3744168a1e9504ca83654162a0c950fe285e2566c2f5610f4187d3dd6c2d8e1051b85f141b8a0de10fc78313c70264c8305c7836648eda09270b938376c147676bb0b3d87aec19b208710b0c828c4131e2a93061473747f3a217950fca82c2deac21f4f0bbcbad85b1c2516b051b7e74614a6f5610fa7ac745d6c2d8e1051b82ba41bc26afcd8e8c25e43ef2cde10574828db43a30c010bc482dc43d11fed185d0830042f121fff5a688384412220b110be48785c3f2e08d70585a9b461bc20ce90ff3b63843cae54452b42820ec194e312b2511835742da6acd14e6882af43ec609d50b3e85acc141a4b5f0bb3673462da616f37a686b3461aba0ab5040182633e9a30af306c66d3462da61fff5c6882c2c12160a0b062f9a3bc2d65b8d1ffa8ba3442c9e4f18f468f2344153e5cfee468d3c64561e0de106748276c2e6e0ddb6c708249c4b020b9effa8c7ffd66c20dcf062f85f7d76a230990bad8236c11161e8b049585a2c3e369311058f8fb64ca05bb518fffacd85f4a22b0f06f0a4c441a063ed904ed82f6c3fb6163b19959648c136e0b1f058d85c6c3e36089b06ed85f6c10761e3b04098222c15161e8b04c585e1c3cce0cfb06fd8381c3d8e1e2705338379c12f608e70b53824ac2cd617cb06358372c11b60bab06699333c56d2ede141f082fbc1ade47e30f57823e42f12a451061482b941a624fecfd28c7ffd34a2b2510bdf669463ffed8e104db8378514a3b3610686a760364a31fff59b0b3604561e0de104ed87f6c1876163b04db8376c10760a3b0f1d85eec2f8e097b05e385a9c999eff90d228c2e242f120d5d0569acd8419920a290464879942de235010f19825cce9a60d9d062985d44156a080305c67fe47ad221ed567c882875f5220cb5186473e462f120d5d0fffacd841852ab91065a82ad41a9a0abd75c882fbcfef2732f72c87ae462fc616ccd5c8e2e44183aa990c5c8c5e242da61fff06f0826dc561ed69104ed82f6c3fb60ddb0bed820ec2f761ec704bd8239c185216b304cea9645cb233169058f696462f121fff0b44823c42d520b8d20d38328c1adda9918bc487ffc561e0de104ed87f6c187609b706ed820ec147617bb0be3825ec178e0c292667b5a44199a168905f883533ad231fff59b0837142f8a0b1f479082fbbf52317890fffacd8415920a1d5048b3c45d1220b1f5a08b3604bfc617690fffacd84561e0de104f0b844413b60c3b04db8376c1476732f05bd85bec3e0e170705f7837e41b4a17e30be282c1475b61e98f448c7da4ff0a083b0653b424566c2dfa0e848c7ed49d6e25f755086824618020d5d0fff85d543fbe1f693fc2820ec104e0ccce788e1445b622b4110fb49fe141076087b06e38209c1b8a168904049a6e3b6231fb5598887da554227f85058582f148b71b311d9b0b74459b0193119587a1f843fb608950b4a85e541076c220ee88c5da4561e0dc504ed830ec1bb60a3b0bdd85f1c178e168917d3820241a9985118409a504594221fb55508acd859b0217695888b6845c221b111c0888254c3cc6e11195878276cd4461eccc088c7ffc2cb60d5b04458262c3e160b1b0b958b764fdf6522f06b782fbc3d5e1f6506d28271411f25a171d6d768462da617b30679adf835423b361285f7284768221f693fc2820ec1b8e082706539a6e41aba16d305c985e4c157a20c904f185acd27c224a104968333368231fff7ab0832fb28230bc506c98264c2d2658792b3c8e7251022224105859fe141076231ec408f3f85a0220ddb6008740461aba16d3045385d9c8771c0118f2385f1c2eea08cd12fb83534154e0a3b05e373f863ffeb3614c90832fb6fc316d30b5185c2c2d66392905f371f8614a6cde0c3f0c5b4c561e282f04ed87f6c66560ddb041d85a4c3cce08e7184385acb27c317672bf39babb47c30dcb15388df6307c30d990b328361411b26abb048a7b7861aba79c30b697378756c20ba167b0b1784113e0c9f7ab08cabc3d3dc5e184008302d53c20b8106a7bd584a132174ed4f0c257415a6d6e10f6e820cc13ae088f069f85d7413a6f5610f5fbbd842f6e1f790f6287a0d6dc20a4d207f831fb6dc3b36127fb75b8612bafae1056e828fdeac232af055f7eb8709c2cb616670bf38539c2a2e1046f82b7ce372177971709a9043e6de2e18b26afd8345c3f5610f41acd855941fce1840087a05eac20c56ce70eb3843d06b4e0d670c7de531c1cce1840083605eac209f6da70ecd85bf421f37046f831342ef25b58c270c7ed4a1324f9f32117638766c2e360cc70ecd84149abf6131258c78c16361f1b064d8222c3d160b8b0f258372c1b1663c2dfb0c257566c21f5d273c7bd86f2b22289321173d862dd21617063b8793c169e082f0f17bd5843e9e17790f41a6d841bc20a36cdb0ecd85a6c1eb61a07f8333b56c33669321172d8618aaf561066f7cd8613ea5efed9b0c2b3ce25dd361d180983fc199de3618526a8c047db20b1b0f8d8326c11161e8b05c58792c1b960d8b357d7d5863f6a080104ae87ffc18161683653085ba43dd209e906f482fa4142e1e17043b829dc149e164f06a782b3c2d9e0dcf0be787f3c145e162f06808220419d2d661061b87de42c9a852133d77598616621779633087cb480ddc661d53083134119e71b935209a1b4c41e4334d530e148480ddca6184ae82b4c3ffe712f7c308368c174617a30419828cc13ae0bd7044782a3c3c5e0d3f067f85d7413a609ff0674b11842f6e2af735be711863ef2164d66907e186641280617030a21841aae741777d087adb10c31fff6fd087d5ddf424fe704db781863ffe179f6fd08217b00c31fff04078383dbf43) (ReplayFast.packedGroup 6 0x93f42a482ba58a921fb5137b88bdc189a0adf2a169d6bb8a938149046f61527d0921f36fca4fd58592921fff0fef858fdf0920cdee4a4fc5242efed448f8a4c7ffd66c2be49048787c3c1bee44df40a4c59b5fc930de155046f9263ffeb3615724ab284197dae4986ae85b4c3ffef2490f218250c1a860b43055987bfc2cda0ce9552483784561eb04905db6a927b242ed0977c4ad823e4939c4906ae85b4c3f5aaf8955048318c2cc60de11587b21243f6d9c498fff837fc18be1e830436aa8241742fa50ea24c2bfd489208bef224e7c24117da44986ab8203c2f3eff88fc24c315410ae1ef7059fa5223d093b3612b8f6a126149ae888e424c276c1bb6d8e123f36c12613b60ddb6c708231c64c6087ee024c59b4d172aa08ffc4c7ffc141e9f090f3f67e2619d26a04f7c4c2be57211af89f498a09c39f131fff6bc4832fbef131ed759c46de272f12d789845faae232f1356ed63c487add5711c7898fbc85934ac2eb36105b09012cfb1deb89fab087a7b5713f561055facd841816dfa0d9c4c30042f121fff0520859042fc20e11048883444162217c9060b8365c11ae16d705eb85f5d4b12f56105d68295b4b1317794e44bd58414ae97f105d0aba241616ee8949d882d14198a1f45064b85a5c1bc259050ff3820ec149a0b270473881f43cadee8984caa9b435d130c0b0f62b522566c2735f15b487b2c1b9647ff51f088de411161e8b064b87c5c1432092b0b4587c6c2db2606f3de182664162e1697047c826943eca09391d3087ee33913f561052baa8241742b3610f629cf95a9130de10ff365226175ae930f244c27dc175aaa09067497b4c3fb6083b0473b30c3d113178959b08302dc1120bc90f87837dc2cdafd08f044ecd85011208bf6fd0602279612ef090bbf82bfd3e13166d41387bc263f5aa5097d84833a5ce12d8e17684ae8259c11e709d9b082e841bc2624b05db7ec2766c2f931550482e841bc2624b0fdb72c262f12b3610fe487b5c2fae166d780482e841bc2624b0ff37f42754120ba1312583784106ded09e684b6384176dcd09c138aa824137df5098fff87bfc1bfe1e7f7804832fb4a131fff062f8257c3ebee0f0dc84c5e255212264506648a9a352130c011849832ec15760ddb0bed859ec2d8e0c07348a822542d2a27c50b9c835043f2255a51e44738265572d609057cad8263d8609aeeb04c7a0c7202083b4304aacc416dd86098b5d825ec42e9ba098f4a82c543d06ab314a186a8261aba16d30fffbc0241b460c6305318598c11660dd70beb8323c2d1e162f05af824fc17fe1fdd0b1e837fd90121f790674acd85b1c20a7f6c04bb2842d466e7eec04c2c2cd79e083b04139b6e390131fb705749e05be0131fff5ff8820943d2e0d970fbb8293c113eabf1042f6ffc612ba1fff4bf887b7413ba09d705eb82a3c2ebeabf104ff65fc612ba1fff45f882b742dba0cd70b6b85c3c3cbe16ff55f8c302c19d26a2ec5f8c302df6e21779060085e243ffea9f1062085f841c220911058885f24182e1e170fcb8235c19d250df0f2bb63843fce17b1352a832ec3d760ddb051d85d9c2e4e476cd4f8c7ffd01e291f107078243c1b9ea170c8f8c30042f12faf1053882dc41b920a770b7bb3bc42fee0a53207f73bc76de20ae96c70820db6de386f106ca8d0042ece0ddb0bdda87430de3fd7105447ebc61002095d79b0b83c419d2c4f10f74827a417d208cf327db29c4149a4c7159b0b1f84168a17c506e285e3c109e1e83066c824ac1a56088b054585d6db4e2641714f7713c772620cf74478b1f84168a6efb6538acd843d065d1ec478ecd843d061ec52e5d9347d94e1e0f18bbb8593c153e8270c078c7ffc102e09970fabbcd842cae0ce94bb887a0cac2e0a4d2e5db29c32ee3a7710f419585b4ee3165705269bbed94e1fb718fff825e4172a17950f4ab4dc42fc2081704cb8f2bc3eadd3718bc487ffd9ae20dc9048783625fae317bb043d8376c10761767059391db39ae31fff4b38b45c43c2e164f06e7acd8414a61ec50f419afa4cb7e092b04678222c3d861e8f0561823e44f5e0d8ee8b8c7ffd02e208d750b8c317c2fbee270c0b8c30042f12b671070882c443f2e50df0f2bb6384d62a1fe6db38e09c4153e3caecb38c20043ffe098106c08305c2eee6a2f0707769c615a6b3610fd587d6ce88dca71861b87cdc2fce1fd70bdb836dd04e1e2718f628302c3d068a50c138c30042f1216d347d8823b42d9209c9045fb3ec518620927069382c9c2e4e0ddb0bed820ec147609db04dd822ec10f61ebb57d8827d5b1c21eb70574836243d2a0dc50638821c461260b5105e0820c4d47ed300d7d8d2bfc177dcfb1a83fa30c31f6317890b69be4c41a4a0b250f6487ccc133e98b171d882e7c95fe70ff0585a4ec4168a1f4506628207c765e0ceec9d8c7f15fda1e3b184fa829342e6e0ae906008378595621e9506ca83715b3621f815558832ec2d760ddb041d8276c13760d472e239b2ec1811d9b18600bfac410e2083106a08276c17b60ddb0bed85eec124e0dbb05448ef0c1811feb18600832ec2d760ddb041d8276c137617470b638229c3f4e087b06a3835043dea0a8923619b2ec58b655a52641ae2c355632745799872ac716620c0139ba82c2c7202083b0b5d831c410e2083118b5830041aba0bc106c485eec18f60ddb051d8276c114e0b47236192f7c3eea087d065a8a2bb71630d5d0b5194a5331630c0b052987a0c19d2853104fab63842e6e0de1659887a541b2a0dc5559887ebc74321631065d85aec3d760ddb041d828ec13b609fb050385d1c2d8e08a706a385c9c3dea165d2ddd9f91b5663b361499872cc766628b31857cbccc63d86172ed998ecd8546629331a87d95aec2f35a3318fd783004743216312641832ec2d760ddb041d8276c2e8e16c7043d87bd413125c5f0b509b09c1a818531a07f82e7bf2630c0b5c98c33a545c268b935177a4c618020d5d0fff825541aaa0b550b4f82f7c3fbe0841041e8337c19d2b3615618b63842dbe4acf38dc9fe141742))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc4298fff85f84102e16170fab82b5c1baea8298bbcbff239053177976e4620a62efe177948146c0a62ef2082f5c18640a63ffe17570507879fc15feffc9ebe48355c101e16cf04ef82f7c16fe0cff6ae48260dc891d7c98400a1f24170217cf0517bd7230f93095d79e487b742ebe0d3f65e4bd5843d7dcbc98fda8b78dcd91f3c98400b8f243d020cd77ae478f2612baadc9056e8797c147e0ce97ab0b0124157dedc984c1b57235b9308015ae483605eb931e836ae46d7263d06ccc8eae4c30042f121fff4c64bc3257d920941053882f24102e0a77048787c3c2d1e083748e4bd5841bed91c98fdaaa1242fee166d307f82c2d3f11bec98fffb1b242c9e0d4f0b678373c3f9e162f7ab085d3c2cdae6c9d504833a4d171c6c9dd6482b5c161eccc8dd64c7ffd55921f570707b3323559382c906ab8203c17be0aff616487cb56f121fb56a2470b27eac28270c164fb3242eee0af70647bd585c911ecc9ec64bd32599930c0b0f62b8d23e99309970bcb8375cac2e17e70526859342cae0c57326fbcd83b193f56158646632618021789062087f243c2ef788f864c302da191b0c985d6b3e23a19316d35064832cd7e91a0c9dfa485b3c17bef5616a246fd263d8a1fff6ba4bed241a9e0dcf0fe7bd5850292174eeba4c7ffc2f2e1f57056bbd5850292fce0fda4f6d2415eee348eda4c7ffd1692934971a482eb41c1d8b49f1a482c3deac2fe4949a4f3385c6931fff7ca4831542dee0a9f04ef85f7c187e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf329062087f243f2e1ed749147cca63ffeed290b7b8243c2e1e0a8f0b36837dc1306d5c92b7687de4106ded298fffb24a56a520da35414827fb6a531fff529485bfc2fbede28d294fb0a42cdaf561055f87a0d6f11d92986aeb10a56252173d6494c210c187e17ff6f146c4a7225209cf4414644a78252e12985a7878bd6051c129cf1485bdc2e1e0a8f6f14c5de5eb919e298fffa18a42dfe09ff0bef87f7d645209b7641487ffdea120de1065f618a7c452d2295514824fc3e6e1f797fe46a8a750520da305ff87edd64531f797ae4748a63f2e92298f41ace23c4530c014e14859043f2eb38904c1a052414ad9c29d614bb0a6127ea828d614c357550521f3d06d182ffc2ef2d5c904c1a0524137d) (ReplayFast.packedGroup 2 0x3ffe84a90b748785c14ee0a4f06e787f3c2c5ea828c254c2e243ffeb0a9053883524182e0c77070782c3c191ea828d854c7ffd4e5208250f4b8365c3eee1e4f044f8327c2f3e085f0b2f82d7dd7121fb5060587a0c3d8a166d06749ee7b4e53d9290f96aeca42c2ee128dd94c30042f12))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b74 : f 74 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 109, 113, 121, 148, 153, 168, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 60 ||| pos 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 148 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h148 : (2 ^ 148 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h87, h109, h113, h121, h148, h153, h168, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 148/2=74 by decide, show 148%2=0 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b74 : CertH5.Sinz.extAssign p w 74 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (74 : Nat) = CertH5.slot 9 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (9, false, false) (by decide)).mp ⟨i, (coord (q i) 9 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b60 b74 b76 b84 b96 b103 b104 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
