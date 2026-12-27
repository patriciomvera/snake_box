import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(51,true,true),(14,false,false),(1,true,true),(5,false,true),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(51,true,false),(14,false,false),(1,true,true),(5,false,true),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 4496351235) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 100615582834823)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 48930482233367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 101715094462613) (.fork (leaf 119309428007063) (leaf 119309428007061))))) (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 1946378259) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56628540153895)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727112241161)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 98531217785703672605851654)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128107668906181) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 44535523139655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232238784587) (leaf 61028331806795)) (.fork (leaf 44535523139599) (.fork (leaf 44535523106831) (leaf 61028331806735)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61028197556239) (leaf 61028197523471))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929432590) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651)))) (.fork (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 64327135158293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704738771141) (leaf 121510330671253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 140202833862863) (leaf 144476007394360208863641758))) (.fork (leaf 123710025179345) (.fork (leaf 141302345441489) (leaf 145079400388508748315492512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005018599635)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 70926621122665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 152334099125940578825339064)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615731)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4235779) (leaf 4268551))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))) (.fork (leaf 4260111) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4325663))) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4358451) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4227393) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4227421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271))))) (.fork (.fork (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473273) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4555199) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538823) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4456921))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4587993)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4522463) (.fork (leaf 4538847) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4440565) (leaf 4473333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 116559910174766))) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13825065019) (.fork (leaf 14227767355) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 13825302606) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))) (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 2348867587)) (.fork (leaf 4496449539) (.fork (leaf 9866092675) (leaf 8246941245443)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 116008879808643) (leaf 99516071190661))) (.fork (leaf 30238247673863) (.fork (leaf 84022336846697872777953286) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 126945623585573977877397636) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 56628540203047))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 24741897609229) (leaf 59926403964965))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 130304812884139) (.fork (leaf 1433647) (leaf 1450033)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 93091568007182266614972436) (leaf 99517816152213))) (.fork (leaf 65424633159703) (.fork (leaf 135802505322675) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 4362592313)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 12953575601) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 55530505150469)) (.fork (leaf 136616439954784637960077444) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 44535120453701))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 58829174317131) (leaf 44535388921925))) (.fork (leaf 51132727140365) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 64327672045589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 65426780905495) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48933972287513) (leaf 136904298930389))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 123710025212121) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 64328745918563) (leaf 64328209031205))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 135805190037671) (leaf 136905372803273))) (.fork (leaf 138004481728683) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 110621361578709332567834670) (leaf 141303419347177))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 136905775440055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 8523849851))) (.fork (leaf 8389615707) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 17114816747) (leaf 16846119099))) (.fork (leaf 68727732084829) (.fork (leaf 70927023825007) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4210983)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4292929) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4292943) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4276583)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4325753) (.fork (leaf 4473239) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4506027)) (.fork (leaf 4440499) (.fork (leaf 4473271) (leaf 4489663)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4456911) (leaf 4506083))) (.fork (leaf 4440549) (.fork (leaf 4456937) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4473335) (leaf 4424189))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 286739)))) (.fork (.fork (leaf 483347) (.fork (leaf 95667712540696) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 876579) (.fork (leaf 98967589650476) (leaf 11543273516))) (.fork (leaf 16308863020) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 16308879406) (.fork (leaf 14698315828) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 13825957966))) (.fork (leaf 14228611156) (.fork (leaf 876611) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 116562057658446) (leaf 14698528846))) (.fork (leaf 15772270670) (.fork (leaf 16309141582) (leaf 14698578004))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 8] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), ⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), ⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 56] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 13 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 14 0 3 (by decide))⟩⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 1 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 22 0 3 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 4 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 2 (by decide))⟩⟩, ⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 3 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 40 0 4 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩⟩, ⟨(m.bitC 42 0 3 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩, ⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 11 1 5 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 4 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 30 1 4 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 33 1 2 (by decide))⟩⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 1 (by decide))⟩⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 43 1 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 1 3 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩, ⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 0 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 41 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 5 1 [1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 1 [62, 52] (by decide)), (m.upC 60 1 [44, 28] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 37 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 2 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩, ⟨(m.bitC 49 0 2 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 10 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 30 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 51 1 1 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 58 1 2 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), ⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7eb03eb40f5a1bac0bad80eb076b41b5a05ac19adc1358035a1ead07560356c3558155a02ad0e560656f02560456802b43e581e5b03960d9682cb406583a5b834b014b4325a092c012d878b038b40c5a1a2c0a2df01160e16830b40858105b00160fe683f340f98379b82f300f343b9a0dcc05cd867302734039a1ecc0ecde06cc1acd056680b3073360ccc04cd0c668233003370fa607a681d343698169b01a60ea6835301537e194c094d00a6879303936064c1a4d0526809307137062602268213400983f1b07c603c686e341718071bc3b181b1a058d0cc604c6c03183d1a0e8d03460d46e0a8c028d0e46832301236088c008d0f860786f81c306c34161a030c1d0d834301434321a090c010dc3c181c1a060d0d060506c0418381a0c0d02060406f00060ffa83fd40fe837eb05fa01fa877d41be80beb867d027d403ea1ef40ef581bd06bd415e805ebf873d033d409ea18f408f5803d07dd41eea07741b75c16e806ea1d7506ba02bac32e812ea01750f3a073af033a0d3a829d404e838eb063a023a821d400e83f6b83ed01ed4376a0bb403b5876d036d40b68336be09b401b50f5a83ad01ad61ab40ab5015a872d032d7025a045a802d43e681e6b039a0d9a82cd406683a6bc1a680a6a1935049a009ac3c681c6a06350d1a051ae02341c35061a810d020d600341fd507ea03eafc37a817aa03d50eea06eac0ba833aa09d500ea0f6ae0ed406d50d6a82b500b561cd40cd5026a863502357803507d541eaa07541b5582d500d543aaa0d540555c32a812aa01550f2a072ac0ca834aa0a540255f0e2a062a8115410a800ab0fca07ca81e543728172b80e5076541b2a059419958265006543d2a0e940695e1a940a95014a87250325604940895004a87c503c57038a0d8a82c5406283a2b068a028a864502457f8045078541c2a06141a15828500854382a0c140415c1028002a1fe507f203f2c37c817ca03e50ef206f2f02f20cf28279403c83dcb0772037286b9415c805cb87390339409ca18e408e5803907d941eca07641b65f05b201b2875941ac80acb0cb204b2805943cc81ccb81990699414ca02641c6583190119410ca00641fa5e0fa407a50dd282e900e961da40da502d286690269700d20f5283a940d48354b05520152872903297e04a408a5005287c903c9607241b25059280c90749706920292864941248024b0f120712818943448144bc0448384a0c2502120412c00483f8a0fc503e20de2e0bc403c50ee283710171619c409c500e20f62f83b101b14358a0ac402c5873103314098a08c400c5c3e881e8a07450da205a2c06883a8a0d4502a20ca2f04a200a2879141c880c8b0d220522809143888188b811102114008a1f840f8581e106e141708070bf8761036140b0a19840985806107a141d0a06841a85c1508050a1c8506420242c1108010a1f0507820382f0d82058280c143a081a0b02820c828241402083c0b838101814340a0a0402058701030140808100be00041ff907fc81fe06fe60bf803f90efc837e017e70cfc04fc807e43df01df3037c0d7c82be405f039f3c19f009f218f9047c007cc3ef01ef207790dbc05bce03781d7906bc815e065e6097801790f3c073cfc0cf034f20a79013c0e3cc18f008f20879003c0fdce0fb807b90ddc82ee00ee61db80db902dc866e026e7806e07ae41d7206b81ab982ae00ae439720cb804b9c117001721f39079c039cc3670167203381d39f069c029c864e4127002730f1c071c818e434701473808e070e4187204380839800e07f641fb207d81bd9e0bd803d90eec83760176619d809d900ec87b603b67036c0d6c82b6405b039b3066c026c863602367fc01b03eb20f5903ac0dacc16b006b21d5906ac02ace1958095900ac87960396606581a59052c80960716783160116410b200581f9983e601e6437320b980399c3b301b3205990ccc04ccc03303d320e99034c0d4cf82a600a6439320c9804998226002643e320f180719c3630163203190e8c068cc0a3032320919008c0f0cf070c030c86864143004330e0c060c810641030003387fa03fa40fd21be80be980fa077a41bd00bd3f0cf404f4807a43dd01dd303740d7482ba405d039d3833a013a431d208e800e987da03da40ed21b680b69e03681d6906b4815a065a6096801690f34839a019a70d340534809a438d018d302340434801a07ea7c1f500f521ba905d401d4c3b501b5205a90cd404d4e01a81ea9075481aa06aa60aa802a90e54832a012a7822a002a43e520f28072986ca02ca406521d280d29c0a503252092900940f14c1c500c521a280a29fc045038520c2902140414c00503f920fc903e40de4e0bc803c90ee483720172619c809c900e487b203b2781b206b24159202c81cc9833201324119200c81f49c1e900e921b4905a401a4c3a901a9205481949f04a400a4879241c900c930d240524809243890189381120212400921f880f8981e206e24171203881d89e0d8805890cc48262006261e880e89034486a202a2701440e44832240910111300440f8483c201c27e1b080b0901848742034260508190904848042078270704030486824141004130e0406048102410100013c3fe01fe207f10df805f8c07e03be20df102f80cf8e09f001f10f7883bc01bc61af00af101780e78f833c013c431e208f000f187dc03dc40ee21b700b71c06e03ae20d7102b80cb8c12e002e21e7107380338f0d380538809c438e018e302380438801c43f601f6381ec06ec4176203b01db1836c016c433601363fc03603d620eb103580d58c156005621cb106580258e08b000b10f9883cc01cc61b300b310198874c034c7814c064c4126201301e31838c018c434620a300231c38601862043104180018c3fa01fa207d10de805e8f80f4077441ba205d019d18274007443da20ed006d1c35a015a202d10e680668c09a031a208d100680fa8f07a803a886d4416a006a30ea806a88154432a012a38054079441ca206501a5182940094438a018a3f02280428801443f201f2303c80dc882e4407203b2383640164433220990019187a403a440d221a900a91e02901c91064881240224600901f11078881c406c4705880188874441a200a230c880488804407847c1c200c221a1105080108c38201822041104080008e1fe00fe103f086f802f8603e01de106f08178067878278007843dc20ee006e186b802b8405c21ce00ce1c09c031c208e100700fb0c1ec00ec21b600b61fc06c03ac20d6102b00cb0c12c002c21e6107300330e1a600a61013087180318604600861003087e803e8781e806e84174203a01da1836801684334209a001a1c3d401d4206a10d500550c054039420ca004a1f0450005087c841e400e430d90059080c843a401a43814806484124201201e2183880188434420a200221e1c200c2102108208000861fc00fc103e086f002f0701e00ee0837040b80338304e000e087b003b07e06c01ac1056080b0073060cc004c10460803007d0707a003a086d04168006830ea006a08150432801283c02803c820e4103200d20c148004821c4106200220e084000410fc083e001e061b800b8101c00ec0f83600160433020980018187a003a040d021a800a81c050039020c8102400440c01003e020f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab043587b7c199616cb04e5834ec17760deb051d85aec125a0bcd0ba68358c13fa0dfd040e87bb42f7a0d9d060c87c641ab20bcf17b4c5d6417520bb9055985acc2fc61fe30ba985f4c17d20d9892b4c36241092171104968f2442e763d7104f84d9a6111a0a95052d8796c199609cb0bd58b1a62e762e409a34c2d0c2f2a29a90bd587eac199616cb051582aac11360a3b0bf882f341b120d630bb182a4413fa169905324a6a62d1222a91720486a66b6234a90b32821dc16be0cdf1f388267a65530e2d1154c5cec13961eab10f04d2a65e5235709254c2cb42dba0bdd0f764c2a63f820be49054c2cb448e20b429794c3004165a2429056482f242f920c7704fb8203c2cee0a350ff28b0a44ce233f1066585eac2d121f5d065b82ba42ed609cb0b9d8b5c2585308051a14c7d74196d2429852e82ff41bfa08bd1ab087ef4199617ab0fad832ec3df616890b5a8c824489231c89ae4c5c8c4b9309bd0f764e7262e4629c985b182992639334c9051a87d744d92334905c749b262d2238f106ea82014116e1f0f0427899c269930b2d0f4f829dc2fbe0c3f0f6f837d446921eed17848cd243cba0c8e99a4c201471e1234985a1825f42cfa0bcf0b9182ef41a9e0b591c788384413f217f90402829bc3e5e0c8f0f5885e0c130a0a291ae84912610020d2d059682d0c12ca1fe5040a829dc2fbe0c3f0f6f8bc243dda097d0b3e82f3c2e460ac505de8353c16b238f10708835e413f217f90402829bc3e5e0c8f0f5885e0c130a0a2905d485c6417723d2106694bc261a5a0d4305a1827b4137a0dbd0bd685c8c1a9e1f0b06458318c17c61fe304a58592c1b861e4d05818338c3f0a1ea29904c2cb4168624e1068687d341c620d1d071687bb41676167d0b6585c8c15b609a305ba4afc67b620b2c99f8cd5846b8123f185f18202a7be30b2d05a18e3c41996089b069d8d584145a09fd04248b8843f46099d0b4482f0c14ca1fab04ac85b2c18f61f7c9c78c3004119617ab0b44836242e2208490620828b41142173b0f788f5c613961eaa96b8c2124145935718bff835fc3efe0af70f2f82f7c7ce30a350ff28f7044ce30d2d05b98a9c62fc6088b1138c597478e30d5d0bd64b1c61346091d0bde491c65f621eed05ce859f4128609a30b914bec6165a0b43048e826f4128616630b9148ec611421ef09ed8c277419ba1eec9ad8c3004165a17ff100885bdc12be37910b868874462620ccb052d89cc42d121fab043585b2c13961f9b0b5d89e041bfa3f318b4a8bcc62f3a0aa1068a49cc62e220a5d1598c3004165a0dfd0b4a85e7415420c41068a8898415953131860085ffc119617ab065d85a244f020bfd06fe822f43f7a0e110b88822441b120c41046785a4411420aa106c885a54105e095b056282d64179609ab1d284d7463dea17191ce8cb584101529d1857882e2414c921d1859682d0c2ffe089505fe837f4117a0d1d0fde8be44199608cb0bd5832ec3df616890f76859f412fa1723041782ef43d220ac5046782d64180217ff070887f044e220d8906208366c2d9616ab04508e9463de209f90bfc820141ade16af06c78261414520ba90b8c8814610b23f9198e08334a5f23099b13884de4618023511066582aac13360a5b184887f044e223ee104fc8f24413e20e310b44821ac13961ecb0b5d831044f022291855087a5279230c010450836c418820cab0b6582b2a61230c0104ca82a544f020add1d3049c4618020b2d0bca87f042fca3d11868e8287417f9351185968232c2f560cbb0b4489e0417fa0dfd110889846132a1e95068e85e743dd9221186008256c179609ab0b8883624188208a104f8480461802088d0716834ec2e760ccb04e5822ac2f561eab0b44836242fe209f104fc822841b6121e186c485fc27dc30c01055585fc417e20e3105e08228445c316890620821ac13961eca9270c34341c5a0d3b059d8332c2d9617ab0fad82b6c2d1216b5071887d341ae93d6184e58796a5ac30be306694d586168617950bed834ec145a0e2d042482e8c6cc30d0d066649986156a08f49d30c2aec15420d151130c5b2c3f353c61859685e5413fa0dfd13c082074197616bb06658272c1776086b1dd0c5ef4574308910b444ce8613fa0dfd040e85ef25b4327810b86826524b430b4313208b88253430ccb0f7d4c6863fc60a0a90d0c2184484208cb056587b2c199616cb04e58226c2fb60d2b0516838b41a1a16f1181082d0c2f2a0bc306668312414ca0bc504284cc8616b21f989190c290418813d2185f1832ca5a431ff1048f82efc1a113921859682d0c2e7a1f3d04fe4f886109232c09710c5e542fb6084906664e8863fe20bff0b8f821fc1a113c218fa685a2258430a7b1a10c332c2f5524218600821841ac20c409810c2d0c10d60dfb1e204bf06125a0bfd06fe8ef0617460d630b914cf06111617e305b94f7064b823ac096e0c5d8c14c935c184fe897063f7a169106ea4a7061396176a98e0c2f8c1ba521c18641824ba7d8309fb1760c5b2c14760bcc9360c358c75830a5d06fe4ab0610d616889960c29ec45830ccb1e60c5eac2d112cc18ff88205c3d2e0d089c60c7fc43ffe1f2706d3834227e830c010fff829ec3cf60ccb04e58232c3cb609950b708798411c21fc7060383102628316bb04e5821ac5c83092d1b20c21242d112641866587bec2e452a4186968387c113e17ac9e20c5c8c588308cd0b444d1063fe20c9f0b3f8342250831ff105f7858fc1a113f818ff8833bc10be0d0893c0c2cb41bba0add0f764ce0618020b911ec0c31045b0317110b444d60655020c0092c0c3004165a0a6b053d82ff42f820b1d054c87aa24d030c0104658aa06450217c1062048a0619420c009e40c7f5459030d6305e64d20618020b2d0f34825a418821eed1f80c5f2c3f961eba9b80c300411360ccb04658364446031f1106204f4063fe217ff060f87afc1a11390185a182ffc2ffe220105bf85dfc11fe0a1f04df82b8c3dc617229100c2d0c17fe16e304f18378c1bfe1f1f063f82bfc2e45) (ReplayFast.packedGroup 6 0x16fb05ed8dc34411a170d1686482364e220a8d13c08acc26e1b2bf105fe882a41bf92b0d8bff8d434434a37911686c7d7417bd350d9faa8362411962f250bf84c436180217ab066582aac17e208a110da4e836165a0b4305fe8e0341bf93c0d85a185e541c5a37f505164e0362f46172305a2859f41b7a1eec97fac5da457e937f58fd18d9824feb32c11c904efd6199a0a2c95fac3004596a2175178a8cdd475ea0ccb0b9582aac78aa2ac50f7882fc4178226f5868685cc275eb0bff0bd587bec7202229504fa8223476ea0df70baf821fc15fe083f10d2882d43fca0d3e9dbace484434a349499bac2ffc2ffe0b7f0bbf8acd42d123c5506658dc1470292175859682ffc2ffe25b51c8088ed416fe177f159a85a247eaa08cb0be58332c3f960d6b0f5d892a41bd209e905fe837f4163a1f9d0f7648ed617fe22b5057f829746c2925b585fd8ad543f960c6b0b44486d6180217ab04358332c13960aab0f658d2942fe122b586f18e48446292cb5853d8ac14199608cb0bd58fd542d1120b59aaa88c545a692f3586658272c1976176b1c0a4acd610d6226504e585aec49512d35860082cb416860bff067f8f3542f561fab0435831ac44ca0ccb0b658272c3f960aab06b587fac1236089b069d836ec19561ecb05fd8fd54720208a10620836c42f820bc10f8882ba42fe20879063c83674191a0a65061e83074402a1739056682d143f460a2c9e6ac5a2456aa390117aa8332c11963f54986ac5fc441ab178904964fd565aaa0c0097aac34ec10920a2d05668805256ab0c0106fd8272c3d962d5584508b8526aab0bff1582886946f8a2f151a4a827fc158e0a570b8f833fc1b5e0d3f052e8b15278ab0aab13024b15617fe226515a285a242ede1e8905bc8ae5417e2229505558a68472012b9586a182ffc1a1a0cbf100a85e0c190616cd0f668e88415260d9305f18304c2f161e4b0f218ca5619c60dc2914ac2fc43d5609cb16344d2561bc624a915a28e7e417fa356106658cd225e2b0cbb0b5d8332c13960aab04358d812462b0c0104508d854495216bb0f5d8272c3f96086b0be58f6025c2b171106204d85644ca2b450b4485c44792132158b5d87aec13961fcb043585f2c670138159254827a44d020de8900ac2ffc2ffe09ff06ff82b1c2d8e0a570b2b82fdc3e3e1f5f043f831fc15fe177f0fc782b9461c93ee586658272c11960cbb0bb58ab9618020b2d04f4837a412d21e690f7685aa4188128e58b5889c9261cb0d2d05ff8ee94166e0af906ae859742f5a1f0b04458322c15160be30bf187f8c10260b13060587a4c3de620651d108352417423265856885dc244cb17ab04358332c13960d6b0f658a19613d2358106f44819619620949067a825c41ba20ab49dd2c201476492ba586c182e0c1b8617ad0b258d6963fc60c8a92d2c232c2f56338094d2c27a42d420db090d2c3004172224a50b4485eac10d60ccb04e582aac3d961ef11a52c2f04188124a5860085c441b120c410f788232c5e4b0ccb05554dc9617220c409392c5e0c6f093b25869682ffc14ba0d5d0b2e8ad142f5a176f0f858322c1516178305f187f8c102636850f7a823d41be61e930f7987cc43d620ab51be28e8841b5e17d104a68320c14e937c585a18ab14199608cb0bd5830ec3df616891c808291414621ef10f558272c153633811c7889b1614ca3ac58bb182f32558b0c010bca828ac15560d6b0f7883624178216890548821ac2e5209cb057487b2c768b0ca106204ad166a8a3e8513c28332c1a1a3ee09aa2c300413623e4506658232c2f563d809f22c30042f2a0a2b06b58226c1bd209e90be08d2046b020c79045487b2c152209cb0fc4837ec72020a649bc2cda143de9278586008fa141996172b0555835ac3de20de904f4836241782173105548d2027d0b17ab16c0892126d0b2479069649a1617fe22850b6c827643f1d228585ff87ffc18ce1ed9071349216180208cb0bd5831042d121e6904f48dc163ed60bcb04d589812560b0c010f3d8272c3d561ef10ba882844720b0a7b0f3d8332c139617ab0f558d8162d12260586c487bc2740b0c0105a182ff41bfa0d6305e68fb0418760a3b0f1d85c8c199616cb05e585e8c1556089b0fd582cac14ca168904ac83624476208509cfcc2d0c17fa0dfd06b182f347d820c3b049d85c8c19961fcb0bd18226c3e360a6504ac85f1271f30d7904fc85fe4100a0a0505528c66475b2088d19dc828d43fca39790fae822dc171e3a789cbcc20041a5a1e650f87831bc2f061eb104628a1e274f30d2d0fae8213c1a1e17830f5887bd448f32a7106054e1e63c9a0dc2943cc7bd41016090b05f18304c17661eb30b8a823a4177133b98f4f829dc2fbe1677061f829bc3e5e0c8f0f58823142f060b2d05a185e541c223ed90665836ec177616911cac87bd4102a21390b4487eac2d960deb051d82f3417860d6304fe837f4103a0a3d0bde8367418321f1906ac8ce6242730c0105a1822442e220d4f04c2828a43eb233d906d482ea4179e0d91062082b2c3d9616cb04e5837ac14760aeb05e687fa47ab133d9869682ee419660ab305f185f8c19a6088b0b8c837b42f593ed985a1830ec573136d9856989b662fc61f8a9d6cc3004165a0b43150c881642f921fc904c082db41a2a2c290b3b8d9a45ab20ccb0495827ac1876085105e68f5661ac60d5896acc34ec5f22251917204e5661a5a080b06058282c12160be30bf187f8c1826178b04458294c3d66164905dc87c942f521e43044185eb240b30b4312b485a243f5616cb051d8ae664d820bcc99ccc29dc2fbe0a6f064782f3c2f061eb104628bda2633309f50b488a864653237910bfa829dc2fbe2418994cc3004165a098105b6834542fea0df50b3b82ddc6cd225190b448b9044e330d89069d85cec199609cb045587aac6a330db104f8494662f561fab066585b2c15560d3b0655824b41b621e7504f84a8662f361f9b066585b2c1a761fab172049066165a0b430bca8de444ad20a6f064785a241bea17830f58823142f56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26539e298e94e1092092c9529c7a54152a0a1d0bf24f14e1a76173b06658272c11961eab12108fd541b1209f097c9cea4c53260c010590831441802259306658232c2d820c4092c9c30ac14820de094c9c30043ffe16e10f3082384114e22e09349cfd0c3d953a938600834b416860bff0bff87ffc7cc60bb70b778287c1a3e1f1f054f8288c114e170f0697821bc62c60a5d0fae8797416ba0def0bd687c2c11160be30bf18334c17a62fe30b488364415420dcf0f4a85d6417521f45042c8796c3f7a09cb0f3d837f25fc70c0107088e78c188208cb06658296c1a761e95071682f5471c539e3860087f043e223f410f2782ff4130a1f590514822f42e3132e3852d834ec14f60a950496879d45f2138e3976082b2a51c70c0105968f58c3f821775048e8307417f93b638596836f417fa0e1d0f4c4f58e180217950f418c2a42ee9396391908300252c7097d0f764c58e111a21638fae837ba7cc70bff133189fd415fd266385ff85ffc5746177f0fc78918c58c7088d1a31c7d74107d246385ff829743eba083f0b448fe8e180217ab19618332c14b6229095d1c2cb4168617ff0fff8d08c1c0609030636825b42f860c23047f8599c7646088d1691830042d1220110bd587eac10d60ccb0b658272c15560a3b0f65827c4179a0bc11b924ec8e2d1217ab0665836ec147a2a829691c30042f2a08f10b4485eac10d60ccb04e58336c2fb60d3b0f65824b411420ccd062087f042ee934238bff87ffc468617a707138ac74111a2fc391608ef0a6f870aa1062049f0e7ac21e949de1c34ec14f60e2d11e1c2d0c2d121fab0435831ac2d9609cb0fe5828ec2d760bfb13c0837f46c3a2c809561c3084188132c3860085eac10d60ccb04e58296c3d9609950fe083102418716bb1fa1c272c55812f438596837f417fa097d12e44ad0e4f021e9499a1c5f8c1c2523438bff8ba0c1b1e1f5d0bff82f7c2d123243043589e045c8709cb0b5d4d90e177a0dbd1d21c5c8c2cfa1eec9921c3004165a16890bd587eac10d60c6b066585b2c13961fcb04cd8296c2db60a7b0fcd85aec17f60dfd1b0e8de44773a2f91104685a541902179d068a4ba0e14ba3a829b41c5f8c15652683854983422750722c11541c2d0c14f60dfd05fe8d5841ac61fd50b4482f343f5616cb051d4fc0e111a0e2d059d85cec3e7616cb04e582f2c1b361e5b04bd89c4413293903868a85e741bf9310384a68abf242071f5d045b4f80e1a5a0d430fae88bf414ba0d5d0b2e887f41af209f90bfc820141a1e090f042782c3c3d1e1f0f05c785a3c2f060c830bd687c2c19160be30ff185e2c2c961e4318fec238c652921fd8fff8ebf41c4e0c4f183e8e1f275fb22650b444abf619061fd1053a48bf616860885064285a7c2e1e0805147ec299461fb089b179a82a6a7efb086b06358272c3f9616bb05fd8cdf64952361c91bec5de462fa172696bec5eac10d60ccb04e5835ac74f9317d9e608332c1ad6168904358272c74fb1ecb0b5d8c9f649522ae4913ec226c2fb60d3b1e068299248fb22c105154e1f6417a0c00943ec20145fe9307d860082d0c2f2a17f90b448b2d4434a17ab0fd5831ac199616cb0fe5828ac1556089b0bed834ec14760bfb0f7882f0415220c4505328d2f4178617631dfa4d2f61686172305e682ef47be20bfc905ec5a242f560ccb0b9582aac3de20bc10b984ccf62e121e891cf6835e413f217f90402828142f4a23ed1f8e82244663a1691070885c44109217ff141e8eb742d5e088d0fae87cba507b1ff1069685ffc109e17070fb382c3c3d1e08b70f8782e3c1b1e0a8f04468323c3fca36dd068487a4c3fc60c8b11384db763d9a3a78936ec2f8c3e153add860087fc41a5a1f5d05ae87974673a0c4106c88f0744aba088d062382c5c3d3e09df04f7830fc14de0d4f0bef8f174179d355d8ff189e724abb1ff1069685ffc1afe1f7f06a38365c183e1e5f0f5f8233c105e0d6f1e2ec5eb4130a1f59051487d141752178306458cf643fc61eb113cec7a4c1a113b9d8bff834347939339d8bff8232c159617cb066585b2c3f96099b052d85b6c1a760bbb053d828ec3d762c9d051688234793b170d05ef4b276165a0b430bca82f3417860d6319d04827617c60a929f8ec5ffc3ffe17a707138ec76111a2b1d8fae85a9a663b0c0105c88c8542e220c41046587b2c199609cb053d837ec14ba361d859682d0c17fa0dfd0f3e835f46b913c1d8400834b42d921ec904e4822dc3d6e09b7055b85adc3eb209850fa2828647f220d9891f6c5ffc11fe0c4f044687d74147d39ed85a187ffc7f1a0c8d04468378c69da0c230b338869478aa304d0665830ec179934ed860082cb43ffe17951a96886942d4e36ad1a268332c1196092b05f58306c1636179b05ad85d6c2ef61efb0ffd82e5478da0d7d041a82a843f22091505e2821743ec53c6d860082d0c2e460d450466828b42e7608bb04e587f2c3d561e9b0f788299418620a31062085f64735a0aa1041a4e6b61802177d0f3e85f1410860ca10b3c4dab61b9a32ad1026832ea555b0be30bc54cab6465a2b2d1e56c2cb4168624a905fe837f43cfa1eed04de82c742e460de90f7d8ecb619960d6a9596c7ffc6599332d936c82cca465b1e7b04e587aac4c09352d85a1890b4479a0a7b0f3d825ec199609cb05e5830ec3d56169b0f9d87bc42f1229d11d62828b2485b0b43065d82aec199616cb05558226c689a0a3b0f7882f342ec629d091e6c2d0c459a3c5506c487e2419961ef1061d87aac179a09cb0bb182a6c14c93acd8fff8ab362d4e32cd8fae8389a459b0b430fff8c1342d4e1f5d0713892a41bfa344d06658232c1636394d0f7887aac13960a9b0b9d828b460420c4914e44e53616861789051685cec117609cb0fe585dac3d3609e915728a7442cb20b630be24d13615560d3b0f7885e241459304d9c788813619963c549fc6c5ffc3ffe08ff0bd38bfd4596a21a51e2a8bc541b1e171106c48332c3de21efb0b55826ac1b560bab1c8085b2c17961fcb04158366c12b6) (ReplayFast.packedGroup 6 0x94906a4834227a0f1795051582aac1a7630d505484a41e7842092c9883c5eac10d60c6b06658272c3f960a7b0fbd85aec17f6370c9e03c2ffc2ffe1fff04678249c196a0ace9803c83541be1200786658306a7ff73aeb05324bfee3fe23cab109d49fee72420b2d0bca8ce8267f70b4305e685c8c65d60a3a9afdc2d0c14f6097b066582f2c1876169b13624bbee165a0b430bca8b1c275f730fb06004abee17fe1fff1c808378c1bf60c67059b8272c3d962420987dc59843ec20c409fbdc27e4140a17f904028be4a76f717e30b894adee3d76361c99bdc2d0c2f2a089b0bed829ec14ca0ccd0bd182ff262f720cb1f80892a27cf71f0b0bd64b9ee11960ccb053d8e4846e952a7b8f7c82fe41c5d227b85ff87ffc70f60c67049a87a9a70f70bff065a834d41a7d207b85ff87ffc1c4e0cb50fc749eee17fe1fff043f832d41b4d23bb8b68825c27b772aad05494b6ee15ca0d1104e8824a41ae231bb85608cd0c2e253ebb869d87cec19960bcb065d87bec12f6337c915dc2d0c2e463cad1a5dcb90c1bf524bb86f4827a415520ca91a40482ee3df60dfb06658272c1ad61ecb0b5d8ab9266770a6506658226a7a77087d0b668298a6a770cbb0fb58ab927277216b05324a4ee1a763ee50b9d484ee48d60d089f1dc2c942ee12e3b8bf182fcc14e9263b8555826ac19960bcb0465832ec3ed6327c9a1dc2aac13560ccb05e5832ec3ed624a906f4827a43e5208a910754af6e15561eab06658272c19761e7b125487bf273b70b430634827a41ad6176b06658272c17d60c1b0f7d82a6c14f217230532859142fb124db859682d0c2cc60b9d0fbe4836e2cd21eec9fadcd06c14f52f5b8f518370a6eb72a5b060082d0c2ffe0b2305bf832d41bc63921053d879ec199609cb046585eac2ed616890574832845c292a5b92548a16c7135225b85a185e542f4617bc9a2dcec6c1801245b8b4485c446f55285b8600832ec2d761ebb06658272c3f96089b0435837ec2f96390106c88c6cc7b01259b865d85aec199609cb069d837ec720231409b4dc334c638217989d4dc2cb417fe1eed125487b74107d2c9b85a182134189a0a2c9c4dc300419760abb066585b2c1ad60d2b05748ec6e19420850958dc2ffc196a1f35041f4f46e180217111a754d46e11c60a62928dc794c17a60869042c4c46e1a5a0d43049e82cf4199e0c2f05ac87e647f220918910dc29cc1a162c1b85a68255268370ccb12d24906e17fe17ff05bf892a42efd201b85e6828b27fd71fe30b254bfae18020b2d05a182ffc3e7a0d23059182bfc196a09fd0b3d85b2c2cd617c110f5cae8413513eeb860085e542f82089905484ebae1b8a17229575c2a0c10c532eb8b65827ea45d724eb06004f3ae1b621ef09675c2f8c4d0534eb8650893ae18820851056585b2c1a5520eb860082cb411960cbb0620835a43dd92b6b862285ca414ca089b054d8332c139608cb0bb58832c1bd1216b94e082a6a7cd71f0b064582f8c3fc60cd30fa98344444d71719058c82d642fd1346b85f182c4a48d70d4919324e1ae69560d490b6885dc240d70ab50b7a4feae2fe20e310b444deae1b220c4093d5c272c10d53bab8665832ea575717310bf84ceae178a172291d5c30041b12171113f987bc24b570cf1199e4e6ae720229ab8b448c6ae17f61fcb06354faae180208cb170a4daae18021ebb0fe585f2c5c2932ab8b628370a4557230106004f2ae12920cb105b84d2ae3e160c8b05f187f8c16261e931e80825246e5709d10bb849cae130a0a290b8c4acae165a2c2b05fe48cae18020b2d052d8596c1ab60ccb0b6587f2c12561efb0b35823ac4856361d044885c4410a20ca11615c7ba4163a09a89215c2d0c5e860b7d0b914c0ae4c220b2c9015c300419761ebb066587f2c14b617cb19e5c7a542e2237c29ee5c30043fba0c051ba5837f417fa171106208328413d20d6b0fb58332c17960cbb0f7d82bec41512ccb8b608300269970c01053085d84188128cb8b8985f8c166520cb86008318416c20c409ba5c232c3d9617cb06658272c3f961f7b06fd87aec6e19254b844885ef272971fe305a54a52e16860a5d1dc582a24110a0c85060b82c7c2e123df3122582b842dc221630b874912e180222fd0bb48de2c14ca089b175982a6a6f1709f905028ea4a77170b431a8582134189a0a4d04cb87efc3e121fc304968f7cc1a760b3b0b9d87cec41e60ccb0b658272c17961ea504028281411960ceb065d838ac3dd60d9b056d835ec3cb6097b04c787d7448420ddf1e598fc0a6a170b4311058efcc484208cb0f658332c13960d3b053d838b4125a392117294882e180217510fa88315c4ae608391c998dfcc13e216e117f9c7d742e2d37f39ce982d0a4fe709b106204efce50fa26531eb9828147cc53df385a185e542ff220f30716824b4189a23730b848208c6366089b064d82a6c199616cb04e58232c3fb61eab1210833341a6217f09079c30041a76173b06658272c11961eab12108aaca46e726531eb9c9a4c48423573988685a224ae70c0105a185d443ea208d104448322418ae0de70bfc837c4155616ab0f558332c2d9609cb061d87bec103617bb054d85cec3cf60e2d0496896cc2e46176306e682994188a2c9c92d9c2d0c3f460da3059c4c6ce168608850642829925d670ccb04e58232c3d562ab38bf882fc4178235329e59c30046166278116d087a5451671fc11be14c2ce18021795169982f0418823ad305488364412ea08191db187a0a5a6728e311694d4ce11420c409299c2b8445f93933860085d443ea20889062b87a04161208e7040282b84560a17f1055585aac3d5609ab066585b2c13960bcb0495832ec3df60d1b054d87dac49523a0d1b0e8299413d20a5904284e74e15561eab06658272c3df6173b0f3d8bf041c593ad3859685e547a220be49169c2cb42f2a092d059d85b2c1b360adb05ba835d42e3a0be497a9c30043cc208e106204ed4e168608cb0f6585f2c199609cb0fe5834ec14f61ebb0716824b44f022e5398108358c1bf9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf49cafc2d0c76a634cb12cd8917c1c5a092d1f1082ff41bfa0ba306b18c0ac2e4629a1052d4917e18020b2d069d85cec3e76388706658272c1796179b0f2d825ec56862f3106fe4b67e10020bff055885bd4182a0921069082cfc14fa08591a4349a7e2e6e088d1dc54aa7e693e1737164f87d74109d2c9f85708a1f2693f0af91a0f4927e41961ecb0be58272c3f963f1f86fd8adea5e3f1ff1118f85dc416e216d1045883422463f33070ff84f47e1ba20c7505f985f8c2e26246b0ff8837442ee20c7504a48b3ac1be53a1f86028b23c5cf6310710658f72c2d11341f860087d74109e34ef05d782fe4591e218f06fe82904174225ef106583104566a0b9115d0891ba4bdf1ecb0be58272c3f960dfb0f5d8d8747cde0b4315b582ef416c617229177c7fc412920d491cb74d3be174230ee9277cb23c1bfa0d7d1e564c3be13a23d6f0b898324c2fc60c1305998212c2c720d250f214f5be3fe2177112358252472df1f2506848f6ec44ad216f964e828b27cdf0bff0fff8b2bc48de0cff0fd38333c13b20d111d9787d74171d246f85ff87ffc575e09ff053385b3c13b21f5d1e5783444425d2baf840087fc43eba272f13428f2bc3e160c8b1d9782f8c3fc622af058987a4c12220d1105a08593c738d22af868887d3a795f26851a334b2be10021ff10f28825442f2e1e5706b882c4c17c61f0b1397c89c41a593b2f909785b3c199e0b4f051a82b941a5a0d5d0b2e85eb4466e1f0a9097c34b41a862fb70f1e822f4157a264f061482ffc2ffe1fff1ee78371c1aae080f066f827fc3efe0a6706f1832d414ba218f05fc824a4175d3dcf85ff85ffc3ffe28cf06c38205c2f6e0aef0ff78307c123e171f064f87c9c196a0de30494824bc17f2218f18bd8dd6a519f1fff04948f93c2cba274f06d38809a4e9f0bff0bff829742cba202704a387a5c11ee0a5f0f5f821fc4f760de310c74f93e17f20aaf0b2e8809a4c9f0bff0bff87ffc51ee228f061a828d43f2a16470f1f8225c3d4e097705cf834fc1bc62b8f052e8863a571f1ef905fc859bc115e322716dd8274411620ac117878a102431f0bfd053d879ec199609cb046585dac419628649147c2b94644e370e9647c29ec3cf6248f86658272c11960cbb0bb58832c70292f0f904e8284a6e1f1ff106968350c4a1e3ef706c687e3418aa36f705394943e1a5a0d4305ff85ffc3ffe17fd0ffe8280c1b8e0d5704078337c3dfe09ff0fbf8299c1bc60cb5052e82ff414f61e7b06658272c11960cbb0bb58832c702a0bf905d78261413a20a39056087ccc102609129f7bc34b44dee36f785f18c6da4def1ff1069682c4c2cba17ad11338322a59ef0bff0fff8301c196a16c6947bc34b417fe17ff0fff8361c102e17b705778307c123e171f044f8327c3e4e0cb506f182b9414ba165d05fe85eb414f61e7b0f858332c13960be30465832ec2ed60a13106582b04702a09d105fc824ba5f6f1ff106968350c7b2e21b7068287c141c3e089f058c8334c17c60d5d18dbc59747cf521b786968350c48ae2d37069e82cf41386093f051a8acdc19a60ad30f698274c17c617e304098304c152617130b85825cc7a8d2b37858c838941231233785f182ecc612d2d378ff8834b41a860ae50b2e8e8dc1b1a1f8d053f879541aba3ae69d1bc350c75ae26d70ba182cfc146a23d71ceb82c4c2e260c9305f185f8c18260b5305698212c44d60d25112b48f5e12921f2505928895c4db231c69cebc7fc42ee20dd11b6b82f8c15262b069b6bc5ffc443526d79e38834b275af1ff10bff87c2c19160be30ff18284c19a60a73068587a4c3ea6087305608342444d60dd111ab87e14583523578bff828d479560d950b8985f8c15a616730585889ac3caa1f8505a64995e10d62b35152bc272c3d9620ca912bc34b41a861ffd04018790a48af0d2d06a185e14572e1719058c82d64167a17e9104b82d4a572f0ad30bf185c4c48d53d978ff8834b41a862f170604828242cba3297069e824fc146a0ae512358f79c14a93297901382cfc146a0ae512358224c102617b3184bc7f942e29209785f182c4c48d52f178b2e820043fe20d43108b834143e0a1f4105948a9043e160be305898334c58cd211786968350c2ffe2de7069e8270c3e86093f051a8805c17c60a730685829542caa08e505a64805e10021ff105498342415ca1f4104a4829542ee23de79dbd859ca5bcf1ff106968350c65ce0d8d0fc6829fc2c7e0a3506ae8595475cf17ad136e829ca65cf08010ff8834b41a8617ff101387ff410060c030ba182cfc146a2e6705f182a4c1a120ae50fa0825242ee217130bf1859cc17e60b0b04aa831d416992e67840082c4c2f161e430f9287d042ee122678ff187a4c560d2c679f1d8346268cf0bff0bff8363c3e0e0c4f047385e3c3f1e170f04c7881ec151e1e8f050782c3c3ece0b8f04278378c146a0d110572859741a5a0d4305a18809c644e2a27045e85af4157a17ad052e87c2c19160bfd05f187f8c14f6167b05098592c199616cb05608370c2f561efb0bfd827441ba20c630b918243c2d1e168904668351455d52a279a638f09a644f0ad118dd891aa784f0d2d1e3885ffc3e163e6b05f187e1444352027840087fc41a5a1f41059485eb43e160c8b05f187f8c16261e9312358e71e2ee2094906844c71e3fe20d430b4982b4c2ce60919057287c1412aa0d8d06844f31e2c920be306294d31e1a5a0d5d0bd687c2c7cd60be304928bd1e1626374786e885dc24e8f0b2d06ce87e741bf933478b658206a468f16cd06e14f51e10021ff10bff834241292177104608374414aa0c550b5e82d324c8f0c01059682d0c3ffe179504cb87efc3e121fc305d38377c59360d3b059d85cec3e760ccb0b658272c179608cb0bcd832ec1c5617bb0f2d825ec6996278113fd82ff4152217bd064087f043f5a22878b4a85f541a292c87865883422690f179105174921e119633809c43cd06c1a75288785ff87ffc134e294b065f4bc1e17fe1fff063f8a52c174d2b079e5583422660f) (ReplayFast.packedGroup 6 0x169334a8c8c7c2ee149518ff88350c16860d05058285c143e0a1e8706db83824118617ef057c91444156216b10fd7922449f220b0f0f7087be441762c8f10c78c3f41bfa08bd0fde907841c22169104e79fe442c9e0bbd0b4c8ffeaff230b5919908fe441a314f9185ff9b24416ba1e5d152087c2c11160be30bf18284c16260cd30539837cc1b16178b068982f4c1ba21ee50bb887c94164a7c910641824bc83221ebd2f48506461c520d11050c57a468522164f06229f684139e0e110fff82b043ed20d9905cc826442daa0cd5052a50a461a220d18be48c790c3eea0c74b648c5be4125e0c8305e8858e416ba1e5d069989b745481489184d0982443df24fe0b048c3684161e2c8f10c78acd441760dfd045e907843f7a0e110b488273c1a5a4d110f4e8316417a617e33f708ae842c9d4d1195d08593cfdc217e32908514469dc209a120089d0441b420d2d05878b23c431e2b3506fe822f43f7a0e110b488ae842c9e7ee10bf1948442e5a0a9d33f054846165a0bff05e987a2c11ba09ed19909da82e8230da1058782fe43df2092f0fd782f442f0670118b1c826e4c0233d210699500461a5a0bed3bf094b849fc30da105875df8614860da133f0c34b417fe0b0f16478863c566a0dfd045e87ef41c222ba10b488593cfdc217e305e982acc3d1609b9046e87ebc3d3a20bb062c8273c83c3285b12155fb8610020ad33770c250416314ee186969f184153a0c9d0f4e92984d6c262e129709c982e5c30d6312d054b8617f221c0b170c7974161e2c8f10c78acd41bfa08bd07088ae842d22164f3bb082c4c17c60dd3065983164137209cf0fd78a16c4176242abbb0c2dc41ae20b250bda8346473a27dc0b5b0d79843cba0b0f10c78acd4117a0e1115d08593cb2c20b710f9282c943c8636d9068c565862e260c930bf18304c15a6084b068c85c943c855e618f2e82c3c17f21ef9049787ebc17a209b906b88d1ac19654a618f709c9863cba0b0ea930c2434f6821f4d20505f1861a5a47a105b882c4c2e260be30bf187c2c15a62a4106f687fb417da66a1049782d74161e1ee105fc8acd41c222ba1058c8593a8f430d2d0f9282c94bb4217ad0f8594e8617c60b1306e8835c2fb4309c53120576861a5a0b2d04f6837b43fda0bed2d5082f8c1ba666a1049782d74161e0bf91647837f43f7a16910fcc9da86139e285b14b159a8617a20a391465835c2b5430cd3069985e2c1c320a390b27824bc16861e4305ae85e0c161e2a7b0fd787b8456d6218f105d83714177a1722a850c33ccd28216f2a050ced4c2d1234cb1fd15bc863fe20d2d06a182d0c2ffe5dc105b882c4c2e261f13064982f8c2fc61fe3060982a4c18a61fb306798202c18960b330b3982c2c1a9608f3042583424156a7dc10bd685fb41bda1fed05f697f04d042164d05a685a8c11467b410f91878e4121a0b5d0f2185e0c2d1e2a7b0f3787b84591e20bb149d99d0478c1682186a196e043d9a0cf52bc08235415aa0854afe0c2004b7820cf533e095504b70167c186a185ffcc7820b4cade0c350c3d9a09cd2dc08370cc78316a3045190b02fb8352c10696577061a5a1f25049288c7c152616930f498264c1b260be30bf187f8c10260c130589829cc2ee60d0b0bc58252c181616f306398792c1ae20ab5216085eb4a5830a9d0b4e85bd285830d2d05a185ffc2fda0ded05f698d042c9a0b4d0f919ed04121a0b5d0f2185e0c2d1e1e6f0f7087be4591e20bb149d837f4ce83172306b1828b2f683092d069d8332c11960cbb1a658917ac683080106a196e043d460dc30b66833d4aa830b4104aa835543ca979418f858322cd2830be30ff182c4c3d26231f05b8505061a5a62012b4085cb42fda0ded05f69090416e20d71118f836d415260be306f99e602c48337010532509063fe20b130b8987c4c17c617e30ff182a4c18a60db30fd98202c1896174b0b3982fcc11e6231f068492604a70273813cc055e062c921fc5051287b145eb55b8185ff85ffc3ffe5980b9c0cb7fc1a85538184008350c3dea79810f268370c3d8a16490490828543daa351abcc0c374414e95981871a8365410a9498186a182ffc2ffe1fff0f66827341c6a0d9506e18793410a956818ff8834b41a860bff0bff87ffcf60209b50bda82ed41ae20b130b8987c4c17c617e30ff182a4c3f66080b0f858312c2ce608f3068485eb4153a169d0f7a87b34139a0e3506ca8370c19460854bd80c34b4ca020b710f9288c7c15261e9305f187f8c2f160c8b0bd682a743c8555018b5e87a8aca031ff106968350c1626171305f185f8c1526080b0f858312c17e60d090bd682a742d3a1ef504e68370c3c9a0dd12500c7b9414e97201848082002a4030d830f21588061a5a25ff054e9e00416260be30f8585eb42fda0bed1e8f5e0061a5a0d4305b888c7c15261e9306c982f8c3fc60c1306f98322c3c9617ad0bf682fb43f6a2dff8f268360c1b8525ff86968a3fc16e21f25118f82a4c2d261e9305f185f8c3fc6178b06058322c2dea169d0bd682fb43c8528ff8ff8834b41a860b130b8982f8c2fc60a93040587c2c18960bf3068485bd415ea169d04e685eb41b8617ed05f6879343f69267f8ff8834b41a860bff0bff87ffc1b5a17fd0ffe8200c18060a030b6187b0c3d8e0dc706ab8203c153e0cdf0f3f87bfc115a0aad0661827fc3efe0a6706f18332413b20cb5154f830fc4d3e0af911778e57c121a0abf191f898fc4ebe2e3f05b882c4c19260be3060982a4c1ba60db3040582e2c10960d090b7a8895c3d9a0a490b928b67c14292e3f8ff8832c456bd263f8f68825347dbe1770991fc2ffc7fbe1fb1126f8253410ea0bf30bf187a2c1b4208dc9fefc200453be26df1e6f820043fe20a9306d98202c1a1216f50f6683884142929df8f688253412e23edf843a85c4c6dbf17e305f949b7e1002275f126f82bd410163cdf85f182c4c3c820970926fc7fc419621fb1068482a4c17c60df30f72831d24ebf1ff11eaf8ad7e1a120a9305f18bd1a7abf3cab065882c4c47e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb05dd829ec3faa27faba74c2d0c2f2a47a905fe8332c174617db0666523a62f0a58d0b874d4e84152550e985a185e54194a1fa319bd8333419961fdb23d485b2c2cf54769859682c743d515b6986e685c8ad6d30ccb053d52da617fe17ff0fff85dfc13b217a6beb4c2ffc3ffe0c0704ec85b1aead32a7b068785be4121d45698f858322c17c61fe3058987a4c5ff551698ff88350c3ffe68692134836343f1a0da73ad487d743d1e7a6996479a9a2b4d336850b7a5a9a69b525868a534c2f8c10260a9304498bfea84d31ff1139787c2c1916794105f187f8c19620b130f49884eab0d3249f29545a1a614220c00a434c34b412ba175d0bd6581a63e160c8b05f187f8c16261e93118f8dd1aaf530d3b124785cea8f530cbb0f7d8d872b7530b2d05a182ff41bfa0bbd06de835f43cfa17231a5d87bb29b53321512545d6a62c7e0a350572829743eba272f0f4787c2c431e0be3045e829cc10a97ea98b4987a4c2fc61fe30559828cc1bb216b8a354c2cb41686173d0bc7826bc17f2218ea954cc85449dd62a986a189cbc19061f0b064582f8c3fc6178b04a58592cbe521e4306c18370c3c9a5500a854c7c3c593e0dd6a054c5c1c593e0e06af94cc7f41a856f298f478b27c186d7729840087fc41a5a0d43246482044167a51c9321487ec41482164104a0964a42fd20b53046982f8c10260b9304c994122b2530b592d149b8a417fa08bd0b8c87b4c1026085328245b8a63fe217950b3d85b2c1c560a910f448b21ab4530a930b4987a4c1b260be30bf187f8c18260cd305e98322c3c9669c90b8c590a610021e4135e45e0a616861e8f04ef82abc17f25df1159a8863c591e5f51105d8a4ec1bfa0dc50b4485c8c1092171122985af26100251c904b882c4c2e260be30bf182d4c1ba61f0b062582b4c2fd20b5934e485904f99169c986a185af465565cc8a8e4c3094164a231f054985a4c3d26099305f185f8c3fc60813066982f4c191608d30bf49732410020d113e64c25042e315cc98696837b42f5a0c9d0f4e85a4410b144c986968350c135a0ac3133f5232610021ff106a19d9241b1a178d042f836fc3d1e0ba104ef9cdc4ca920aaf05fc977c4431e2c8f2fa885904117a0dfd0ba2827142d221fbd3fc887f3aca930d2d05e88320c8312087505f187fcc10161f0b06099f704116617ad0ff6878e2ec935f89043887ec4a4926a4905d096122d4930ba1313893c22e4930d01040054926174258492124c200412820c833624c78e41a66173305f187f8c15261f9328245612610021f010ba39cdc4188d5049865887fc41a120d11247857e26be120bd105d09fc24af130d2d05ff9e6241906418905f182a4c1066231f04b885c4c2fc60b333b78878e417b21fed254487a7411b979898b458262c17c6081305498224c463e0970a0c4c34b417fe0b13069985a2c2f1609710f1c87c943fda1e43054e8237295130d2d05ff82c4c2e260893064982f8c2fc608130609832cc1666098b04258320c3c721fed046e82a7417720a250f215fc2614020800af84d542417424f098f978323c17f22b35187e8863c591e08bd06fe838442d2216890fde8291414ca174504ac9fe44179d5509840082c541a024209288482e3c2e0e56f12e045442610024a092fa89b7c4431e174504e2832e4117a0a010b20825042d22311b2e045282617f22a7b0f5782a1cade142098f2082002f8130b590bcc5702610020d2d06a185904128253f105f182a4c3e160c4b0ba588c7c12e27fb10b8985f8c15a67ee1050c837b42d7a1725041285eb41b860a9d064e8273414c553f185898334c12e20b25050c577c617f26df185a197d44566a2c8f06fe85a2412b20b630b8885f141636171b066585b2c14b62f9105658ce04566176f18641858e2ade308010ff88350ce1e20971058985c4c19260be30bf18304c1526083306598312c2f26084b0b20923c41a1208c518fe9edc291e3094d04c45c3c63e4a0c25118f82a4c2d261e9305f185f8c3fc6178b0559828ccf6e317830f21826e419060dd8b9b8c21c43f6272012cb8935c48ae216b12138535c63d1e1f4f26a885ac489a145718b58832c4ff615971b8b887a3c2e0e6270b8b8d79c4196216b12268909c4ff615e7190c797d44591e08bd0ba2837f41c2216910fde82564ff221fcf0643989c619624e30a138c20043fe217e10ff085c1c2d0e1ef92fa88b23cbaa2218f0ba2827141bfa08bd064387ef4ff217fb1840087fc41a5a0d4305ff938c4c26208bd225882f8c15260dd3041987ecc18960d0905ec829041a82091104a082534131217930fc98214c2fc61fe3040987dcc3d1617330bf9879cc18724731053a87954b702095504878283c1a1e0bed0baa87d542df20c45046e9f6843d3a0b0307078370c2d8a0c58a258c200416860d330520825048e620a0f068782ef41122573138688371453561722ab98c5be4b662090ea398dacc454f65b318641878e2d6630b432fa88b23c566a4d5106fe8293c16c61689149d882ec2e4608492298c26f4145a34810fea924c6179a09e91d96830eac2630bfd2d688293c141e1ef910c7538c610020c01069682cb417fe0c19068897744117a0ded05fe829ec2cf61e7b066585b2c139608cb065d838ac2ed61e5b25e882f8c19a6168b046e829041282089d0620828643dda0ca105508364416b21695070787c743dd14bd18ff885e5415260d09052087a2415215dd1840087fc4a3a20be30549834241282094d058c826243da6081304295474610020cd33770507461a5a0971058985c4c17c617e32e6882ccc3fda0bed0f1c56b4614f6342115d052b4611ba0c25118f87a742d267cd19b4182ee2b9a30d2d06798202c3e1617ad055a9f70289a31e8f0f7c825bab1a30b1106a487b44cea170d1844885a6414ca22c1044d5fd464e222b30afa8c7b84566a30fd053287e242d11675184a685dc41312171335a8c5f8c2f254b518419828cc17c61fe3058987a4cd2a15d518b838221c9aa32b3515d05d5461ba60bd305f185f8c1626) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b0f2187c94be5217710f2585904182648f106c983422d78b1ff10549834243dca094d053a50f163eea69c4bee2c7fc41be617f305f187f8c15261f93068488c7c122248f0b4e2c31d410ea16e50f269fde2c38b1f0305819fde4ad895ec58bd887ec43da22e3ebb62c2434520d56c58ff89d11410021ff10fff82c4c1726168b226283424463e17710b20923c4131209a70b2682434125944c586968350c17fe1fff0b4987a4c1b2617e30ff18304c18161f4b0b798792cbe520bed046e82054193a6d4506e182c0c156a09a7047a82434159a0e2cb6a2c7ffc18c616cd053185d142d8a39db0693565163fe20d2d06a182ffc124a0d250fe29f11415464445068482a4c2d260d9305f185f8c1826168b0fa58792c1b860a4305f69b812f88b1ff13c228790c2f16744585f182a4c1a1244458f4485a22f08b1ff106a182e0c1b066f8505f182a4c18960d0904228370adf0b080105ff87ffc16260df30b4585e2c2ee20d41046e82904f92209ed1a408269c13d23b2d3af45361610725e7934bc9e7e43fe20d43065882744be0a0b8306c199a14f50a0d8505c2834241b860d9306098792acd0b08830b819fde2f50b1ff106968350c910a0be30549820cc3e160c4b068482f642f5a5f2906e1858e4197a0d4d0b998e52c3d4548858400834cc2c721e3905ec8250496a15f05a9829cc1419065605069985e2c2c721e4305ec97ca47fd60a32b982d17e49c0953058ff88350c17fe0d250fe283614170a0d09054985a4c1b260be30bf18304c2d16178b0fa58792c3c860dc304419b8167a7608dca702d5014e40a560585f1820cc18960bd92f94858e4665a1e42b902c34b41a66178b0f1c858e43c861fed05ec8338ca5f15405840082ffc2ffe08830b8194be48df20bd905f182c4c1a660a73068585a2c1b160c390f5e85d041982094117fd891ac6dae16930f4982d3411ba17e30ff187954102a0c0b0b7982d544cc145f984c2927e2f3f31fff0413945e42dad49f98688915e4def208830b819fde4a5f20bd9237c82f8c1a660929061c51be61a5a0d4306798202c3e160c4b247c54be61a5a0d430619828cc1c6609330bf187f8c10260c1306058592c151609f3247cc370c2f5a0ab50b668205411e97f7986968ae941a856f7985ff94ee417c60b5304198312c17b25f290494858e4166617330bf187f8c3d161f8b0b698790c44d60b83055e823728af30c8330bc82f8ca77169798fff87a9c2cde51798f7c98262c2f30a93118f824a4d8915e798fff832e4acf276798b588209aacf32c9f313c982628cf30ccb04e58296c14f616bb393cc2ff460560dfcb13cc7fc4a4c268b90f33824dc1c0e0c370b9b87b5c15ae08370b6b8320c1bea1783265c8335c130a63b90f58820c4a7720be305498312c1a125f290f728790c620636df0fc554ee61a6666b8b1dcc38443fe251b9061282894118a1e430bc587e2c17c617e3054985e4c1a121fd12478546e6106246b905f18312cbe521e430fc585f8c166666b98494878e28d730d2d05ff834cc2d16178b0f1c8790c1a525f29046e8292c3d3a7cd0a65cd6b4417fa0dfd389c8332c19761efb2ccc5a2e6fa720a7b06658232c2f562e412d68827d4ce727f093bec5dce617a2739920ac59ce648b60c00a39cc34b416260cd304b885c64463e0d290f498d6942f597d3985a182ff41bfa08bd0fde9c4e41996723904fa824b41c5a0ba339705c4e618020b2d06b58296c5f221695159885f041542179d0f74834543cb20b69062d87f2c12d57239865d87bec485659992eec9df62b8730d2d05968350c16861f0b062585eb41b8609ed0f918e90a90731ff12c68835c4e1d20d09058988c7c3d9a1e911e635df66eeb27bd92dec9c764192d7bd9ad6c85cfab7b353d90bf782afc117e4d58a9ecd136419de0e1f044f92542bbb308010ff885f843fc20811044382a1c2d0e0c8704c2927663e8a7f90b8ecc20043fe21e5104a88354419ce16e704f382f9c3e8a178304c28320ce0215ad98ff88350c1b1a0b8d0bc69e0a489a20bd1064185ac42f060875057a88fc41be544d9869682ffcdeb216b12264935643e5a0cad0f578237417a27988b7acc2dbc3ede4d58bbacc20041a5a1ec906e4835dc2d6e0ab70f5b826dc2d620bd104c287d142d7260113b7853566b0b241590bcf85d3c195e1e6f22b4826142d626f2106a485b4483a14159bd2c838bc149e0bd106418261496a24ee905ec858e2f4b316b10bc19c3c416e20b13064982f8c1826083306598312c10965f290f219edc419061f450f6756166e49208010f208590412827b990ba7832bc3cde17cf05ac82614b45216b1118f90742f733739907178293c130a7728b9ccc5ac4e1e256f104b8834943f8a0b13064982f8c1826083306598212cf6e1599985968d90c16854999860082cb41a760b3b0b9d87cec199616cb04e582f2c2f360cbb06cd8796c12f60bfd06fe8c0ac121a27111f9850a66165a09e906f489d1c163a1eecba4cc7ffc1af26899149d95ea42ef21726b44cc7ffcb6326099057c8209ac1330b4316478acd41bfa16892fa882d8c12b208491e8d924c414595b1984468dfcc92314b199f5d967a4bbd272192e8c50c66111a37f32c8c57466cc32167b0f3d85b2c13960d9b0bb58796ce2315919840282234923330d517e15c46618020b2d0bca8290418820e150b4a85f943e3a0ca10f74598668f520ccb05208300418820e15240c5c866121a75e90496838b419961f4d053d88f0a98330be30bf182c4c2d262f1ea20cc7ffc3df241410b5885c9a90330b2d0bca8266c14b60a7b0b4a87a5417fa0d1d048685f92afd30b2d05a185e542e461efb06658296c17760a7b0b4a82ff4fbd30d1d0bde577a618020ce104b083102ebd3090d2af4c24b43e9a3cc0a2f4cfdf4670179e99081829dab3d308cb0f6585f2c199609cb0fe5829ec7e3d7ee985a183734c5d16ee98fea828b29dd30d33059982f8c2fc60a930b899a542b5d360693574c34b43cba0b5d0bd654ba62e9a5b68b174c5c8c3df6) (ReplayFast.packedGroup 6 0x598d870285f6412f1498d860082cb4168617ff0bca8348c16460c570436879b416fe39210664829ec2cf61e7b04bd8fd6c199616cb04e582f2c119617ab0bcd8366c3cb61f3b172082434a11a0c410bf282a842d29508d8600832043f8275d4bf86c3004165a0b430bff87ffc2ed2083d3086823b42e7a1f3d069182c8c18ae086d05bf8219c72421ee1053d879ec8d520ccb04e5820e42f56176b17f587ba419425f74b086c2d0c2ffe1fff21fa907d4182e1fb7050f85c2410460a230453833243dc20a4106009603419960a5b053d920641bfa17d505508acc418821f152c5a56036180208cb061d831041802179505c882a8493320bcd0716828b4121a0ccd0fed820ec2d9609cb0b2d859ec173627110b4a50fd6180217ff0fff8265c19ee09bf05d3833243dc22c9b1323834ec199608cb24cc82e44460141f58bff87ffcabaa0d7f0fbf8351c1b2e0b97057b85bdc183e1e5f0f5f85e9c3dc274f505d282d242d1217ab262a821aae9eb17ff164f8e87c1c6e0af93f9a87be417f20d6f0b5782034e56a0a4121ba57dd61bfa0a7b066585eac7d561688b3bac2cb42f3a6b74bdbac332c2f360d14b5bac5c442faa1689068a889843f554375a8da87a24e8ea6974b6bac2614af1208b130bc9a49417c60ab906999dbc2d2eb17ff0b58979d4112208cf04c283844c8e95e758600829ec2cf61e7b066585b2c139608cb0b3585dac13b60c410b4682a84194208910b4a87ba413ca09a8ba3ac296c775674b4b23ac300417fa0dfd045e9ded490eb0c410f6585f2cb3d2407584e587f2c45d60dfb0f5d890aaef6b0c01059685ffc15420ca106c885a54105e7739068e82d64936a0ccb065d87bb4113a45b504a48274483a145b59e808274415260be3239c526d614d60d6b1595546d62f2a16890bd5821ac18d60ccb04e587f2c14560a7b0b5d82fec17fa0dfd2ccc82a42e56b3fa32c5a972d42d1142b5918f88eeaf96b1ea113e1572d61802202b19e59d2d63cb609cb0f3d82ff446560dfcac5ac232c2f960ccb0fe58296c14f61ebb393c5fcd62ffe218f26a894aa4591e30fd159a822f4119e1e3f06fe838442d221fbd329a827d4da6a202b0b445b4d68532302b047587f2c1ab56535860082cb41a860b430bff85a243d121f890b88829942e8a0b6304ac820bc7a3622eb05ac827a414420aa106b582dac11d657e9066585b2c3f961f2304de82c6c19760d9b06ad87bb42f8a1695044e832e43eca2711128d87ad42fc616930b3982bcc16160a4b1e8088c7c156a0b4d06e1832c4139a1e5504aa8360c2c920d55047a8c68414a575d5868a85a52abab0c01059687ffc99aa0bc90be485d9c13020b6d0513833243dc21ee906b582dac2ed608eb066585b2c13961fcb0bd585e6c1b36173b0f3d8356ced8a0dfd138888a1a99ab0c010fff93b942ca217510fa882344140e0b67040b8245c3d2e085706ab82c243f8e0cc90f709ad5415f21f7904b3822344ae56b55aeca98d54101a7d553c2a58d5612ce088d14a55f5561a8608050f7c82fe412ce17e706f39c7942d621783054b82434125a0e2d0ba682b34e4aa665506318370c2e0609d1219259956168633fb0b919fba43df66b692dd45c9561496164b0bf187f8c181616f3055a82bd298ab0ccb04e5835ac14f616bb22325e15616867d95054b82434125a0e2d0ba692e541b9a0d6306fe859ec3cf635fb0b658272c1c56176b1f75837a2972b0b4319fd88aec2e4629a1053d5f6563d6a6d94aecacfaec93316d95b00a8340c3e060b0306419fde41bce691505f182c4c1726168b264a97a541ba20970af4ac34b41a860bff0f9288c7c2d260d93046e85a742fc60c13060587d2c3c961ef506e185b34982a0896a64ac34b41a860bff065885ac4bd8a17e7398a8b3042d260d930bf18304c2c8608dd064e87d2c3c960dc3260a8225c2d9a0a630ba285b14c4297315840083524129a17710b20826243d0a1785059c82b9c103617290b6582dac1bd1691586968350c10161f0b062585d2c2f5a5f2906e193054112e16cd040a821f43dea0a630b5885d142d8a17e7310ac7b9c18d209e9053c8801c1ad54c158bc887b9c2d8a0c7d053182b34145a74e92874859ec668e0b38b00ac7fc41a8669e5065897b14dbca0d0904a69779417c60c4b35e297ca417e67dc50bf1821143f16520106e1577961be64a00b6f2c2a4c1b260be30609837cc2f161e4b21e293892d3cb0dd13e52527961ad609e8b8f2c7be417f217e706f39fb962d620c8305e89f2929dcb5ce50ba482e942d1217ab04358332c13960d6b053d87b2c2d760bfd2ef490a62b9cb1fff258c92994134209e12ef487b8411960acb0f6585f2c2f8e0c270f938329c1b4e1fa705338201c104e0ccb0b658272c3f96089b069d82eec14f60a3b063d821ac1bf61ebb05fe837f4485676c52ccc8269c124e0af90506923a4165a0b43220c919943f5a1f7d06b182d8c145a0a6506248cdea8ccb0b430bca85ef41746216ea532c7ffce9324999218c9c864f54a1f2706d38299c104e09a705fa9e19288cb429905fe5e1961a860bff0fff9aa94f54a17c706138329c3f4e08070f538269cec4a41a50f8182c0cfef20dd13cc49569412e2231f0b498364c2fc60c13046e8302c3c9671a4aad2c350c17fe0b1305f18237410160c4b38d2c20541b8616cd0f7a506961ba21fff3e5290c94134e17830b9387be45afa76c4bd52d82643df242a4b552c7ffc104e79f9304c832e4854b0bf9313c5f2961a5a0d433cc490c9417060d83379282f8c15261f0b062588c7c2f5a0dc304b885b943c9a2e3b0b895bc961a5a0d4305ff82c4c1be60971118f8364c11ba0c130bf68792c70f20a74a192dd49412e21f25118f8f6ec3c85752585898324c17c60c1306258212c9c4969258ff89f7141a126bc506c982f8c1826178b0f2593896be521e42bb12c7ffc3e624d852512979e417f260993b3c5289610021ff10fff9d5a4d2f279f9304c85c9c5afa0cb13b628269cbd8a594530e29f714878a6bc505f182c4c1726))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7d84fa935f61b4261bcbabed25f4837a2e4104fa99ef4596a25ab0b44525f6484234cb33de545f61686092d07168373478815e7d86fe921f45296088d2e3e8908411960acb2cf49c1f4199616cb069d82eec14762c9d10d0571f63fe24b5d2a6e87a243eba16df241687b34435238f91d02521f6e37a6fbcb83ec7b2c2f9609cb0fe5837ec3d765f5cb7ded2d74af7a41bd33de55ef68f7a67bd8fae85f5a8f7b34cb0bb0829843d9640750be55cef63e160c8b05f187f8c16261e93118f879c29b7b0ba306b18cfeaab7b0b430bca824b417460ccd1e608332c2fb571bd86d082034c37b45693574506f61802534d2f5ec3204d2b96ebd85ff85ffc3ffe0d7f05bf85dfc3efe0d4705a38365c172e0af7060f8797c3d7e17a7261e879242d4a09a505d287d2416920e370b4485eac3f56086b06359e374199616cb04e587f2c119e0d6b0ff58296c17760a7b050d831ec3d9617eb0b5d82fec15f20bfd06fe8d87448562efb04178936c16b26c3d06c787d7417be34cb1815827d4d5d21f0b05f182c4c1aa60da105b885dc470d61f31066885abc11720b39061487f6419d20da90f3c5b0f641964298a61ec5ffca9ba483d3c1e82be41c6d783d8bff8b27c19f20d8ea41ec5ffcbbba0e37164f8363c9fba1f5d2e6e82f7a9fbb086112108daac11960acb0f65967a4199616cb04e5829ec1a560dfb39a6837f2bbbb72dd2aee967729bbb3f5b25ae5d7763e227aecaaeec7fd484d165dda2b4921a28bbb0cbb0f7d97d72b3bb17ff05ef93374b9ba51dd8bb082984699608cb0f6585f2cb3d20ccb04e587f2c14f60dfb0f5d837f4485622eab96ec5ffc13420ba105ef93374b9bb171125f65b37617424268a66ec5ffcfe1a0bdeaa6ec30049eba0c8128da5e3762f56086b06358332c13961fcb053d85aec17f65f5d85fe966641bf94f5dafba85a242f560ccb053d92d7486b95b5d8f9c9ae7411714b5dacf48c854670231ab1b0e50d762d121fab0435831ac2d9609cb0fe5834ac2d760bfb39a6565762df21e78b4aec2cb4b73a7c5d06fe85e74ceea1709232e824341bca0995052d85f54f6e9465d8bea834542f36085b06658272c2fb60d3b0b1d9be72f8bb0c01053d859ec3cf6097b066585b2c13960bcb061d87f6c3cb61f3b0b8887f04132a090d19609be761686179504118288c199a0a2d05ea82f32b73b769d25ce5ae762df21fd8a5cec30042e221fc10f8885a5414b6165b0f2d8332c2d9609cb0bd5830ec3fb617bb0b9d879ec1bfa168905a185e5410460ccd051687f545939769d85a1824343d2a0a5b0f2d8332c13960c3b0b9d879ec1c5a3c8106fe5f27618020b430bff92fb4110a0c85054285a14176e16ef050f8347c153e17090b879d074a63a090d2c5a83104e63a1e950f2d8272c3cf60dfd0b4887ef4d239731d855083002a63b421d06fe87ef418021691348e8310411960ccb052d8be44903217d515985a47618020aa105c88364411420ca1240c8373c19961759060d821ec49b60979043782ea43e8a085905e985f8c11166ae8a10ec300414f665ed06658232c6f85741d860082cb42f2a0bfd053d859ec3cf60ccb0b658272c11960e2b0f758366c3cb60c41055082a443d2a16950f4c82434d7db1f1d0bf252fb62ffe534d06bf87dfc1a8e0d97057b8307c3cbe1ebf2d768363acbdb0b2d0bca859ecddda1e7ab4f6c2cb416862efb04d1824743f76168304e582deadddb16cb04e58366c3cb61695068e85f92f5db089128da56bb618020b2d05a185ffc2f2a69ad053d859ec3cf6097b1fad8332c2d9609cb05e5878fc119617ab05f58306c197609bb0f7d838ac2cd6081b06cd85fec1c361e5b04ed833ec2d360c4107088ae8415420d91045083284119e0a910f4a85a54105e3e210fac87e241b1209f5343682ec411f2546d0532929b42cea09e50f7687aa4117216af3ed682d0c16c60963062e529b6165a0b430bca85a342fca0d1d0b8e8218c128609630b91551b62ffe0aa53ad685abc130a706cb436c5ffc667a0e36b836c5ffc176247ad0f9f85a3417a20df906b787d142d620da1241c51eb6165a0b430b3a82c3413ca50cd070287bb43f067dad8b918218c805a08bd13955d6b63ff217f90b46859d413ca1ea920665a6b617fa0dfd045e87ef4ae9a51b50f4482e44180217ff0f1f9fcb419961feb052d82eec4b022b31070887e241b1208910b4882a841b222f9104678bbec3d2a082f0fac85c341c6e0af9201689cac2d5e5bcd045c5fcb62ffe08cb05f58306c1976087b0f7d96664485608cf126d820bc3eb23f551e8d838443f120d890b489bf34999a43cd041c9a4b41c6e3b9d15865a4b6168617ff047c9eb341ade1e790ba282d8c3efa1723044e8268cad9a16cb0b2d8c0ac13ea402d071485c64124a582d221682f8c15260c532e1c8f4042d9a1648a216c2c4c1b420b70ac16c7fc41962482d86849c0b63d261fe306459aba2805b0cd305f187c2cd5d16fcd8bff835e4154a5bcd0bec85abc12f244ccade6c5ffc107216f90bfc835bcf59a0e36a1e6d3334107275cd1586827d4667975cd85a185ffc1c6e08f93d66835bc3cf20b630b918268cad9a16cb0b2d87b6c11f6302b105485a32ad9b166b040d91da411717acd85d487d142d6208593f5487f4c7a02231f040987b342ca61648a666c5ffc2fb216af0b3c913361452098506b785c6417521f451028543362e1a0b0d2cc6503362df21ff90bfc87f642d1a0b310f9c55d3690ea0c00b3a6c5b2c13961fcb0695837ec969b1ebb39a6c90ac10a1534d860082cb4a4c2694d06208232c159659e9066585b2c14f648190fcd8e40ad29b0c0105c882a8411420ca128da920643f12089106c48212419967b4105f58306c18760cbb044687c34c89a16950b2d8796c2d9609cb0bdd85cec3cf6216eb226c2cb4bf1a0bfd06fe89c441a3a0d9b0f7685b2c2cfa0b3b100d57e36165a0b430bca859ec3cf6097b0b658272c1796081b06cd8386c3e7617e5051685c743e3a0bcd1afd8798c2ec6598d0b7c87f643e71) (ReplayFast.packedGroup 6 0x755306bf85dfc3efe08ff06a38365c15ee16f7060f8287c3cbe095f0f5f826fc2f4e4d5336a9c2974dd794d538bff94e4aeaa70bff0fff833242f8e0c27051387c9c114e0ca705538369c174e1fa704338319c14ce1667040396a8c2e6a16a70fd09c78ad4a717ff0fff8301c19920b46b129da1a410020bff0bff87ffcef2617010f808201c120e09870bc38791c1a8e1f4705638271c13b20de3065a82974c2454f93bfd189e02ef2717ff38c9835fc3efe0d97057b8307c3cbe1ebf38de54e4e116a0bdf0fd094c8afb270c010f7d837ec199609cb052d87b2c2d7634cb13c08ad0c51660994b8c9c300417fe1fff2189826342d2e09970fbb833dc3fde0c5f0b2f85efc3f7e0c7f0f3f825fc174e0de3065a8276459360d3b059d85cec3e760ccb0b658272c179608cb065d8366c3cb6097b3589826843f420ddf132387c444f02531306208243417227f50b589d144ca62655dd06ef54c4e699627813efe50c4e8c261665070b821dc15de0a5f05af8337ce379451384fa986f2f2270b43064a8296c3cb60ccb04e585eac3df6173b0f3d824b41c5a517d06fe936f417f94613ae09824143fce0bb70b778207c1a3e0a9f38de5084e18025ebd3e4e5704e97c60ac906b385edc18ee08f704fb8203ce37958138bca85f6c1a760ccd04965404e1a7608912ade5004e168657e3047e82df43d3209450b9155f8e168609fd06ac82ef467555be385fe9b3f41bf94be3a6f18594416ce0817048b87a5c10ae0d5738de5378e3ffe41e30be38309c3e4e0ca706d387e9c14ce71bcb8f1c7ffc2e6a53230b535078e17fe6ae3158d89eec196a1fa104ff8295c1bee171f0baf9dc8ad5c70bff23b18e4041bc616e30f7d837ec17f609ff052b837dc2e3e175f043f833fc199609cb0fe5834ec3d960c6b36be8ce04eec63ec11e10820b2eec70bff065f828349af94763a2d19ad8c101a4362b5b1c2ffc3dee0df70ffb9d58c14ed436386d09e58afac70c011a2d8214411421678bab1c276480c555638562832c43d221648bcb1c2ffc14ba616304ec827fc14ae6e62b0b1c2ffc90c644c936319b98e2e3e175f043f833fcc3796663b131831041802173b04e58796c3f820994a931c34ec5c816263860085cec13961e5b11485b18e88c60c9f046f859fc2dfe61bca231d8c8c3fbe498d21d18d32a90c70bff0fcb8295c12ae6322a031d968cff470cbb055d85aec642a77a3866585b2c13960d3b05dd829ec1476086b39d1c5a241122084910b750e8e119617cb066587f2c14f61ebb1c909968e4f026322a2d1c2ffc162a1fa120d18276413fe0a5706fb97c8a834779e904009828c1a0266a30bfe87bfcb54566a3b551858f42dfe5aa3852e98c8ad547080107008297490d21f0b064582f8c3fc60b130f4987fd43fe23cab34518302414122ffab451cb48468826efcb851c5ac42f0609b8b051c2ffc13fe0a572f91c5c7c2ebe087f3b91c33fca64557238bd5831ac19961fcb069d82fec125a52e9071654c8e3fea65dcb191c7ffc8a466123068382d9c184e0cc933be87d7414ed45238fff87e1c122e0ca7066499df43eba1e9eb091c7ffc8c460be104038281c1992677d0fae8311acc470a35184b5188e3ffe542306e38795c1aae0a67066499df4187e6c2304fa91322d84774230ffa91322e847294b0b9b5508e3ffe6efd0be387f1c3e4e0da70fd38301c19f21fff2ae18249cf1ba40fd2be185d242d1157c38fff9ef0c13ea7f42bde1c7ffc125a73c338de8209ae7870bb13ae18f0843ffe09a726e18ab32db8730d50b445370ea8065442bae1c7ffcc38555c38fff830643eb268c30f249cb0c13ea46c304139870e95861fff33619f60abd870c01059685e541a3a0dc105f259b0ea80643fca361c59c418e20a7139de9aba295870df504d35cb0e81861fff1d669530c134e58c304139500cfbfa5442aa61c7ffc87fa540304139630ee05a231eb461c7ffcf70609a727a1827d481871fff3fa1ceb34111a4d7d041353d0e3ffe4543046485d24a30608270b4485eac10d60ccb04e58296c14f616bb05fe837f43eba16a7181582684b5d14543b921837d43ffe61bd04139a90cfc867a433efe8ab32fc871fff04fc85fe42e4e0b270514826149b066ae8bd21c7ffcb6322accb521c7ffca8062accb921c26841bea67833efe83684a8855c4385a18233418922dc119fd5510e3ffe08270fff96c6413f217f90b9382c9c2f060c83357487c2c19160be30ff185e2c2c964e24b3c1c7ffc2f4216a6bdc1d040c13ea51830fff98e0c87fa7d82b1c1c7ffcbb067d838bfa85a9abb071fff04069d00a9b071f0b064582f8c3fc60d53066987d4c19d20ba90bf490642a3070c010fff85a94134a0ba5046485d24104e16890bd587eac10d60c6b066585b2c13961fcb053587fac14b60bbb053d8286c18f61ecb0bf585aec17f60e0d05fe837f46c3a242b0b53822f45df6302b06938936c13426103218182c9cb6ba0d390f6087f64188217210f909657286070a2904c29aba43e160c8b05f187f8c1aa60cd304d98592c19d20e192f948266411496103b1fe8300282071fff15969aba42d4e1f0b048682f8c16266a0304d0967f487f96a038fff9700c174a08c932018209c6e560b26ae01c7ffc87fa45693a01c209ca8073b5317a95900e18021fff04d2823242e9208270b4485dc42f56086b06688332c13960a6b0ff58296c17760a7b0b5d82ff41bfa2efb1815822e4c7fb09c123b450ff6e4327dfd869d85cec3e760ccb04e582f2c19761e5b04bd9c9e2b3fb1fff046485d24104e16890fd085eac10d646790b535bbf6199268692a7e85944102e1e97042b90bf411f271bca57ec2c441a9a0988a97ec202c98320c0aa17ec259c5296088d17f95b3f61686092d1de0838b2a9fb677d067c87d7491f978fd853985952b1fb0bb3253485eca91fb09ef058b8277c2fbe477ca07ec34ec3e760ccb05e5825ec8bb9777d84659ada4e0f9677da8ee906f28efb5e7d053d825ec19960bcb046585eac3e76757d36be8f8841259)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb056585f2c117a1fbd066585b2c3f960d6b044d82eec14760c7b0f5d9199448561fad04f682c74179e1f7d0bd685ba416b20b6305c1820541b520a650f4285a44e2d60be305898334c2e321f410bb89d544184a0858b8b5c2a4cb15646f9118f8bfec15a2171335a892bf2ecd730fd159a82974431e0dfd125d9362c16d60ccb0b65830ec2f7673a2be35da1ac61fa2b35052e8863c1bfa646ba6c58332cb2163c2105165a1ae1a5a09a118bd8832c8ad250a110c78232c15960ab5066585b2c17760a3b2332827b42f5a0b83040a85bd410160c0b05f185f8c1626169317fd5d6ae8b56317b2fe5837f28b572b35172087a342db60ddb066582f2c19761f6b1c0a5faae107240ab053782974431e0dfd2ce590aac41960c61056585f2c2d961fcb069592d32855730fd26c5907841996092b05f58306c10f617d9126d9f58ab1571ff10549833cc10160d09055a9172a815716b10bc19acaabe570bf90f7c87cbc14de16b10bc19acac1a9e5b2b852e9d772d657682b04c2834b417fe09d13cc490c9483a208832568534ae18020b2d0fff82d942eca1eef0b2f85a0414da0aa704cf832d41992083d0f7085a5414b6165b0f2d8332c2d9609cb0bd5830ec1c5617bb0b9d879ec84570bfd06fe85e5457420a9123c591992a857083d3c89590ae4f5616baa215c319c19922b1b23455a0ae17a20c8304c29b5d41a9258d1212495e22bf9720cb063082b2c3d96674d0be559f2e3ffe0ba731e58377ab7970bff0fff87c7c114e0def31e5cac6c9de543cb958d8e87afb970bff0bff87ffc2efe17a705ef822d499b945cb8f66832c419e959cb86fd8a95c417549cb85ff9872c19fe6ef2b0e5c7ffc95961fa7377957b2e3ffe68d3071353b2ed1a6207abb65c2ffc2ffe1fff057f82dfc95960866b565c5ffc80954acb8664832d4d19552cb8bff835fc4e5d42cb866582f2c6a755ccb8fff82fe43df20b272af985c9ac99717ff0fff835fc196a1fa6b465c34b41a860bff0bff87ffcdf161ead0b1e878f4127a0d3d04638215c13ee0d1f05af85efc19fe16ff06bf87e9c13b20de3342583834ed16093f051a9d92c17f21ef90f5782dbc2d6217830ff282e849d1650a1047282ad4a5fa16f4bb25d5ea4591e0ba10ff282974431e578b06fe9e12c61fa4d8b070885a44b8970ccb04ea9642c1ae60a2d05f185934f1f9784b90659ddf47cdd684bb46982e3a90970bff0bff837fc1bc608fea025da34c1b1d7f8b90658906c50c96f8b870693e2ed9ba0a5d226455e2e10d62a57113251e2e10926ee8bdc5c5e542d1217ab0665828ac1ad60de9054c82a42fb170cbb055d9de8c2d754d8b859682d0c1ad60bbb06f490a64163a0abb0b5d85b2c13960a3b06fd91994177a0c991ce453a2eb1fa6622bb45d36a4ad1759e91fad917a28d170bff0fff827fc158e16c7052b8595c1bee0bf70b8f87c7c2ebe087f063f833fc18ce7f730bb48b27c166e680b04fa95c2c1af26cdd05ff820fc121a63f3065f5dc2e18920a64ab85c2be4b0166cdd059682ffc2f2a083f04868297444ca710b0b4485c44b2160ccb06b58266c14b64a0b3205837a2b21708cb061d8ce049c15710baf058232c19960d3b3c05828b2bc176ff31b20828b29c170b43339c85a24179a3d1b0fc485d8c727609e8a505c30041ad6089b06f4827a4194217c10b4488bac3f120a5905325902e17aa6bed0b4a5e02e58822e20ac05c2ffce1e5680b85ff95fccc3e6083ea805c2ffc17f21ef906d7957cc2edd6ff38b9d8272c2ed62864abf9c2c543dc2259b3af996fce7f46526306658232c9be62e40b1f9c2ffc17f21ef906d79fb942edd4df3b33183002ebe717dd1d4d557ce1c1a272f0f858322c17c61fe3058987a4c17422f1eb0f9c3834dde541f386279fbced1a66d732c595bbce15f26cdca779c2c54fe1976f38fff834ec2e761f3b06658272c179608cb065d85dac12f624a905fe90a6413423afb2ef48209c2d4e0af90706945a2b1e71fff07139a34c9ee570f384d087b8484d2083ea079d62cc11ad7f7385ff87e3ceee64f73bcb9962caeee70bff346987e3acee716e11b3451dce6cd27b738fae8267ab6e732a910f087aaca76609cb054d85cecb886092caeb9c38c41ae96d7385a19e5cc1c46092305e382d5cab657973b43482ffc3ffe4a730bd28e4041bc61efb05fd8595c3e3e0c7f06338332c3f962afb12da831ac78aa1688a539c2ffc3ffe4fb333d98305c176e1f1f0b848229c52960c0104fa822341a1a0def1fbd829046366089b06658232c48420c4104508f80a9f672f07044687d741bbd67b38fff9d6cc3f8e2b2d33995aeceae460b42a5d9c5e5459960c90a9d9c2aac3d560ccb04e585eac3df6173b28be5d6ce896655b38fae99ccacb6749b31ef885a242f567eb30fd5526ce596a65d31ef88232c15967eb3866585b2c17760a3b164e5dace11223f7b060085a2410d609cb0f6588aac1142387ca959c30047be60d0d044885a2410d609cb0f6588aac1142307ca259c2ffc85fa1656ac59c2ffc3ffe0b37051b8275c17ae1f3704138378c196a5aa2a799c7ffc11920cc9041359cce17fe1fff219982cdc3e6e17d704138378c2e6a4062a199c2ffc3ffe453306338599c2d4e0de30b9a96a8a8a670bff158d9bf4c13fe0dff06fb85c7c2ebe087f067f820fc2dc2088d351985e94720239ab0f7d896d440996a33a919928ce41e6310d1720548ce17fe0d7904fc85fe47ef6176f06d78f14c125a6ae90fa687c2c1916288705f187f8c1906178b0b2585e0c1bea4e24b7e9c378cd6c653d323e98994c7ef547d39079824b497a6310d1b2052f4e2dc20a3f14a554f4e111a0c47061f87a7c147e0cf9052e923f2eba70a650fdc824e2cba754d3066585eac490e3f551a965274e17fe17ff0fff85dfc11fe0b4705cb8287c12be09bf0bd3838dc3e9244d30bd28e4043df60dfb05fd8332c13961fcb0f65831ac484216892a69cfd5478a964d386188d4ca89a717ff36a9822d45a1968d385ff85ffc3ffe08f93129831943f4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f06338b27c101a0b36bc93c3004165a1fff06f19209c16ca176504238345c3dde165f056f85a04154e7a272a158267af44f6a270ffa82f5ad44f0805057096dcc2d1217ab06358332c3f96089b069d829ec7a0e0bfb071695dec13fa1fd51a345209ed0d21fff3fe38599c9de67d82bfe3c2d0cb78e0e23049182d5c8f8e080d0f9b51f1e100a0ae1251956f1e808e7846b5e3c2ffc2ffe1fff0bbf823fc1a8e0b4706cb82e5c15ee16f7060f8287c3cbe095f0f5f826fc2f4e2c9f071b9bb1c72027d93334d82f7add8f1ff53ee553b1e2ffe4f473d639ab2c8d8f49d306c75eb1e3ffe54c706f19731c108e0d170f778597cf18e0aa6ae63c7ffcfde60e270f8397d1aa98f0bff06ff87d7cfee578c7860082cb4be8e0b650bb28223cd1a60bd73fa3d9dccf6e55f47bf798313ca88d4f47860082cb417fe17ff0fff82104179217c90fe482c1c2ece1fb7067b85bdc17ee0c0f054082604144e0cb706f19011cd1a616770fab85b84b48e5b730b4485eac19960aab069d8f41c2fe20e2d2a7d82f5465c55a4784fc837d416ee744729d99aecca4c616890665838c411563518ba23ca86465315447bf798a52c101a08d6bc23d3bccb79667cb0b8b859dc593e080d0beb5011e3fe20d43058a9261c120a0b050b828205c1b6e17b7067787fbc1c3e089f21c39fbcc161d4387964f8e87c3dae0af93b459d41c3df21faf385182acc2fc6088b13975261e10020d2d2103825941aca0bad05c38285c122e0c770b778217c18be0b010b569881c2ed22c9f1d0f942a415f20e0d3b458367cea0e0bf90f7c82cbc18de6b07045882314129217830f669172c14160e0b048587f8c10260c1305298254c3d6655630fd482ee2d60f16b10bc185bd410160c0b05f185f8c16261693215a8fe02ea0f2c8f2bd496cac4cae71070b449d6ac3e9a0a2cb883c2d0cac0e2c9d05e682eec1ac60ccb06fe832ec49515607861d828ec199616cb056587eac157620cb12549282ac40f7ef30f875081e10021ff105a191bec1102165104a882d4412120d670ff385a5c2f2e1e57040499bec593e3a1f0f338383415f2768b0f8b8b2bc146a09a1377d8acd4af525b2b0673838442d1208490fc4828b451fa0acd0bb1916ac3d6a33fb0ff2833d43e46378504059fde417c60abd06728db5addf71ef905f387f942f065a68b37ddfbcc3ecd46fb860082cb49cf60ac905e485f24120e17670fdb823dc19ee09f70540859b4e6f554fb844885a242f561fab06358332c2d961fcb0b75834ec14f60d2b06f582fecb7c64013042855dee16860bbd0b4c8b7042e455b7b85a182f0c1afa27fab9bdd75ec6851537b862287a6412720d312809575eedcf60805057082ba41ad60b6b0bb58332c2d9609cb0bd5830ec1c5617bb0b9d879ec14ba422ab73ddbc6c3ead4e7b840087fc4bd7617010bf087f8418220a0704c38791c2e8e1ec73f5d85da481520e0d25dd82fe43df21687382d9d7749bba0a4727dd825ec17961f3b0ff28a394159a3e21051653eee17fa0dfd045e87ef4bbb254dd0b8883644ae994bbbbd348b23caf520a47051a9a6ec566a30fd052e82ff41bfa08bd0fde9362c3fca5c4ab4ddcc5ec1bfa1fbd0ff289cbc678209d4bf5ddfbcc2e0d5ebbba9d9fbcc171e08b70f478263c2e1e08e7295d827d452961ff5207954aee9a766cbb1fbd8a52c2de225aab65ddd2ec14ba4ddcba5ddfcec596a40bb0686942ec740a0bfd1ab08332c71e150bbb2d994acced6540bbadb98d5cafe772421046582b2c3d960ccb0b658272c11360d3b05dd829ec1476086b10d085a2416862c9d05e6879145b814d3bb78d903caea770801069685da4c2b616c90f64827241b920b6705db85ddc3eee17f7164f85d5c1c1a0af93b45879dc14ba0b2d05a19d774156e63db164795ea4431e0dfd3c6d822f43f7a6a9b10658232c15961ecb0be58332c2d9609cb0fe58226c17760c7b06fd87aec8cca242b0fd685adc3efa0b5905b1829943d0a16911b4d83862c7b70bf90f7c87adc136e09853f6d8832c11961ecb0be58332c13961fcb053d837ec3d760bfd3e6d837f2fdb778db070885a441a761f3b066582f2c119617ab04bd99ce417fa0dfd0b5b822f43f7a49d8be6dc22f43f7a242b0b5b82d643e8a0e191fc882e62f1b70e110b4898d6c17f21ef90f5b826dc130a1fe50bc185ac41b720cb3055987acc17c617e3060994fc415e6090b05e8881aac6b72c8f10c795e2c61fa0dfd045e87ef4566e0cd305f18374c9b160ccb046599ce4f81216b6b0adc5fd4acb6525b060b8207c4a66669b04eb5596e131a09970bdf8b26caf520d79040293e2c146d525bbc2d87a5c1b7e0a7f379482be4ed16445b3aee82e84575d445bbec5892a2f0b75c9b1d0f8b27cc0b6705b9254936a4fb15605bbaee9fa6c1af20bf90f7c92b2c2e6e0937066b85b5c15ae09852b4587f5c1a861fe50bc18da144e5e62a90f858322c15160be30ff18204c2f16164b0f7997ca4156a1e43047a85c0c468d7e9b964795ea4d4d2218f2bc591a6c1bf9669b857c9a32a8d3775ab2fe58c3f4c8d56a9b861d828ec199616cb044d9362c159620caae4dc30042ea21f51042b9bc6c12ce080505708ac143de20aab04d58332c17960cbb0fb5892a488c96f1b857c9be2a9e370b2d05ff85ffc3ffe5d1b0fb68331c15fe0b7f04338378c196a4ef33b6587f7aba370c0105ff85ffc3ffe6869208d87e04172e16570fe38378c196a4ef324e585c5a823717ff270d9272c1afe6ef2a70dc5ffc3ffe4c1b0b7b8257c2f4e7dcb0bd28e4043df60dfb06658272c1ad61ecb0b5d9fe2a98370bff0fff91fac2f4a390106f187bec1bf60bf70faf833fc18ce083f06658272cb0160d6b0f6585aecebe62864a3f5c2ffc3ffe4beb0faf910aa97d71fff269596f2ccf966deb158d977ae2e6a16a6b6f5c20041a5a0b2d05a187ffc9de616770bef85a9c87960cc93b4585b7cbe5657a9164796cac1a9e7eab0f979d6ac3d6a7c6b0b58829bc1a22766b04d08c5ec4196456910c7837f4b396) (ReplayFast.packedGroup 6 0xda706338299c100e7e8f2d479363ce81e7b77056c9603c3e9a4c0f134987ffc565a16a717a989e04c8563faaa6c7c7b64495241f70b5d87aec19fa0afd04e587f2c57b6086b0be58ebec7f557e8f8fff8209cbd960af90bb487b649e3641f70706977aab51f6e0f0f6c907dc126a1735284782aac2d5609ab066585b2c179608cb071587dac75f60de91a1d9223e180217953cfb5423e18027b0f1d7d85fc417e23fab049885eac18820ccb0b5092792f61f08cb056587b2c1b960ccb0b658272c1796099b066d834ec14f60a3b04358236c2d120b430fa6838c4185a17f105e68358c2d6a1efd2f61975cadc1f740f3dbb82b64b01e1f4d260789a4c3ffe2b2d0b538bd4c2fe23fab0f3a85eac132a0ccb052d5303e45820aaaba07c7ffc2e6a2accb207c28ac15564bb30bf85603e125a0d3b059d85cec199616cb04e585eac1c561eab25d98feaaefef09d9065a907dacfef7d69167b907daf7ef1ff5278d56fde179a33fb061d8233419960d3b049650fde2ffe2cf705a3577de168617f10bc48eb14185955f78ff287b343d621ef4bcfbc5f04192159f785ff85ffc3ffe0aff05bf832d410cd41f7859682d0c17fe17ff0fff9eddc2eda1f6d0476858f41a460b230fa38331c3f2e0c570f7b8247c1abe0bbf057f82dfc10ce0de306648e48414f60ccb04659dddc2f1e68d3069b8908477e6088d0fae87f7aeeef2c9f2779834dcde361fdebdbbc5ffc3ffe727706329a94cb2ee08ff05cb85bdc143e095f04df85e9cbe6e6ebd120d82d244185597785ff87ffc19924f330be38309c3e4e0ca705538369c18ce0a670b338201cbd964ef30b538383415f261cab93bd029c8fae5f37281b964dcc66e0de327db9e1dc3f6e1eef3f7985c3af0ef1fff283b9fedc1a2e67b70553541de3ffe176733db8289aff6f7ef32c798239ccf6d4fb7867b8597cfde6098eb3dbc3004165a54b7395b82104179217c90fe482a0413024047241b822342dc243370f52827e4956e1689396b85eac3f560c6b066585b2c3f9616eb069d829ec1a560deb05fd87a64b7c655bd20099aecc10a14ab7938c8e94ae56f0c0105969b2dc16ca17653fa38223ad96f404714a582234906d54b7a59b903ccd1a6088f2023920dccefa27810f5d87f2c2f9634cb379b57cded5965436b79bd40dcb26e633720798378cd1a6088f202394cdc906d4b37865b9a34c3ead5337a7c99084ac66f6537060050cde18020bb12a1b940dcb26e0de3349b994de170217813f7987c1ab26f0bff221b5a4de18020b2d3c1b83004165a468b2023920dc111a5b73205d85a24179217c90fe482a04130217ab396b953ec199653b335d985cac2dd61feb3feb8aeaaa86f17ff0b7b91b1a886f0bf72a635e0de16ca176523b98223a906f16773f798323aa06f0b2d067682bb483e57fd7860082cb417921fc90414859dc111a537aa3ebc3004165a0bff0bff87ffc2ed255970b3282d942eca16ed0bc38211c1c2e0d17043b82bbc3dde0a5f0b2f8257c16be1f5f066f82b7c2d020d810536835b4154e0de336cb9765c15c2677304cf82974c5ad72d78bca891f4152162d7a9cb83434191a1f9f33ab85cbc3ef270d705fe9255c1bd248d7054c8253a91af098531545c35e14f6167b0f3d8332c2d9609cb0bd5859ac2ed621eb06f459d5ef2ae7357053d8332c11560db11c825cd5e17fa0dfd24ab827a4caae0ccb069d8aa0c6ac2478b1d025955e3cd61e5905b45e55ee0ae0bfd332b9255e1ad60b6b0bb58332c2d9609cb0bd5830ec1c5617bb0b9d908aaccaf09e906f485ca4d3da3a830522828c488ae0a65064d82a6c2d9609cb040d87aac167208790f785115e18f217b90f7882ce4668e16aab82bc5e542cf61e7b04bd85b2c13960bcb071585dac2d3609e906f485ca415220a451c82831e414c95397adb99ee2c2d122c2105fe5765ec14e0bd6b6cbc35e4100a4f1b05eb5565ed0d20bff0fff9469ce74e5f670be387f1c184e0a270f938229c194e0da705d387e9c18ce0a670b338201c9de616a728739239c93ce3afb052e83004165a4617278b829ec3cf60ccb04e5822ac19761eab0bb587bb455ca09e906f4835a441d608211e7553c5e17fa0dfd308b8332c1ad6089b069d82eec13d24299055d85aec2d9609cb0b8d821ac1bf65be326c596ea4b6f6177d112d829942d1217c5063c8e7b2c22f0c3b065d91ea48bba429905b585b2cede617bb23325185e165a1fad32f38332c1976087b0f7d9f05cede65fe6be0bc30042cf61e7b0b658272c3e561eab0bb5827a41bd216a90554831042d420bf10f788ccf44de95fe785a185e5417fa0dfd23d496f8c853209bd121587df41a1a0b6b0bb58358c16c616cb04e5828b43fb60a9b3b8583332cbcf0b2d06b5829ec1bd20b1d05fe5279e165a0b43046582b2c3d9617cb066585b2c13961fcb044d834ec17760a7b051d831ec1bf61ebb1254967a4eefa0bfd06fe890ac8cca1fad0fbe8358c16c60a2d05328312444f948e78fff9bc6c104d50e78fff835e4100a6f8b041357d9e165a0b4305ff9c19c15da17fd07118248c138e095705ab87fdc193e08df0b3f85bfc18da17c306ff9919cf4ce0a3f0f70820f4111a090d0f9b85afc15f24e6705fc87be42f5e7ee504775399eaf16218f2e3385e5417763ba0bd33dbc6c3e6e080505708343414ba578b10c79319cb8cf0ccb2c859c42a98cf179505dd8952c55056467a3e387cdcde360a3f0f70820f4b7e57067a34593bcc808e09df0623829dc13de0b17061f87a7c2e2e0ddf06f7859dc593e60a70beb5ce9e2ffe1fff0fbf823fc1a8e0d9705cb82bdc2dee0c1f050f8797c3d7e09bf0bd38b27cc14e0e36a8d3c5ffc3ffe17a51c809212c3df60dfb06658272c1ad61ecb0b5d94a9c172e16f73fc585e9aa54f0bff0fff8378c13fe0ac7052b8595c1bee0bf70b8f87c7c2ebe087f063f8319c593e0b373053c2be4823540a7860082ffc3ffe09f527639af1ce64e0841058382fdc181e0a2706f196f1ae64f0bff0fff9e49c1bfe16c70b2b87c7c3ebe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b060587a4c2c960e33068497ca43d9a40ff0bb782f6491fe08cb0be58332c3f960d6b0f5d837a413d224bb0614825a41b5e64ff8f768320c147208a904c28f01a91ff49bf3fbf82aac859609aaa07fc5e0cabed7f7f85ff915fc19961efb0ffd9cdfc3e621ef10668828c4f9220c8306d75cdfe16860bff1bc289c9413067f790bb787c8c2e460dc512e087d8a8aff0c0105ff926fc1ad60de904f4830a4a47e1ef10f9885a846f0a272506208290c17b20ca90f94836bc780e0985051c5c9fe17fe1fff24df912fc2f4a08651c808378c83ee1efb04fd837ec13fe0ac7052b837dc17ee171f0baf821fc15fe0c67066585b2c13962b1b069a82aac1ad60d2b0f6585aecbb7e242105f887d74d05e1f8eaedfc2ffc166e4ecb057c838342ed24f1aa2dfd26fc18ca1fa528df907da937f17ff236f8257aa37f0bff0fff9eafcdebe0cc9046489eec2f8e0c270f938329cc6bd7abf8bff87ffc3efe08ff06a38365c15ee0c1f0f2f87afc2f4e5f373ee587d242ed2743ea25fc2ffc2ffe1fff201f835fc16fe177f0fbf823fc1a8e0b4706cb82e5c15ee16f7060f8287c3cbe095f0f5f826fc2f4e4b692f9b9f72c83ee1769059a878fc887e743f0570964fccf9d793f9160835aab27f1e89052e85ffc847e0ccb04659b8fc1ade17f5231f5b8fe1802263b0bf882fc4186227f2a31fc7fc42f0652cb1b428322cabee355ca91fc300418623b44a11fc2aac2fe20bf1061882e24b2bd743f8bff838dc15f27bf6a21fc5ffc1af208050f7c82fe41c6e0d6f2af985aba807f67f724e79bd7c8dbe4adf06bc8369483ee27bb2cef82ffc3ffe17c7061387c9c194e1fa706338299c100e17350b539e77c104e5ccb27655e77e17627e5eacefc2ffcefee2b1b04ff82b1c14ae0df70b8f85d7c19fe66df059b82014d25d66dfa8059ddca8dbf0bff0fff87d7cefee0aa6a56fc2ffc3ffe70df0be38309c144e1f2704538329c1b4e0ba70fd38219c18ce0a6704039317cfd1d70df85ff9dfdc17ee1f1f057f9757ccebd6f5f85ff87ffc1bfe77f70b3359d7e17fe1fff3caf85f1c184e1f2706538369cc6bf0c6705338201cfd1d5d5f85ff82ec4fcbe77f706ff82fdc3ebe795f862199ebab2bf0c0106b58226c13d20a6504508296445d57e5f85ff87ffc184e0a2704538329c154e0ba70fd38219c18ce0a670b338378c98be0da50402907dcab66207aa62fc7ffc188641cf04d397fbcf6ee26850f6c8336415b2649f274f912bc18020b2d05a185e54a03e08cb056587b2c2f960ccb0b658272c3f960aab04cd8296c1a760a7b2c09831ec10d60dfb0f5d837c4ab7a0bc328be87b04759a27810b7e87df43f5a179d0bf2832529d3f566f134987ffc3eba16a70b44830042f56086b06658272c15560a5b0b5d85fc44f022b4304ca87a845585649f8fff9f87cacde4d2f06658232c2f360cbb158e830044f02471f0bf88c3541862173b3e5a831028e3f0c01059682d0c2f2a16ab0f55826aca76616cb04e582f2c2f76173b0f3d8256c125a0e2d15a18c084119a1ea1068a8358c3f5a17bd0b7e5f87e803e0ccb0465832ec165a0b430bca9407c17e216ab0f55826aca76616cb04e582f2c2f76173b0f3d8256c125a0e2d2dfb8eb34119a0d6313c082654fbd216fca80fc7ffc5ea62b1ca00fc2aac1a763006aff7c2d0c3ffe09350b9a85a9c3eba26850713939bccdde59ef1d7d8232c15960ccb0b6582aac11360d3b051d837c42f120b891362830b2b3df0bf1055585aac1356343b066585b2c17960cbb071587dac4952488f06f459bbe1802566f37b7903bc199608ab061d832ec495254ef0bf8826ac4c760bcb0fb58a692a9df0b8921e785dac3ed609cb05e582a6c2e7609ab2efb8299281df0aab06b598f3c2fe16f6f859682d0c11960acb0f6585f2c199616cb04e587f2c15560d6b044d834ec14f6171b06fd87aec2fe224a90bc482e2413d20c2d053285d8c18f217c50b91859a42cb21eed04de87bf29cdf5c6f3337959be13424c6eb337c5a242f56086b06658272c15560d6b0f6585aec2fe224a921e7571be895e26931d7d531be18021fff0fb885c84bf5e227b0b9a85a9c181a08e52837c9cbc3e160be305d99988abf5f7b77056c8e58c11960ccb320759ebe17fe77f704ff82b1c14ae0df70b8f85d7c10fe0c7f20e7832fceb9e552f134282364c89e59af0b708d18ab35f78af225793abc11961ecb06658272c15560d3b04359b70a9d5f0c010b4485eac3f560ccb0b6582aac14b60d3b069585fc41c5a3533060082ffc19020c21042882f54152a3462a257d303c17e178af860082ffc9a5e0ccb0465824aca65e0bf10b55826aca76616cb05e58366c12b6085105508320468c60b2d0bca8a94aa65f0c012e9794ecc11420850ae97c3004c9a617f0a697c2aac1a7630d4aa97c2ffc83ee0d35158d924bcd25f1f5d0fc7524be18020ae133e79c8bc11960ccb0555835ac113617f105f882e2418620a65045088bac14b2774eb917c3004165a4fcf0555826ac19960bcb0495832ec3ed60a5d04f4837a445027fceb417c297418020b2d04f4837a42d427fcf862085aa441b60850a7e7c30042fe264d305f859f3e4d2616890bd58332c15560d6b0bf882fc4c79f0a5d21e7c300413d20de90b5082084188175cf85ff82cdceee60af9050685da42db2411aa4e7c2ffc3ffe16573bfb87f1a839f0bff2c279dfdc13fe0ac7052b837dc2e3e175f043f9b33c166e7773057c85da42db24f1b20fb8383456356ccfbf2785b6415c22c9f069a95d3c4d260c0126078feac2fe20bf10bd5824c419960c4106b585a84ee9f0a5d04f455d3e165a0b430fa6838c42fe20aab0b5587aac199616cb04e587d6c18760adb06bd82a6c2e760c2d05e682f0c2ec60a650b5a82914bae60b750b8e87a0afc9f0bff0fc79693c15561eab06658272c2e76644f2af45693e1802424f121085fc417e209311a995093e11961ecb06658272c1a76086b22279913e3eba2b1aa227c2ffced8a3462ac27c2ffc3ffe17c7061387c9c194e) (ReplayFast.packedGroup 4 0x88b064582a2c17c617e30ff18204c1a660c0b0f49838cc718240ff0b9382f6449760969327f82c9b5d0308010fff926fd31020a5d06ae89cbc3e16088b064582a2c17c617e30ff18204c17660df30bc582acc18161e930b25838cccc4638c12f94903fc2e4e0bd9131db5204164e0c830f219fde43c9a1e41053a75206180249bf0518829158a021ef104d8a3c0419520c40cc40c30043ffe49bf0bbc87de42e4e0b27131d828c4148a1ef104d88310419528f0106f482ba449520c79199d832eb1e030b6b0bb585b2c1396081b054d9d74b4e031fff24df89a4c46fa0a5d0fff926fc2d1217ab16be8332c2e4e0d6b0bc189cbc6d0a1f0b04458322c151655f705f185f8c3fc6081306f982acc3d260e331c608c40c164e0dd96280c30043ffe49bf06f4827a449760ca906d485c9c18821783053487ae43e8a0d26f080c2ffc3ffe09ff05638295c1bee171f0f8f85d7c18fe0cff0633820fc197e0ae10ff2823944ce2e0017400829744e5e1f0b04458322c15160be30bf187f8c1026178b05598592c1c665f29134988b041a860bff24df835ac13d20da90b44821ac139616bb157285dbc2f061e43064182c0c1bb20dc3066287ae3d0030bff24df85de43ef2176f06d782974f27e24baf000c2ffc937e1e8929ff85de43ef2176f06d799ffc14ba24bab3ffd26fc1ad61f6b066582f2c119609ab11d554ffe3fe20b2d05ff926fc14ba0d5d139787c2c11160c8b054582f8c2fc61fe30409834cc1be6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa5706fb85c7c2ebe0cff336f82cdb0c831fff742085f1c184e1f2706538299c100e4f1b04137c90617fe17ff0fffba105f0820a510be38309c3e4e0ca706d385e9c18ce0a670403916fce4fe173504fa8eb34fd1ee8417c20834352081f8418bff9273c172dd8418bffa21042dede8418bff9bd7c11fdc84185ff9a4bb10830bff0fff82fdcefee0a26c820c2ffc3ffe17691342907dc186a59f7113d89eec3f9a17cd5bc082fdc196a0a26dbc0c7ffdc20264cb065a85f1c184e1f2704538329c174e0a67040385a9c134e08e569c082684a0ddd3818fff926fd4e021e8957408232c2f960ccb0fe5835ac3d7624a906f4827a41852c5810bbc87de42e4e24bb059371606165a1fff24df89cbc3e16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x268525b4912fc2ed268d379a08ec74104df34185ffa75043f4a0865134292da4897e176934699dfdc58c60b36cea0f610483ee59f721fbbc9041af20ba50bd2912fc13eaa9412f9b93b2c81e6088d1d668ac6cefeec840d4a0c5ffdd08217690402b79043efe0d4706cb82bdc183e1e5f0f5f93c6c1c6dde4185ff89eed0c822b1b3bfb827fc158e) (ReplayFast.packedGroup 0 0x1fff4ea087e9410ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 105, 121, 141, 143, 155, 158, 193, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 5 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 105 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h105 : (2 ^ 105 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h5, h65, h77, h87, h105, h121, h141, h143, h155, h158, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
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
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b52 : assign p 52 = true := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact Packed313Bank.L0Data.block (assign p) result b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7eb03eb40f5a1bac0bad01d6c3b581b5a05ad0cd604d6e01ac1ead075681ab06ab4155b01560e56832b40958115bc01583e5a0f2d03960d9682cb6032c1d2d069687ff014b707fe0c96824b40ff8025a1e2d86ff038b417fa062c1a2df05160116870b41858085a082d800b07f341f9a07cc1bcdc07f8179a03cd0efe0ee6837360dfc05cd0ce682730073787b303b340d9a1acc0acd0166c3998199a04cd0c660466e00cc1f4d07a681d306d34169b01a60ea6835340a98329bf02fe04a6867f402983c9a0e4d819306934149a024c1c4dc1898089a09fd04260026807f61f8c0f8d03c686e307bf782e300e343b1a0d8c058d0cc6c1318031a1e8d077e0746e068c1a8d054680a307234191b0246044681bf435f815fbe1f0c0f0d038686c300bf4161b0e7e067e80c343a181a1b813f01434321a090c010d0f06c1c180c1a1a0d05060c7ef0e060606823f40818101a000d87fd03fd40fea1bf40bf5c07e83bea0df502fa0cfac13e803ea1ef5077a037afe1af40af5017a873d033d409eb0c7a047a803d401f83eeb83dd01dd436ea0b7403750ebac1ae80aea197504ba00baf0f3a073a819d434e814ea027587df071d41efa0c74077dc08e836fa0875003a0fda83ed607b41bb505da80ed076d7c1b680b6a19b504da00da87ad60eb406b50d5a82ad00ad705be0e5a832d40968116a00b587cd03cd40e6a1b340b35e03341d35069a814d064d4126b009a0f1a838d40c68346b828d008d4386a0c340435041ac00683faa0fd503ea0deafc06f817aa03d50eea06ea8175619d409d500ea87b503b57036a0d6a82b543af805aa1cd583350135431aa08d400d5e1f540f5503aa86d502d5406ab0eaa06aa8155432a812ab8055079541caa06541a55052ac04a838aa0c55022a042af801507e541f2a07941b9505cac07283b2a0d9502ca0ccae099401950f4a83a501a54352b054a014a872541928112bc01283e2a0f15038a0d8a82c5603141d1506be815f03457028a0c8a8245402283c2b0cbe070a818543428142bfc0428382a0c15020a040a825f600141fe507f2805f01f970df205f280f943bc81bca05e58679027943cfa0e7c01e5e1ee4067d0772869f01b9435cb057201728739419c809cb86390239401ca1f640f6503b2c36c816ca03650eb206b2f81590659412ca01641e650732c0cc814fa1a65013e0532e02641c65063281190219400cb0fd207d281e943748174bc07483b4a0da502d20cd28269601a41c7d0f5283a901a970d520552831f40548394a0ca581290229408fa00a41f25f83c901c94364a087c0b250192c3a481a4a05250c920492e0124007d0f12838901894344b0fde0512808943848184bc0848104a00250fe207e283ef607c41bc505e280f10771706e202e2867141388038a1ec583b101b14358a0ac402c5f0e620662813141188018a0f4581d106d14168a03441d45c1a880a8a194503de04a2805161bbc0bbd0f2280ef03917876f036f40b7a19bc09bd0122c3888188a044504220022e1f840f8503c286e102e1603840d8502c2866102617f0f42074281a143508037a1c858321012143d7a00841f05c36081d7a0b05035e0d5e80c161d040abd0282864102417804101814340a0a0402050e02c1808080a080500020ffce0ff807f90dfc82fe00fe43bf306fc0cfc827e403f0057be1cbc0cbd025e87be03be40df3045e0d7c82be405f019f3813e063e411f21f780f7903bcc36f016f21d7906bc005ef0f9e04bc805e43cf01cf20679869e029e404f21c780c79c08f010f200790fdc07dc81ee61bb80bb901dc876e036e7e05b80f3d0cdc826e006e43d73075c035c86ae41570397381cf032e4097208b800b90d9ec3e701e7207390d9c059cf059e019c874e41a700a721939824e00cf402721e380e39c0c703a7a0d3d051c029e808e61c38193d061c810e024f7c027810721e3d071e031e868f60a3c023d001c870f030f7021e03ec820f4007837b20bd987f703f740fba03d81bdde1dd80bdd06ec80f7017643bbb0cec04ec807641bb80bbb86770277403ba1ed80ed981b606b6415b21edc02d9ff076e0e6c81b7419b009b218d98236003643eb20f580759c36b016b203590eac0d6e835660558195904ac80560796783960196434b20adc0a59016ec04b038b20c59022c0e6ee0cdc0859002c87e603e640f330dcc05cc80e6409b83b33e0d9805990ccc8266006643d33074c034c86a64153031bb80a607264193204980899004cc3e301e320119046e0f0cf070c030c86864143001ba1f5d808603d740eba1b5c0b5dc06b800321d5d0ff406ae83fa607e81be905f480fa077a7e0de805e902ae8657025741dd303740d7482ba405d039d3833a013a431d208e800e907b4c0ed036d20b6901b40eb4f06b400ae805a43cd01cd21e5d809a071a418d204680869c00d03f520fa9072e0dd482ea603a81da906d4816a066a7c0cb8135201a90f54075481aa61aa80aa90154872a032a702540454802a43e501e52072986ca02ca406521d280d29e052819290494804a069743c53071403148297434501453808a070a418520428025d820a0717400521fc80fc9fc0f9037920c5d05e4022e8217603c81dc906e48172001770ce404e4807243d901d9206c987e703324099208c800c9e1f480f4903a486d202d2406930ea406a481524329012938052079241f3a079c0e490dcec0c90173a039d0ece0fc4f836703e240f121b880b8901c4c3b100b3a0d890cce02c4e1988098904ce806207a241d1303440d4482a240510033bc3d381d3a1c89034e0d4e8322604880889004487c201c27054e014e872743610193a0b0980c2012743a120d08089df814206424121201081e090704c01380c121a0905040f8ee02081c09060481020202400130ff807f881fc437e017e3c07e03be20f1d06f802f8867c609f001f10f7881c706c77058e077881bc435e0063a02f18747033c409e218f008f1f00780fb883dc40ee036e20b7180dc075c41ae205701971c12e002e21e7107380338869c60a7002710e38831c011c7821c001c43f620fb007b10dd8c176007621db106d802d8e19b009b100d887ac03ac606b01ab1055880ac072c7f832c012c411620d1c00b1028ec1e600e621b3105980c8ee091c0331008e8787074c41a63070e0298864c412600263c3c601c620631030e0518808c61c300c310218820c000c70d0e0fe8828741fa00fa21bd182f400f443ba20dd005d1f0ce804e8807443da0043a0ed181b406b4415a202d01c1dc39a019a204d10c680468803461f500f5103a886d402d478307075441aa20550195104a8c02a0083a1e5107280328e1a500a5101288207000743fdb07f60e288314408a010a3f00280fc883e440f2037220b9181fb06fb417da03ec0591c33203bda0ded04c800c887a460e9006910d48817b02a4780a4067b413da1c9001ed0f76c19200922089107760048e1f100f11038886c402c4406230e880688814440dd835dbe0aec02ed0c888244004443c230708030886844142004238704030440822081000110ff0c1fc00fc21be105f001f0f0ef00e76833b409d831da05e186780278403c21ee00ee1c0dc011da00ed0d700570c39c019c204e10c700470fe00e01f6d07b681db07d8436db05b607b081d8436c016c380d8075841ac20560196104b0c02c03cc2036d07300eb6f03300d308298404c038c20c61821801e8437420ba003a1c3b401ada0da102d002b68268601a01ea1075081a806a87c154032da02a10e5006508128608a01f21079081c806c87059001908748412d81a42052186480248402421e200e21e06201a21051080880708402db061002108208400403cdb87f003f040f821bc00e6d0336c178007821dc106e002e0fc3380138201c10f60076081b061ac00ac1016087300330702600460803043e801e82074186d002d0406821d400d41e0540194104a08050079041c8303200d208290404803883831001104108200401f810d36c14d804da1b810e3605c0f80e0076041b020580198104c0c03003d020e8103400540e02801c81064081200220401030f80078081c0436001603c06003a020d0102800c808240601000c6d0f00811b0380703000d008280410d8040306000200801b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabe9c0cc5ffc4f0235e8980cc288c2ffe09a311948aea416fe08ff0fbb87f94157e25e911348d7a617ca1dde92f4c5ffc157a0bbd063e85f3c3e223cc104f9857cc3d2609930bf985a2c1a160c751b34878342e1a1ddf1ab48772c18d61edb0f5d8242414ea3e2905e88756c15ea2d698be58776a6ad30c010aad8f8a43caa316984dd822843d2a2e698be58596a6cd316ad0bfa87e0c102a086c9934c7e0c141922698f56823543efa08fd13c085fb43d7615bb0ee5820ac2cf6166b13d4c32f477531e1104844aea618021ead046a822b43e7608bb065d85aec3b9617cb0415878ac2b960c6b0f3d82eac2f3609090b448222414221e11052085c842ae21e0d0ec682134565237298fbe823f42fda0cbc9594c80a42bca36289194c235478121dcb051d87cec58121e890fe68763419593e2993c085e343aa93629851182af43c260c7d0eb28273c2c0a1f111ee4831ba48530819058c4e0a6144632c116044c0a63b9608069014c288c157a1e13063e875943b9e16050f88859bc7b933cc1062182cc42be60a0d14e4c264c1a1531c985d08d4c42b960bcb0fe58772c2f96082b04cd828ec3e562d489664cfe0444823a411aa08e884664220911c488dfc43fb233091d448e0c4691234410b5a8a9225a9308ad0656876343ce2293118a4c288c11aa09a30416826243aca0c250ec84a92645120c2d0456832b43b1a2b09051187a2454121ead067e87df43d3a2b891b908b02277130cd90b2c4ae2618020a2304d18242452620a6b041585f2c3f961d7b0b3e82a445d13164105204da26129626898b4987eca75131f71048f87efc3fe122898e8a8b42279131ead13848288a69131ead0511821343ec20cad0556830b456122bd11384c7f74107a1f7c9584c7a245e4133098fb88291c118e1ff09684c7dc4144633f10456832b43c1a1d8d14048a1443fe20a471c048a8263dc62c090ee58f02618d635c09604c235414761e8904164e026402234509404c300416f61dcb063582f846b8137f18fb882ffc163e0a7f0ff84cfc63ee20c23139887fc43d0a15850523826dc3a2a2fb10b508d4c42b960bcb0fe5858ac3b9617cb0415878ac1336167b05bd854ec2cd60bbb19b887834121a0aad0bf78adc6179a090899b8c2e5412e615730b4987a4c15161d8b0a9687ab4144608d50b098244c134608fd0fbe824242fda0a3d0f76832f43e8a1d651d28879c42fde3fb185e682ab25f630c0105118af4416f608fb17908772c145615cb0635824ec1736152d048985c445b8216890508878443aca1e0d052087e3c2c0a1705054882ebc2c1e0ccf0b6c876543d5208591948825ca4e631f710611855342e9a1d1519184f4c616f62d318ee5831aa6a630c0105d085984148129318511859ac140e2e409f18c2ab419fa08fd1318c7b8c2c2615629518c2af47e4132318b8885f842c6a09d50f7985a4c11e538318fb88ef443b1a084d1a20857942fde08bf0ff84ef467ac20aac95e8c7dc459221e0d0ec682134189a34410b5a8745450a21ff104db85fbc55a226d18b49825cc3b292ad18f568288c3de60a8b1a28828f448a208fd0bf6876542ae61e930ec58e9443dda1ebb04dd856ec3b9617cb04158266c10f6153b0b3587b742e0a09090a9685a244ca309130eb24e9462e3a095d1a608583c3c060c2905f64d1463efa2451855e85c442a6928518fb88308c2a9a0b4d0ba68ae443daa0a3d11484ae46100208f3067985a4c3d2608530f798782c2ae616350ffa85fd4172a0c21062185cc27523082b05754aa46129632918b4985cca45231f7d055e8c04259230aad169082b346e2138918fb8876dc16ee1ff09048c7dc415de085f0ff84dc463d5a0a2313088d1044b822781067e823f43dc6161d0b098558c3dda08070bce8772c2ab615549308c288c2d6a37e10e8a8a04468222e409608c340c3c5d34118603890462f96153b0a964a0462fc220e09808c28d440231d951ff0c7bcc5fc3169304b94df863ee20c2304b5878ac2c0e17110bf08bb843fe2174d04ea823cc2d261ef30e8a858d25dc31d150511883842ac61ee30ee687df42fde0abd0a9a87bcc2d26097306468765241c30a230b0987df4147a17d5067987a4c2ae6170d0eca4f5863ee20bff04f28e1843fe20a470edb82bbc123e0b1f10d0830043ec20ba10b308d104148215e50fe58e6842fdd3861860082ffc118e0b77042f87efc14fe21a10fb082e842cc234410520857943f9608bf1cd0c20ac179a31a18b358242243432d211d9082f94688136a1851185c442fc22dc10b1a825ac3de61e2b0b498581c11e615630eea8584c7e430a3d0fbe4bc8616f637218ee589c8618d609089d90c97044f023c209990c7dc4182e16970ff84b48618021ebb0add8772c105615ab0b3582f845b821e5104a8855c274431f710fff8329c174e1ff09e10c30043ffe0b7b0fbd8772c105615cb05ad875543ec20c610eb08589c2e0e0a4099e0c56ec1056166b16e0c2ab46b831e890484497061446084d13c087554195a0aad067e823f42ab616130f718cb063b9622c184038558a79831535066a874d269831f710b568fd043fe217bf0f3f821b27e8316ad0f0f87c7c10d927418f5685c74162a1eed0a9a85fb4157a1f7c9aa0c7dc4129a081f0ff84a506144608ad065a821f45c8315631b20c5f34121126418ff687bb274831f71044f825fc3fe122418fb882a14183e1ff09a20c7dc413be09ef0ff84a1063ee21def0b1f87fc27f031f71067785e7c3fe127818f5682d743cba1eec99c0c30042d223d8185208b606142209089ac0caa0418012581860087ab42ad60b7b067e877043c3a1d99045449a06180215cb1540c8a0465031dc1052048a063e420c009e40c22d4590316130a964d20618021ead04b4855a414821eed1f80c58ac3c560bba9b80c300413361dcb0ae582a444603161105204f4063ee217ff050f876fc3fe13901851182ffc2ffe22010bbf87dfc19fe161f05df85c4c112615629100c288c17fe1f13064982a4c3bfe171f0b3f85bfc2ac5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ad0f568288c3eca1d15044a821dc17be083f0f6f8de343dda1fbd05de8273c2ac61dc50b9e8293c19b236350bf087be42c0a0d050b82831bc165e0b0f05988310c188a1dc90f5482a6418f22f8d9344878ca6f1b16ad06118288c13da1d3d059e821b42ac60a4f054587a2c17c6169304c982b2c11961ea30b668280c16260945067148a363d5a0a23141c87634179a0bd10b0e832b43dda08bb05de85f2c2ac61ddb057185bd2661b1ead046a8a83450721d8d040e832b43e7608bb0ee585f2c18d6085b0484828443c292a0d85118a0343d762f190ee58268c3e762c0904564a036100216ad0f568c2d46eea1ef90b02834142e0a1f650e8a8225410ee0bdf041f87b7c18de0b0f05978343418860d030b618252c2a9616930f4982a2c3b16086d0614827b417da1eed051e87a743ef92f7599b287ab26eeb30b50f7c858141a0a3eb50b5a85c343b2a097305b985a4c2b261ef30ba58752c436a1dcb0635824242d5a1ead0611823542e221e110f44854d4115a1ddd055e822ec3efa17cb0bf6879ec197a1d6311dac5ab4184629b50f5185bf43dfa16c294dac744c17061ec290dacf26468a13eb58f6f831bc165e0d0d06818310c166216c31e5ac2834129634b58b498782a496b08010b5685d945ef130b58f568288c6c6a1dcb04cd87cec793208ad0fbe87a24581215e30f4e8242413461d65053585d642f961d7b0b3e4d8d6180215cb06358242411120a110f4482904115a1721065d825c4606b082b05d5480d63d1208ac9feac7dc42d5a1ead061185ffc16fe08ff0fbb8297c3bbe2f790b5a87454732a167510088c5543b2a09730ab985a4c3d260bf30f0582a2c2e961d8b063a85fd43fea1f8305c18762410da1ea30a9a827b42c7a0c03055e82fb43efa0c29112a82a3c12ba1eec98aac914411f921558bff858142ade3655862182cc474ab0a0d0eca8bf843c1522558f568288c11aa1ebb0add876ec3b96082b05158576c2cf6166b04ed8242414ea1e110f448222413ea3595857182874197939958bff82afc65ca09091b8a823f4157a3a94934acbf9414813a958b88880442a6932959c4a87bb4173a0bbd0be18925615c615629c4ac7ab414460a1d0e9e85f0c102615629b8ac765412e6157305b985a4c3d2615930f798782c1516174b06798752c180217ff0bf0828443c2208890aa78df943d760bbb0ee5878ac2b560bdb0b15829341482088517f2c5c8412e137e58fb885ab47bca086d13a08762464d13de58f568308c2ffe09ed0f1e87bb42faa095d0b6682a3c3d461d1305c187fe43d8532e58f56831ac2cd6096b0ee5820ac3c560bdb0afd856ec2c0e0a4d0b8885f84110a3d6519b2c75742cba1eec9eb2c7ab418460a23067e823f4147a0abd0a9a87bcc13e616930f49823cc3e9617d50b6687a8c17c615630571874f42f860b9d0f764819618021ead0bff8bbe411ee165f1d42878342f1a0abf17a28ff143b9615ab0aad8929412120a6b0b3585f2c1056165b0add89e0411fa3ca584aa8b2962f3a08a10f4a49296180217ff050882224444a2781056e82eec151e1e2b0ffc858ac148217210548825c42f9e16050682877142ade0aaf062182cc43d520d030b618da2418f12225860087ab411fa09550bce8228414821e95173482f2a7f8b0c010bff8572c18d61ebb048489e0419fa08fd051e82af42fc20a110f08822241482154f0b8885c8411420a9104aa85f3c2eb61dc5066c828ac2f5633849c62c2834153230c5914c8782a418b16710644875925e8b1ead051185ffc14aa0cfd047e828f42c3a0abd13428772c2b960c6b0f5d8201c12121eed05de87ef42ac617cf0b9e87c443b8a154f066c830042ffe17e105e08a81411120a41042d85f2c3b56172119c2c25c42c0a0d050b82855bc155e0a8f0622877243d520a991742c79646d0b32910f1949a163f362a049d42c3004700a1dcb0ad587e6c2ab63e0505e08a8146a7216051a82855c417a209090b35820ac3f9615bb052089e045a0b08a10aaa4d416180217210458829043d5617cb05e54f81618021d550f2a89e043cba31689502c30043d5a08d505e082454680b161d040e833f2700b1ead0ae5831ac3d76090913c0833f411fa2df915fcc75542aaa161d0bce87bb25bf30c010bad828ac2f560a110444829047df317210ab84bbe61802084d065687cec19761dcb041585aac18d60bab0484822242ee215710b028fde62e4208b097bcc30043d5a17ff04f28e9e47b7208f70ec082db4507209770af2831dc109a30b9065687a543e761dcb052d4e9e618021ead0bff85b943dca165f185c87a7c2bca0b9f0ec6832b43e7608bb0ee585f2c18d61ddb0484822245bb13db98bff897642a2a1d151c5c8777c3fca0abf0bc6879542ab61d5b0ee585f2c18d61edb0eed8242414ea24b984448cd6271732839194c8c2e6109a1e5506568d76416b53739865687cec19761dcb0415831ac17562438969cc22242ee135398600856ac2ee20b7105e8857042e422e398484829042cd6082b0fe54a8e63d7615bb0ee5820ac2b56166b121cc5dc411120908941cc7634195a1f3b045d8772c2f960c6b0f6d8776c12120a7505e88b766179a0af49aecc20ac197525d9980c8816479b22a99116c8bc644b82084d13c0832ec3aaa32d9841582d6a45b317ff120c4f3667ab223590ec6832b43e7608bb0ee585f2c18d61edb0eed8242414ea0bd119acc7a2415e923598bff8d7a27ab31ead0bc6885643b96155b1ab487a743aa921598511831ac3db61ebb04038242414ea27811f148558c17a20cfd0ead87b8c15c62d6904fa481663efa08fd118c8288c5e3227811e4c8772c18d61edb04038242414ea15630be682b8c115a08bb0be58776c111209f5154cc2f9465331fe50f6f48a662d261e329e4cc288c11aa0a3b0f9d822b4195a1e890f718fc663b1a082c978cc7aec2b761dcb041587cec526208ac918cc288c2ffe38190f5d856ec3b761dcb0415828ac2bb6166b05038276c12121563053a822243d120ae304fa890663fca) (ReplayFast.packedGroup 6 0xbbb1c80875942af2082504f48558c2b920c1d0eb187bb4117a171d0ef18200c71661ea30e8982e0c796a08c29c59c5ab42e9608cb0b498264c2b161e8b1399c21b43c7a0bec9599c572c18d633809199c2fa4194208b09699c30042d222a330484831ac2cd61dcb0415856ac3f96263384b88e8ce2b820a409519c3004142208890520825c42b9624338ee5856aa7067169105204a0ce2cd20a249819c57e4188620929fe9c5ab418460bff0eca825cc2ae63e630b4987a4c194a152505fc82fcc3c160a8b0ba585b2c135e30d30b18828343fea0b830fc187d0c18ea1ea3043685b342c7a0ce29869c288c5ca61dcb0ae5831ac1276080704848e404168a1dd104b882eac10561d9b19c08d8d442a71d651f29c244c2a592e538600823543a5615ab0475825c4111215c1048482c442cd609290415827a43f961f2105204be4e672629131f898772c3b1a353899c9c30043e6229930ee58572c18d63d809cc9c55a43dd929938600823543a5608eb04cd85fa417d21dc11a408d6042af21d290fe582c441056168905038e4043ac920939eb1828327e270c0114898772c195615ab0475825c42fd20be9044485704146217291a404a44e18d62d8111094844e17fe261305ec87f64131d261385ff87ffc14ce17d90e934884e180215cb0635829041212096905f48c04e2dd60a2b0bd58878a5fc70c010fbd820ac175609710f2882f847bc70b7b0fbd8772c10560c6b05d58c78e121221e38444825c27dc70c010511833f411fa16130a968d0441276153b059d8558c3b9617cb05158278c2b56099b0535822ac3aca09090bac822245fca1d909eb1c782c121616930f498252c3e9623b5058987b0a7cc716ad0611825cc16e616930ac982a2c2e961d4b11da8788c7ad924638511833f411fa16130a968d0441276173b0ab18772c3c5609e304cd87a6c3aca175905124968e3df21605068285c14110a1da51e7e8ce0c3b1a084d111185ad43a2a2723145188c8c2d6e35230f3b4a28e2d5a0c230aee877742d7e15e51ad649c8e100216ad0bb28d9543f5d232394918283c3e1e3523862182cc42bca3a549491c2f942d5a0c231476876542dfa1efd05b98a88e2d8615930ea54888e18ee0c6f059782c3c3dbe0b3104e28310c1a061ead0511823542fc22a430ee5821ec2cf6171112618242414d617cb040d854ec2a5a09a30b0987df411fa17ed0f6e832f43b3a16190f4c87d647df924c386008288c3c220a110527877242db22e430b5487aa4139e0a91052082f2c3f9617cb04158206c2a7615eb0a968306471052e43863c87ecc2d261dd306744a90e14460c6b049d824242a5a1e110b098293c3efa0c450ee485b64147a3783854c85b0c12662b838f498552a67070c010f568288c2e2217e1103e8ec0c2d921ec90ec082db43d2a2f03063b8e0f451061dcb0b9587fac12761d910a968e20e2c261f589441c7cec4d0a2a7d16e04fc0e1206086c9781c5ad43a2a0be514b64ec0e3d5a0a23046a8ea14547a09090635829ac2cd61dcb0be5820ac3e76167b040d854ec2b760aad0a9682b34134616130fbe823f4147a17ed065e87bb42c321e990ece87d647dfa16b50e8a82f9473f93dfd842c833a42e6616930ee94e7f62faa1d95067987a4c2ae53efd843b82f7c18de0b0f04e78310c166209c5129e4f3f63c1a1711103e8fdf4750a170d043b82f7c57793f7d860087ab43b020b6d0f4a85c341a1a0c7704bb8e0f454fa090916e08a5f611121f3b065d8772c105616ab05d58e9f611621570953ec31ac14d61dcb0be5856ac3e761eab0556822c43eea1570903ec296c2cb61dcb0be587cec14d62dc095dec7ab4144608d51d428a8f418de0b0f04848343418860b3104e2831ac14d6166b0f6f8772c2f96082b0f9d859ec1036153b0add82ab42a5a1dcd0b0987df411fa17ed0f76832f43b3a16190f4c87d64139e253d856c87aa418f20873063987a4c13260a3304598e8f63fd20858951ec22243d120a1105568d414197630350ab84e0f6109a1e550aad82d6c3b96082b063589f7619762dc09deec288c11aa22dd0635829ac3b9617cb0e95856ac1336153b0bb8854b411121613048982c443efa0b990eb248b7612122e9d16e04b376180217ff1032892d4753a0b650bdb8597c2abe0cdf05c087a7c2d6a1d1512ae85c141a1e170d14764957652ba1e0d1b9c4a5763b2a09730ab982dcc2d261e930ac9830cc3de6174b0499833cc3a9621b50ee585cac18d60909122887df4147a3e9d0ec682e7c3b2217e10f0887e642faa0c4f040c85b34476a1f250a92822627d3b0cad174ec32ec10560bab169c4ea763d5a0a230bff8efb416fe08ff0fbb823dc14be1ddf0b5a874542e1a28ed100888554151e261d0ee587aec100e3e1d067e823f4157a15350f888beb42f9d3e1d8f56825742eba1eec930ec30043d5a08d50fcd85c442a6a0abd0fbe823f42fda095d0f768a8e47faa2fed85e0878526fdb1ead194a8288a77db0c010f568d9b416920ac90b6487edc2dee0bf7063b85ad43a2a296d0b8688044436a1dcb06358242451da1d3704f482bac10560cbb101a4a3b62d5a1ff90eca825cc16e616930ac982a2c2e961d4b11da8f5b616261ec304e187e0c72db0c0304364a5b62c0a1eb7059885c3418863a549b36ccc3419fa08fd051e8f264157a1dcb063587b6c3d7608070484829d4451a38cd11d64beb618fa1fbd13d6c558c775b1d3d0f764aeb62ac633ad8f0987592475b252d0b5a85c34752935ad840087dc42d5a0c230eca825cc2ae60b730b4987a4c2b261ef305f98782c2e9616cb0ea5854d4146a1d89047282d54141a1ff50f7e82e0c18ea1ea30b668280c162609c30a928338a4a5b1ead051185a7c10ee0bdf041f87b7c1a1a3dcd0f76874f4167a378d0ab18293c3f060c7d04e787c443b8a0cd911e682c3c2b52169d0f2c87e2c132608b291e6c5c146c693dcd851187ef4177a09cf0ab185cf4149e0cd91b1a85f842c0a0d050b82831bc165e0b0f05988310c188a1dc91c624e3361002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bd0f76874f43c3a15630bf48201c7bcf1dcb04754b79e18021ead051187ffc3a4e1ff917538f69c2ac620e70bde87bb43a7a0cfd0ff68778c3c0e09070ee585f2c2b961dab10d34839e18021ead051187ffc11fa1f7d051e85fb42e7a0ae30f7682c9c2e3a16d913d3825c42b561dab0ee585f2c2b96172b048d829042b2217e10ee087f14137208a70f938310c1a060c450ee48de0a6f4f1e93049949e9e3ffe0b510ee887c9c1a063aa69ed3c3004100e0a070ee5820ac2b561fcb10d3c25c42ba20a409753c30041502290718534ea9e3ffe1d630b9e82c9c188a1dc91c5985ce4476a28a795c182eca614f1ead0511823541836151b064d8201c2ac6362704b8876ac2f960b2b0483874442e7a0cfd0fbe8778c2f7a26409b13c7ab43ba20a39045a823f43efa17ed0f7687674133a0cf904c882892604f1f7b041582eac43c52fc78f4982f4a6f8f3e1d05f48dc2c50652bc785118cb1c6e8e0b7b0fbd823ec3b96082b0515824ec17560b9b055d825c4151220c51f29822b2658f0a230f5d826ec3b9617cb0ad58266c7a0e153b04b8854b4122620c49ba3c288c688e20cb044485a243b960971049d82eac2a5a082b04898766c3ac921478fff8249c194e16a704d382e9c10ce16670ed38569c77b61d269a23c288c3ffe390704938329c2d4e09a705d38219c2cce1da70ad385ad43a2a15e514768749c7c3a08fd1e838772c2b960c9b1a43825c41756082b0ecd832ec115a293104c48ceb2690f0a230544822b4197616bb0415878ac15d6179b05f48dc2c418a1d590f09828927a0f15ab0f9d825c4151208ac9c83cd8d4520f1dcb10654c41e144617ff0fff82dfc11fe0cff0fbb8287c14be1dbf0fd38cb6c64d62d3310658952c151e0a11044485a243d12093f0ee5825c43db608070ed582eac2f561fab04358e4042f96082b0515878ac1256085b0eed8766c2eb61ffb061d8759414ea257b1ebd85e343bbe16b50e8a89b6c51da0cfd047e827943c26249504fa4f5ee540a0a4d13c0888924af72f75067e8dfb411f9317b951c898ec12122e7b915d833f411fa0a230bff8235442762d330508822242d120b711065824fc750a1dab05d58772c3bbe17cb041587b6c100e16b50e8a8216c3bb61d9b053a875943c2615630b86874f415c628ed0f0a87bd4553122bb8bff89e043bbe1ff90b868f98c42760b711065876ac3b9617cb0ae587b6c3bb60a7519c0822243d12093f1a1d827942bca0af5055f484ee505608890ae5890cc2ee1263b8600831ac3b9615ab05b885c8472d52c3b8af28d0ee2d6a1d150eca4e0ee3d5a0a23067e8d76c11f93fdb851182354195a34db04564ef6e3a2a15e50b5a8a3b247b716b50e8a82f9451d935db84f18558c158a0bbd059e87bb243b708c505cc8558c2c261f7c936dc5ad43a2a381914764cb6e11d228da916dc2eec14821e2b0b154d36e2bc63f18926dcbc84791138db8416822b251b70c01193588e6c4a96305b1cad8772c195615ab10658b94c12e20b710ae08956e3b1a0a309cadc2ffc18d608071c808bd2c3c1a084d1c2d87bdc16be0a7f0b7f87f7c5a66386b0e8a82cfa70b73c8916998ed2a60b70bff0bff85dfc3efe37ab04848832c3b9630131ec548e6e3d5a0bff0bff8edac7202209b0bbf87dfc6f56090914158572c2c561dcb0f15823ac17763e1d0bf482fa419fa08fd0f0e87e743dd9209b85ff8e9ac2bfe1ef7058f82d7c14fe0aff0b7f883ac12120c010b5687ab418460a2305ff82354505617211eb5828443c2216890f448572c3c1a1d8d04268d414169e1dcb1c2587afc3fbe08eb04cd859ec3c0e33ab0af2875943e2a08250abc8558c13d21d630ae483074117a1de304018e2cc3d461d1305c18230c1296154b0b4987a4c15161d8b1399483ae1802166b041587f2c4ed7172117444edae2c0e37cb0f15825ac12113d6b9cb58242445ba37cb1c804e5ae18020c6b0b358772c105615ab0fe5899ae746617709d35c2a4c79122e4a9935c2dec5fc61dcb0ae5831ac505609089c35c8f2c5c9633aa9835c772c10561ebb05758f62a6f57166b1f05820ac2b763e1c99d5c30043d5a0a2305ff82bfc54560c6b0535859ac12d63e0b0ee585f2c10561e2b0ad5823ac3c361f1b04cd87cec10f61eab0fe58581c505639010b908290411621dc10ae08584413d2177104bc855e43b3a0c4d0eb285b743fda258b0b5c830b4158a15e304564a8ae121237cb1c808c0ac3b9615cb1415490ae2ee2382b854482ab2505733cb06004c0ae3e761e890456830b44b1537cb86008281c10561fcb19e5c5c84489523cb85ff8bf8c5a6630d312a58ed2c163e0aff04d782cfc2d6a2ccb05b8856ac3b960c6b04038e4045e952ccb85ff876343d7e0bf90af28c32e7cc61d949065c56ac43c53f4b858987a8a5e970b7105d5820ac4fb93b4b85498f8745f262463067e8f2643b9623cc92a5c7aec2b761dcb0415856ac2cd631e29725c30042e42384b1f0e856ec1776082b0f15859ac2c563d809225c28441481384b9f058be4c12120a111a824fe2e2b760bbb0415878ac2cd62b8b8b158ce0267171f3104b4833e27b173e1d05f489a042fd1258b85ff85ffc2bfe1dff05e38215c18ae09f7058f85c7c2ebe0a7f0b3f85bfc3efe098f05f28942a71173e630fca4a22e3b96082b0ae587aec15d6370b860087ab417d217e90ab4825a43dda1f2905204d42e3a6230329285c2ffc6816163704028f02a4217175105d84f82e18d6166b0ee5820ac11d61fcb1905c2fa46b0217e89e05cf98c134217949a05c30042d5a1ead061182ffc2e0a3fd30b5a82cfc5a661631181985dbc5f261f3117398242418d6166b04b58772c10561e2b04758786c3e36099b0fe5856ec2c0e0a411c80857042c221dc104f4825e42af21d9d0eb287bb413da1fed0b5c826bc158a0bf90eb18824c4ae70b830fc187a8c10da08cb1f39c264c3d152e73860087ab418460a2305ff8235456661dcb04758266c2cf61e070b44828443c221e89052082d3c3f96162b0415878ac140e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d652c40c266c60d61d9aa440c30043ffe73010b078223c121e168f0e938763c3e1e15e51daf8937c3df23e631a1d8a37c2e1d73018fff85c14e202089f046f825fc3dfe1e670adf857945a661f3f1a1d8f98c17f230d30ed75c4063ffe375f065385a9c174e08670ed385794e8023e631a1d968042b4d7a018f5287b0ab40327210ee582dec121252018b35825ac10561e2b0add8581c98033e1d10a75d0063ffe54018afc9c004114d44018635859ac3b96082b04758dffae00327210ee5823ac1212166b04158dffe3f9615bb1dffcf8746e152bff847487fe417ca1fff19df82a9c2c823d7e9cffc254c16a616930ec98252c199636ff9ddf88ed24dff0c010511823544e421dcb04cd828ec3e761d650484829ac2cd617cb041582a6c3f960a4104c8828941346092d1c6d4f5fe11aa27bf0a884d5fe2d5a3a7f04a58552c2d261e93054585e4c10da0c2906604e9fe2d5a0c2314da8eefc3d4620b704658330413260c290f45821b240ff099b051d87cec7fb61d6493dfcdc843a553bbf85898280c138533bf86008288c2fc23b3f054287614170a16ef060f8547c3fde3e631a1d82fbc2d2220bf0497834143aca099b0ecd8772c105615cb05d5898ca417f0d031d978270c162620b71c5b4ecfe587e3b5f169f8767c43be152e969fc30046c7e21df0bf7822fc2d7e3e631a1d8a37c147d363f8600878bc115e16af1f318d0ec51be172e961fc7ab41446089f046f825fc3dfe166d0ab68568c7cc6343b0f9f8242418d61dcb0f9d821ec16f62c090f6e822b463bf08b5047e4877e71be24df0b028ab7c3f5e0c4317974ab7e5e5e0c4305d7879bc3ade311f05374937e573e0c009c6fc300451bf16910484859ac10561fcb17444dd7e2e0a32da93afcb4c42b553b5f86008288c11aa0d0504848c9ac5a660c6b0535825ac3b9617cb0f15874ac2b56099b051d87cec2a76160704b88570416221d450eb28fe7c134609131c6d4fe7e144615630a9685cf4616a0cfc95cfc242418d61dcb0655856ac12e215c105184e67e18020a91171c4c67e18120d0919eb87be42c0a0d050b82822142cca1671159b88cbc3c223bcf0b8885f8414221e890bff8847c7bde0cb70a97878bc115e16af055785cbc3b1a084d0f978c6bc165d311f9f318d0ea423f1f710bff8561c11ce160f0447854dc121e168f054785c3c3b1a084d0f8782c3c2d6a1d150af28efbc3fe226d104a94efbe2c5a232295f7c5ffc3b1a178d0eef4f7be18021ead051185ffc60de0a9105208572c17960c2b0b158772c2f960a2b0f1587e6c2ab615db05ed87cec2cf60b7b067d854ec13b60bbb053a889bc115a0b7f047f87ddc143e0a5f0edf824fc7af63e630bc68777c687626db04f2833f413ea0a1d057187a0a44df1ead0511823542a5a09a30b098dca250df169304a94c1be511e2fae9037c20cc3b26177297d7c7dc42ffe2c4f0ec68213453ee21af05d787ebc3cde0c6f0537859bc635f3e63161d486be188624af068185b0c3a9615930fe98bcbc149e09cf0b6c8772457ad24af851f87b7c2fde08bf0ecf826fc47b52f2f8af28340c2d863b2f8aa587a4c2f2638b69197c5ffc3ffe0927065385a9c174e1fa704338229c3e4e1d270ec6821343b4e09a71917c57941a060c431f3185b0c2a961e930bc98282c2b4238b704e8821544f9f16d505ba4ef3e18021e110b4887a447f1617110bf0828443d120a410ae587f2c3b96082b0aad82f6c3e760b7b05038a23c6a9d3ccf8bff8553c2f9e156f062285b643b921ec50f54833a43ba60bd30b4987a4c2e6609330f2c8a8c41531354f8bff8e63c3b1a0a8f152782aba429f1ead0511833f411fa17bd043e89eb2549f1f710bff8e63c3b1a2c4f86638265c143e1dbf0aa785f3c2ade16d90ee487b1418861ea906748774c2d2609530fd987fc416620c789cc7c9a145d1e278104aa87cd411f92e8f8f568288c149a08ad0496822d42ac61f7d0eb1828f43a7a321712874a23e100216ad0ba487d2411921537065b85adc166e1f370b6c831143d8a350f925b82c624a1f16ad1bfb8563c3e1e090f0b4787fdc181e0a0f04078340c188a0c43066c85b0c1296154b0b4987a4c1516093304368bfde2c520a989bfbca9dc5bee1e2f045785abc3e5e15e51d3b4b7de49ee29f7154c8b5dc74ed29f78b568308c2fba16bf0eb78753c3f9e0d03062187aa42db21ec50b618aa4410b124f78fb88308c2d0a1e8504c28333c175e1f8f056c8310c3d521dc9054c8be342f712d77845f8340c3ee20c230aa682d342e9a097505ea8582c13260af29d3bc82dc50ed2a7786378293c139e0b2f0f5485b64188a1dc919db4a1de5b6e1e4f0ee7859bc3e5e16d905e487aa4188a33b7867488ede153237a705e94b6de4b6e38b70ad7496de716e15e705c7858bc119e16d905e48310c3d521ec506748774c2d260ab30fd9820e42f7124b79b4282162716f15a10fe482744198120b785c985e4c5e6f16930f4985d2c2a9623b4959bc5ffc3ffe1df7044f8237c12fe1eff067f8799c11de1daf0ec787634109a1e110adf830fc3e9e15e506818310c2db21dc91f3185b0c68761d4b0f9f8564c3d221fd305178af5e3d520ce899ebc288c3ffe31070ec683134109a0a93156b85e8c3cce2d3310658e41c3b963ad7849d854b255af0c010f5687ffc11aa2bc716998249c194e16a704d382e9c10ce16670ed385794552e3d070ee58572c2e560c1b0a8d8326c14b608db056d87bec100e0d070faa8915c10fa0cb50450856442d2a0c25042e8544a48af0c0105118558c198a17cd0456832ec2d76082b0f1582eac2f3609710eb2857443ba20a41051c8865c11420cb490cbc300414fa17bd05128550c3e420cf8954bc74b4125a2097148387aea592f1f150fc185a742d86178b184bc5a4c129520978f568288c3ffe30271c0b8749c3ff222170ee58201c2ac60cc516f3875943b36082b05d5825c4116a08fd0fbe85fb44f4e32178b8e87bb2442f15ab04cd825c419122de710624e05e3d5a0a231f0e833f411fa) (ReplayFast.packedGroup 6 0x70910fe888b6c4f0175b1860085cd4116a61b10ee58572c3d760a4113c087f04f3c161b18aad87cec16f61e55055687dd44d0976b1846a9c2c4d96240b10ee58556c14761f3b065682ab42e6a082d1a82828543ca96cb1ada0855c4116a15ab05d58772c10561ebb0fbd89e0411f970b1a918832b4fe626c30a058c5aac11617f31920882f2abe6316ad0b8885a44152217e105f782b3c15b21ea90f6287f2419d21dd305e985a4c3d260c330b9982a2c12661e59042c826f43fd2086d0622924c63c7a0a98b898c57bcf8624c30b098c30043d5a5a3105e087bd49c630a1d0ff6833f2ac631ead059e833f4183a1798ad18c300411aa1e8317f687bd2a4631f3b0ee58572cd8617c318b208d412b86374210ae55b0c65d120c00a618c5c347cc64461341882fba88630a0d282882cc4eec168318600859043f920be50ad087a442d220acf052082b643d5215cb06748772c17a615ab0f49855c42f2617e105a88330287a30d030af297746f70209d105ba537463c1a084d0ec6857bc645e1feebce8c2ffc93a224db0b7f5274617fe17ff0fff985442bfe0857058f82d7c14fe0aff0fbf8299c131e176f04d7953443c1a084d0ec687f7c3d7e15e506218340c2d8617e11d975534618025011062196284195a0aad061697d42e1a30c010635928443b96155b168257d4618020bff046a8242418d6166b0ee5820ac3a560cab0ad587f2c2ae217110ae082c4414620a411ccf858642cea1f750b4882284167e383d26709b3843a2a5050b0a8c7ab4144617ff0fff9fa443bfa17fd0b36855b42b4617a3067f8799cf722084d21c88300412122ef90635829ac2cd61dcb0be5820ac2b56153b0fe5855c42a5a15c11c19541467ac617f5063a82fcc3fe6169304c98252c119616c30b0188ed2f7234b91048456e462e1a6b919f319118297230c6b0ee5821ecc7231edd362050e46180208d50fd88242418d6166b0ee5820ac2bb60a3b0f9d87f2c155a172104168290417821ef4bf48c5ffc3ffe5a1104938329c2d4e0ba70fd38219c95225d1104d352a46109a72919b9096242a52308a1052058a463d5a0a23047e833f4a3c21ee30b3e82ab42f3a0cbb3c48ccb642aa958918f9d82decde220cacb848c288c11aa0cfd0eaa87b8c3eea082cb788c288c12120a6b0b35825ac2f96082b0f15854ec2b76160713c0823f4429e2c80be88c7f0414815d11b8088288c3ffe170d1f3188cbc88c215a70484831ac12d61dcb0f15832ac2b561f3b0b03855c4195a0aad04968558c3b9a16410518568461802501126f05284618020c6b0b358772c1056155b0fe58755417820a40ba08c5ad42e1a0be50ad08f98c10a958118b6c877242b421ee8b808c3004a0230909053585f2c3d563f78aff0c5ab4184616fd0f7e857f42e9e09bf062287724191a1539145385b0aa7c31dd305e985a4c3d260c330499890a29bc358e10f0697b842ffe170d28305e786784208fcacf0c56ecd3c3082b18d0527863fe2286f0ee9547863d5a08fd067e87ef477595ee186008235484827c210484831ac3b961d2b0ad5855c42e2215c105888e67c2c326ce10b8682c3ad9c3170d2670c21dc18de1d4704f782f7ccc420b2eac70c20042d5a17ff373085d243e9208c90fbb854dc2d6e372133b05dd861a0615e5202059d86180215ab36209f0842e22087731c0876342ae215c11ccf87cdc15b21ec51efe5d5864f021554aab0c7a4c2f256561acb09158617ca15a1042a565861846097305b985a4c2b26174b0ea587a8cbcc31d130f615b9862ffe6ea105bf8287c14be1dbf054782abce0c23e632230824fc12120c6b0b358772c10560b7b0fe585c442fc27860a230c2f9468757861860087a442d2223011e675c1862ffe50618eef824248f42166b13c09be86105615baa7d0c5cf4167a57a18ab182ef43dd947a1860087ab412120c6b0535859ac12d61dcb0be5820ac3c561f9b0aad82f6c16f6165b0add8581c11fa214f1d428afbc4d0a3d7b04aa82a042f3a1e94b750c3004848254213e10831bc165e1d470e8b8277c13de083f05ef82c3c188628df3a505728610561fcb2650c5a445d1174a18b6f90c84d1421d8d3c50c32b4b14337210f9d5a2863dbe0d030b618252c2d26174b04e58dc8418461f3b05bd8f264115a1f7d160482af43ac61ea30e89828b42b8a1fe2a190c30b45e4245210ec687b7c1a0625a30ff2901028a430c010b888242418d60a6b0ee585f2c2b56167b0a9d855c444de15c10b0c8e67ccc4309cf056c87aa43d8a1fc906748774c2d260c330b998e8f2f843084d13c087aec5a4274218ee587ceaa8430c010fb88308c1446099531209350412120c6b0b35825ac3b96082b0f15856ac3e760b7b31c087f2c2c0e1d8d0bf0832b42ae20aad061682d443fa20acd0ee682904733e15630b488584c3efa0a3d2ba093304a58244c10f42826143fce0cf10b788583c175e1def06678b32418861ea90aa985ee43d260872a960c20042d5a17650fb28267c2d6a39fca660c7dc41846174d3920858fa89833e6305f2923046876170ea460c2f942b42343b3e208573c3f920ad937a0c33043dd22fc70bc955d0610021f710ef09c904168d5b418600832b43e760cbb0ee5820ac2b960bab0520857042ae14d418b568308c17ba16bf0ec68242418020c6b0b358772c105615ab0f9d82dec3f961571065682ab42b820c2d056687734148216910a9f9c9062d6a1d151b50589062cea6380a120cdc84d8817c418a978c47c2e5d6c41851182dec11fa0cfd1e4c8584c116a09090a96829ac2f96153aa820c7a542f3a08fca020c20043ee239ff3dc091e043fe208510b28875d28f031ecd3e405ee0618160a0b0b4987a4c2e96154b1b7f58e06100216ad0fff9ca042e921f490664856dc3cee1df704938dd7c2a6e3b5f0ffc832dc49be0d030b0285adc188616c304a58552c2d261e930fd982ecc2f7216250a9c5ca0657fe6c81244058a063a263f4aa140ced7c49bd7c81868187b4416e96c81851187614170a0a9f0f0785c14f103)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ab05d58772c1056172b0a8d8201c3b360cbb0fbd832b4155a46590511823e43aca0c130af18558a8cb30a23048987f142ac61d910f7194966116a1f7cb12cc3004144669993bcc93e643b0a0b850bd7858143aca099b0ecd8772c105615cb05d58d4c42ee20b710ae09be663e620a40a7ccc2e44b7317799851187d3412de0aad0b0297262b733375f2a049a2642c0a08853ce858e662b727599048b85bbc3f3e69992ccc5d666fc32509934cc832bc125e59998ba19d3a2d3330a23046a83414b9320cad055682334b1320c0905d1978641336159b0ecd8772c2f96082b0ae5858ec175635310416820c42ee15c99860087cec19761dcb04158572c175635313b0c56266a8126899b5388d4c4e133263b04845426618020a230f28825442aa216090f0487e5c3bce0d050eb8856ac3b560bab0ee585f2c1056093b04038246c3cf61d9b065d87dec195a0aad288c8558c1226092d0eb28751444dd511985118578c2dc60ab8bf0cc78e48c315e19851187614170a1d64bb0cc5dc416e215c135745186618020a230ba192ba43e9a08cd06668258c3d2e0c7f05048768c155a1f3b045d832ec15761dcb0be5820ac145615cb0b55827ac3d760b2b055585fac1136085b0eed82bec17560b5b047d8d4c4add24de93ef482a0411625b40bef4c300414820a311f7c537a6180259e913c08f8a42aaa79e985e094a42b3d30c01046a9dba42b820a412c5482c4415220cf5050c958c43d0576e9b098982a2add30c010fd282b1416e216113574c5c8414814ae9b17485d9c2b6e74e8b174d65a4b1d274e90e8f8783c99d3176136405d3a6a81278e90bb087d84a85178e99baf930a2b1d30c010f28825442c121f970ac08202419ce17050bb08bf8c2ee215ab0ed582eac2f561dcb0be5820ac1456172b0f5d8201c11361d9b0b758f8747076214f0eb282fa42ab21d90acb4c3004144608e932149dea484d21e5104a885824162e1f970fb09f0842ae246698ad582eac3b96082b0403832ec3ef63e310656509a698d26c2917908f22495214c6986008288c3b0a0b8506238327c2bde4af13b3897cc43aca099b0ecd8772c105615cb05d5899aaef530c01051182654ab521d8505c28285c95e21d6504cd8766c3b96082b0ae582eac6a62276b05b8556a6f65279a93978930a2f3530c010f568288c3ca21d510b4b87e5c3cae1681305487734d9521dcb04038558cb9520cad045d82aec2f960a2b042d8776c15f608fb2254572a62b4270a8b654c7ab43f3615db05bd833ec895358a929a487bd2b1531ead046a8d0143c2970a984969b3c43e2d60a98f5682354155a08bb0be58216c3bb616f5057a824743c297b2986008288cd8521e5104a885a5c3f2e1e57064b8340c191a15e521e882b342d9a0aad0f9d822ec19760abb0ee585f2c10560a2b0f5d8201c1a0e090705d5823ec3ae21da50fd2970a4b02216e73a788558ce892092d188f87c5ab853724906115b0a6a8524c29848492bc44c75542985d0973c2c8530809060483424e3e20cad0556826242f9a0bcd2fe49f622ff93082b149857f26132a0a2323e48ac2412263c891c1451f263ffe5409051385a9c174e0c670b3382c1cc9920c2d216499724159a0bcd35788769acb930c23051187ffc155a1f3b045d82aec3b9617cb051587aec100e0b2b0eed8241c11f615630eb19d3c4164e62c90ed38340c191a4a48b164c2f449a9142c98fff824b42b4e170d06218f58c3a2a4430b264c7ffc195a1f3b045d82aec3b9617cb051587b6c3d760807068382cac10b61ddb057d8241c11f641490ed382f3417a24d4931a454d269c621e82b1a4c7ab414ea28392d18824742de94d49860087ab4144608d53a7887444178215f505718320ca2931f7d3478833f282930c23051187ffc1a060c8d21e882b342d9a74490ab19d3c4164e4a49ac089c9263ba61fd30b498564c2e961d4b3624c7a8c98931d1304e15d1262d5a1ead061182f8c3d46174b046585a4c1326094b0f4585b0c2b0608430a89821b4177a09ed0f7659e26d7121fff06539ffc413dd6b89bec4878343ce20c71042685f7c633d7d898f5687ffca8120a2705d38319c3cce0b0704d3998249c125a89065687cec19760abb0ee5820ac14561ebb05ad823ec4f0208fd15fc833f2b5130a2306169a224155a1f3b055d8772c14561ebb0abd8201c11f62781047e8853c2c2662910ab15a2263ffe0acd054482f343b4e0d0306218343473fe3d633e849542474420cbb0ee582cc410561ebb050682d6c4f0215150aaa5f426aa121dcb0f5d8ec8413ca5dd0aa84c23542b561f9b0aad855c42c620c431eb1828342a2a15550f2a82d742c820914a704c300418c21d61052059826144615cb0fe5858ac3b96082b0f1587cec16f60bbb065682ab44f0229310b09823f2a81371f127f85902617fe1fff0f7b82c7c16be0a7f053385dbca7e21fdf3ff8c7d84109a47f127f8c7a24155977f18aaa87954103a0914a3f8c7cec19761dcb04158572ce7e30bab277854fc62b420bff24f8878343b1a1ebf06218f98c87a20d030af285b0c10aa16d51d97527c6ade271f18f9d832ec3b96082b0ae582eac6a624ef19415822242ae156f185ff82ab4159a0bcd0f5f9abc6191a43d0a578d8bc494e172f1b5388d4c2a5e316b523b858bc6ece20c010a90973c617225170b678c5ad42e1a4770ba78c7ab42e7a1de30fbe833f43fda68f18f4e87bb291e31d151c455c3c6188a16d90ee487ba43ba60bd30b4987a4c18660933040c85c628ee3437105898580c13861d4b0ac982dccc6e30be5042a50dc62d5a0c2332b085e0c10861ea30ba58232c2d26099304b987a2c10aa1de50436545c618026e710ee58572cbce30ac105205b9c62a56164105705d9c618021fff0fb0831843ac20aa7171c5a9c6d3c21fcaa538c288c17fe17ff0fff9e744150a0c470adb85bbc183e161f0a8f8747c2e3e0c9f054f82e8c10c60aa70f07824bc2f5e4dd1389897cc4180276b10fd896d04eb62523105568eb5c3b96155b051d82dec5812) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb127d29be94156a16b5059f85a243c221e890b4882aa414820bcb0fe585f2c105616db0b358336c140e1f551c80832d43aca2dc104898558c3c9a0a830ef15319613860b132432551963c660a98b232ceefc3c064864bc32c2a2cb0cb169304b99789290cb0c231c599b122a0cb1d4b0ac982dccbc497fa58be58301abf4b7c2506005be967cc65e24a7d2c7704180177a5860087ab417fe09090535859ac2f96082b0e8d87f2c2b761eed0aae826743fbe170d38d2858dc100a328105ff85a449c4a0b3ea4d2db894bc4971a585ff8a36c2b6a0b3f3f52c300417fe52a52e5282fe42bf209af0bb782ca41482172119c587ce412e152a5860085dc416e217c135745729617fe1d8d18d787afae94b0c010520876442f821fc52c52c22c412e168a5851185ffc12ba3e1d04dd856ec177617cb0415878ac3af6166b0503858ac72025e193e92824243e9a08cd05df821d411597d25850499492ba4b0bd10bb85b49618020b290ee889a52aa4b59612f125949618021dc10b44829043aca7e2505118784c67020a910b3e5f8962f221f7caf12c2684c6e16e25b2e28308a9c4b1d1505f28f02aac4b16530ac982dca8c4b0c2306298794c2d261d93054585d2c169651c4a112c7c84f84b0a410ec882f2c2f961f2aba12c30043d5a15cb0f5d829043ad21eecb412cea443b354825855282a62e04b0a8b0f4585a4c13261e330b19820449f8b0a99064c83364103167c58b6c85f243dd17bc58bff82abc3bf275c4a5e2c7dc43b427dc50ff8878c4d4f17dc585248842abb8b0c7506065b7162ee20bd104845d7162ffe64c505575971612e60b730b498564c1516174b0ea594716fd8a1ea2b0e2c5b64838b0bc90f745fb162d5a0b130f618270c1086396cab62da664b73166c58548829028d8b082b0b355eb16144609133c505ab163b961ebaa562c56ec17f62f75041158b1619521798a162c28c42ee17cc5856c87aa42dd16cc58fe482f94198174c58f46820daa98b0c250ab1593162ffe6f05041b95d147cc67304a462c2c4c2c0609c2a862c21543f2a1de5058a821b2be8b0c01044482844df320970aba2d4d14b289674585dd9c2143c560ba10b1592d165056319eb9a2c31c4633d53458bff96fe43c22154f3e82824f43ba61fd30b498564c2e961d4b11da56516db0a0c010bff823544e421dcb0e9582fac3e360b7b18d0820ac3f96161b058d856ec147251850484829ac3cd6096b0be5828ac3c561d7b0ef58581cd8620a81054887c842d220b11050c824fcff0a278133c28777aff0b1ead05118e0ec19fa56310b9e95e82cf0b1ead051185ffc3d3a1eed0b3e94bc4ac6208130f09855bc3f4a1f78b6c2c9c843b960b7b18d0820ac3f96161b058d856ec14725e8528c2ce404121241858b03878ac12d55e85860087ab42ffe08fd0fbe89e04147a17ed0eef87bb42e3a1d9d04ce912142a9e7f050b4885c84127e52f10ab78581419f144858b6c87724dbf158858f5e821b2d10b0c010ae58912ae10b0c0105dd878ac2c56244abf82c8c0418015f058ec187a8ade0b6d050fa88292417620c530b2985a4c2b260a8b0fe999412e60b17ff055a87ed4c6e21ddebe82c5b643b921ee8b682d5014d00a6504ba82c20ac3f960a40b282c5ab4b20a660504365641610521ee90b5287494120609c30aa587a4c17660cd10b9c53816189209310ed855816193a1ec2b302c7f2419a21ee9057482a943a4a1da905d88314c14a616930f4982acc17660c39049c550163ba61fd30b498564c19a25d78b402c2a2c3d16169304c98314c3aa63d0106248334417614ff9856c856a42dd157f985f68552c3d261d8abdfcc3114bbf15bf98bff85f843c22154f062285b643b9223b70f74577e63b920a98b6fcc7ba42d5a1dd305e985a4c3d260a8b0ec5821b412061de505f6547e63d5a5cf9067e507e618021ead0aad8756c3eb61dcb0be5878ac2e5608070eb587bac99f2214f0f08828443b221f212e7cc77a43c3a0aa8a67cc288ca3c20c7d0ab1593e657f21eaca27cc30043d760bbb0ee5878ac2ab6162b307cc555414225290bfbcc300419ba1f05213c823f419fa0a11052087c8417d208eb0b758772c14561ebb040385fec6fd95d7984a98594c7a020c4905d8555e6acf25e70b2bcc308c188a16d90ee487ba43ba60bd30b4987a4c1566174b05d9830e43d4616030a9c559e62a420c00b33cc2b0418014679860087e8412c20a40b53cc31243b614a798f4982ecae4f30c010bd087984148142798ae587f2c2c561dcb0415878ac2bf60a0705dd895eaf0f31e892c3cc5ffca7721dcb0ae58d4c46ebe0a8f27dc87dec105673f0a7dcd5ee462f577b98b4487592af731605060085f843c220a11052085c4415223ccea9dcc7ab4144617ff0ad58266c3f3615db0b3d82dec3c0e7f391baf85f843c2208890b4485c44151e154f0bb8855c4188a16d90ee4876942c0a282b1db58f33c17961fcb0b1587e642f96082b0f1594f84103615eb05dd833a4183216a90fac831f43f7a15630f76947843fda1d3d0ef15fce63ee20c23051185ffc2d4217610fb0859846a620a8f2c5487f2c2c56082b0f158281c17765bd9376c87594ffb216c50ab18758ce9e2154f062285b643b921ee90ee982f4c2fa61fd30b4987a4c1326159304a982acc3f660a8b0ba582ecc2ce61d4b1e8087a8c3a2609a50ac4920e4187209390a9c82d4410060d030afa82afa907316ad0bc1831e419861da91f815ff663d5a0a23046a8268c3c2608fd0fbe85fb43c220cbcadecc200418460a230bff82114198a1f450ab18553c17c616d90ee487ba43ba60bd30b4987a4c2e96093305d987a8c2c06093d0b9c82d0415316ed98fb88308c2ffe16050ab785f843c22154f062285b643b921ee90ee982f4ca7c216930f4987e643d8a1ea904a987ecc2e9609331e678f40415321d89049e831e42f061ea2afacc264c3d956f59bdac85e5c2a3e087f34cc93e628eb3466905115ed6618026399312c8794412a215510b04878243f2e15810bf3858143ae2) (ReplayFast.packedGroup 6 0xbff2f12825cc2ae60b730b4987a4c2b26174b06258752c3d46153d0af693122f19b15ab0bd58772c14561ebb0b758f8742fd20be90a94874a4e8494f4db3a69549417ca5854b3a6c308c2c4649a4bda6c25cc2d260a8b0ba59cd36be0a086ca9a6c56ac17561dcb041587aec3ef63e1d0bbe5d5363a2a3e6305f2876528a9b4a790ab95e5363d5a0a23040982e742cf9714d8f94945363cd21eecb0a6c2f24bc4a206f0f74579362c820b10b726c2c0c13854e4d85ff85ffc2e3e0a7f0b3f85bfc3efe424d292696e3499e9524d8bc897434a7e9424d8ada8fe2c99ea09950ba195032e89b555505bd55136f71a0c01051185ffc3cc6177f043a82a4c79120b7b0fbd8772c105615cb063582bac121209e90f908912af71b3e1d2dc6df834c1e96b8d85118235413c60cbca9c6c5ffc3e8e0cc70f63821d4db1b3e1d2e8695034c1e9558db8fa826542f22598cbcc6d9dd41801598da4c685d0cbd19498d8bff8587c177e70553f068fe2cc1e95e8d851182ffc961a508d3c46827743cc60af7048f8257c3f7e16ff1baf82a4c79120a3705bd820143b9615cb06358ce049c4a1d3ebc46c2ffca81a5d0d1f0e829fca7e9508d8f5d856ec17767e0d0ee5820ac3c56099b0b358281c2c5639012f0c8ce04c1e94b0d85ff859fcd52a0a930f5d9d084f1e95d0d860087ab417fe7e0d0f768f8743b3a171f04f4823ac3b9615cb06359843612120a1133625f83618021ebb0add82eec3b96082b0f158266c2cd60a070b158e40415225e191ec0588363d7615bb0ee5820ac3e760a071c808cf02a81b0bff30068772c2b960c6b0f5d9aa547c3a171f19c0580363d5a08eb04cd87cec10f609e90ece87bb42dba0bbb05498deac3c565e193c7a8ae2aa7eb0bff307a9aa547c3a1ef7058f85c7c16be0aff059f8dd7c2d6a5994acfac78cc65220a58a4fac7e0c3d8571f586009add48eea48f5267a87aec2b760bbb0ee5820ac3c5608eb04cd87cec2cd60a070b15827a472021f212f0c9e3d47b016cf586018270a99eb1ead05ff87bb47c3a155d0fef5e3d614461f4d0466822b291eb0bff0b7f82b742fbd60f5860087aec13761dcb0be5823ac3e5609e933bac7c843b21477585ff821d42f6a1fdeb5bac2ffc2ffe1f7f056e8777ac6eb0c01050890892faeb0c010f568288c2ffe08d50ae4909543fba0a3d37ea875f415ba3e1d0abe87aec13760bbb0ee585f2c3c5617e10ee0876642e221d2b0ad5855ac13361f9b0f9d859ec16f60a9b0a9d858ac148258a9055482c44bc320cbd041085a4415220b453692828243d1209a30eb2828942d8a15b92c9a902d4876a65350eef56ed63c66094b054c85c943d8553b5854587f94c06943b58bff936d43c1a0aad3a62536d6f66a45b4badac274c3e6608690f2c516d62ffe7d350b568308c2d6a4ab53b5a952d42dfa1efd0f1b94194100a16c2bb5ac7dc41846154d0ba685f5c3baa6ab5a65a833ca956b1f71061185a142b0a1f8f056b8326412664cb58f49855ccbc4954b5b19a82c5444aa17ff0a96822b4106e0abf040285794781540b58b568308c3bba17dd0ea787f3c19b216591b4287c62f66b17ff052f8267c5e3216b50616978d2c66b17ff2e9a9f4d6ca6a093eae9ac5ad42ffe45350402820dcca6b152d178c514d644aa6fa5391a564d6100216ad0fa4823243e6e0b37066c892dc3e315e35840085ab42eca1f650472876547fc21634bd1ac7e243fe15a35847987c2c946b15cd0bea5c8d617ae1f570bab8579419b26035054585a2c2d261e9304b9823cc13a61f330eca8575410d20c350f2c580d62d5a086d3d4a8780caff16fd585ff85ffc2bfe1ef7058f85c7c16be0a7f0b3f82bfc3efe7a5522aa87f7c17fe61553aaa82cfc2d6a0a2305ff823542e8662d50ee5856ac3e76087b0b3d85b743e7a08bd0b8e8268c3dc6092904d782fe417fe57150b1b97294a54a7f310f9658b563d5a0a2305ff823542b96151b049d87aec3dda171d04ce9ad54135e0bf936aa858dcfd4a5ca50ed582eac2f96082b0f3d832ec3e7a09a30f7196d562a5a1f2cb5aac2ffc11aa0929045e879ec2f961dab3f5296652daab0bff2b8a826baeaab65552aaac772c56656555846a945528aab1ead046a855743dda1ebb0ee5945562cf66254b0aac7ab417fe1e0d0b8687f7c2f6a155d0f7687aece84233c0bd2ac235472020c93040387cf43b96167ab12ac766411794255b70a8772c2b960c6b049d87aec100e3901354a9fe54e0a958558bc182684dc4a0854b82ac2ffc2ffe177f1f0e87dfaff2b0c010f5682ffca52a0b29052085a44932a1ef7058f85c7c16be0a7f057f85bfc167e1eed0aae87f7c2d6a45950f46974542c6d459585ff97454b32b163704029be92932b1ead05118f87410ea083d0f3187e8c3efa08fb1584828ac157646958a96822b2f52b16ad3232821b2d52b0bff063f8f8742cfd52958f5682ffc9a2a3e1d0f76857fc3dee0b1f0b8f82d7c14fe167f057f826bc2e3a155d0fef82fe42e1a0bff2e8a858dcae2a771599c082cfaae2b16ad061185ad4a0ca786504368240c13861d13058987a8cb0ca174aae8ac5e4465b56d1584c98232a9a2b0c010f568288c17fe083d0b318798c2dfe08750fbe85dec2f961d6b0ee09785677520aa8b70ac2ffc2ffe15ab0ab58786c13360bdb0f9d821ec16f60cfb0f03910542dfe177f0549821d479114c158600823543b82099905885105617fe17ff3452857fc3dee0b1f0b8f82d7c14fe167f057f87dfcef4a63e50fef987943c1a0bff0f46832342c6e5d250f5f54f963ba21770b1f2c7ab4144617b50aae87bb42d121e8904dd856ec7f1617cb0415854ec140e390110a9822b2c3cb09950f568308c17fe17430b6e85c743d3a159d25b28329417f215f90402826bc2ede1637049487744168a28db05a7825c42ee20ab50ada82cb43b1a0b3f0eb287afc3a2a16790af28765415720b73040185a0c2b2638b30eb18752c3d460b83046152d9617fe6d650b1b8a36c2b6a0b3f2e528b4e2dacb0c01051182ffc11aa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67c50fca82a7410d9717d840085804acf9617d8e8a87e5282fb158d23ee5f9f6ef7a1ec30ba582c4c2d2659bcab3ed48f4f17a753d05f28568410220bc90bca87ba43ba60bd30b4987a4c3ee6179306798222c3b16587d06605e1f6113a77bcac3ec7dc42d5a0c2327de855342e9a0bd50f1e87c5410d96fbd8ff187a8a9f7b175533de5def6184662810f6159ef63ee216ad061185ffc3e2a60bd0436878f417da0bd50b84976f63ec615ccb6dec7cec15761dcb051587aec100e08fb225e566f62d5a1dd30b258252cfa0a67c50b74821b4153a0c9d0bca85b0c2bca0b02b35ed8af43b961f3b1065858c43d121ff50616822b2c57b15cb19c050af6aaaa1f3abe5ec24bcbc320c050bd7532f617fe1fff0b3f9bd642f4d44bd97ba8853af17b17730ec9820cc8a7948bda70287fc2e17b0c49052487fc2c17b16ad0ad082044179217950f7487c543ba60bd3043685a4c3d261e3d0fb985e4c19e61d8b05f685d5419821e7505ea534f6f27a753d854585a4c3ba6453d8ad090712f27b16ad05f28568410220bc90bca87ba43e2a1dd305e987f4c10da16930f498564c3c7a174b04998752c1532094511da548f62b42625cb11ec23543a5615ab0f9d890ac16214c3d97a589d7c16e1543d851187cec11760abb0b5d8772c2f960a2b0f15831ac100e1e7b047d85e6c12121563288e82d14675947dda81699b74b7bb2b7105565af76eeba53dd37b68593aa7bb0bff0bff87ffc2db2625d0ba387c5c2cee159f0f9f878fc17de093f0e9f8569c167e1d490fec82a4cbaba56dd0eeb978742b72705cab6ed9574f9b966dd8635859ac12d61dcb0415878ac16f615fb0add8581c4af57cdd85119bd742e5e0b450ba29247418d6096b0ee5878ac2cf60b7b0b03944742ac60c7d0ae797d76d7da435cb7aedb97418454f5d864e821b2eebb17ff2dae85b64c4ba466d049f56d7617fe17ff0fff8553c164e087505a750d76efda685cbeaed06142ac55d5d860082f848ab94d5d84cd8766cff9a0b9ab2aed22b4c389455db4ae9e576d722164eacaec7d8c1385695d8b6c9d974d7220c232f0e9b874180a172f372ed95e42c46761cbb2ede974d4ba6b910acf5197670561d70bd2edae442ced5a5d8ee58546ad4bb1fff29ce909742b4e625d8b5a9ce7284bb17ff3ece9ae443e7e093f0ae79b874d7da77ed382e8775cd0bb1f7127029cf32e0bb0cb1312c87634147e3e630af285e543e2a0bc90f748774c3fa616930ac982a2c3a967a94b9cede7b4c6e1539d8fcc976749b3a7d9db5c887c5abb3b1fff35c88569a9b3b0bff054882e44b23a5e190eb285d643f8a5e1d0b5a93874c23a431d338e93a74dc3a176ea74ec288c2ffe3c890fbe823f4a23a56ed051e8568c3b461d6338789b074d93a43710ab75b276f6b21d8d185a889bc1276153b0e9d82cec3b9617cb0415828ac2b561e1b05e58286c135608ab3a52858e41971671d851185ffc11f6326b051587d34119a0bbf055d822b2863b0c010b3d879ec3b9617cb0ae585aac3b560a410ae096292b23b0c0120e68266a923b1e3f05f782422a23b3c89208e58476dc3a0cd6a08ec7ab411aa3728af0ec29bcdc3b6aed30e2538762d6a614cbb0ec5ab4fa0a65790ee987f4cb8521d130b498564c12060a8b0ea5821b43b061ec2b60ec5cbc2c5e16b521b8550761446152d0ab19fe942a75581d851182dec11f61dcb0515824ec17362152bff6c7dc4d7da4e050ff89dfb612a61d530b498264c3ba61e8b2de65afb618a616530b498564c15161fd32de65f7b63a7a522d067e5b7b61336167b05bd875943e8a08b535565e7b62ee60bc90ec9820cc3dd171ed860085904ddda1dcb0a958548415c16eed86008572c2a420a40ab76c7ab4144608d51aca5ebb6d5da7cc4ad76d83b418016aed86118774c3fa616930ac982a2c2e961d4b3f6287a8c2f065e60aa76c2ffc3ffe390105498281c14ce1637041587f2c6a6160ed84308558414817f6d86269e2b2bedb1dd737b6c5ad491e14f6d8b02822141a0a1705257851db63d260a52bdb6c292417615b6d85dd8853ad6db0a23046a8266c14760b7b0eb2820b413c60cfcb6b6dc9e47e023e1cbab6c5a4c1516086cb2b6c572c3b960b7b1e44909e2d2db0a050482858bae2db0c232f369eb341626176304e1579b62d5a0c230f1e824f4acdb5e253da6965828cdb0bff0fff9c9b414ce09b50ad35c9b617fe08750ada82cfa84db0bff0fff8749c10ea098ea636c2ffc3ffe0a7f043a82e9a88db0bff0fff87684bc4a097305b985dcc2d2615930ec987e4c3de60a8b05258594c10665bcd2ee6822442c6a0935058a876f2a75b16b527a658eb63ea209b0a1d6cc25c12a57dad8f29918943b261d130bc182d2c3d8565ad84a9916b6612e1ec2bcd6c794c8c4a1d9305a58a6d2e35b0be5040883344145215b12f56c3304aac20a52a756c7cecc55a0abaab56c2b4410220bc937a05eab62b420be50bca5aab63d5a08fd0fbe85fb4d71962ad8ee5828ac3d760807047d93002995b0a230ab18e05cc95b6fa10503512b62b1a78ada816832b2b15b1da13e62922b63ba61fd30b498564c12a6165325e257cb62fd20be90b9482ca46901572d84038281c3b96082b047587f2c2b76370ab996c7594a65b1dcb04cd58cb62d5a0c2305ff832943c4a1ff910898263cf85a09ed0402858dc3b1a1ebf0af28d0ec12e60b730b498564c1516174b04e58752c10da1f8304618280c3d4616bd051687f8aa45b1ead0ff685fb43bc57c2dbeba93932b85b68250eb25b0b63ee21da10bfc9789412e60b730b498564c12a6165339e65c0b611a20bb0a816c7cec19760abb3fe6c772c10560a2b0f5d8201c17f608fb12bd51f363e76288b065d56f362d5a4ff9056c92732e79b7dc50ff854f362e820b410f749f736154a0bb0aee6c20042e2a16350f10858842dd245cd8552876c2f39b1d65048d85f2c2b3549cd8f74830a410d951cd8f498282c16e941cd8ee58572c5d115ecd8ad585eac3b960a2b0ae587aec2dd63bfebd66c5ab41846) (ReplayFast.packedGroup 6 0x16b50ba387cfc127e1e3f0f8b874fc2b4e16770acf82cfc15264ed30482828a42e5d4ed3bda985d74dada6d8cb369c2ffc2ffe1fff25299f54c156a16b5056a85d1c3e7e093f0f1f87c5c3a7e15a70b3b8567c167e0a9330699ed4c91a7175d36b69f5d4db1960d385028241414de172f33119c6b419a21e3106609654c50817b53867e82dec3ef61dcb04158572c15d6727919055f54e17ca6952aea9c2dec3ef64d538ee5820ac2b961ebb05759c9e47b155953943782e4ad2a71f7106119794caca6154d0ba69aad413a95e538b568308c2dfa1efd26d15594e2d5a566d06115194e17fe1fff0b83821d4178d4a538fb88308c2d0a15850f8f877bc2d6a0be5042a941942ae61e930bc9824cc3c960cc1058c82b4419a216a537265014ebdc64f930ef785ad495694f938b568308cebc6499305ee85f741546153f0b5a9664c3c6609330e9982ccc2d261e930ac98764c12a60a53064585bcca1855993864c874943e31499385f29f84ccb860c2338498788c2e7e16b53e499524c18a60a530f2985a4c3d261d930619824cc16964fc50b929f78af9270c490f5282a94fbc62b832de15524e3ee20bb105689224c2d260953245e5224e2ffe5a34b849d8c4c2d260c530f19825cc12961795042a85ad48e260b25241251c4e3b624e05142082d4c3b260ccb05fa9def2c6271f7104a9830cc3ee653b50ff89588c2ffe16b5270285d5414a61e930499833cc11164fc5340982f52fc271f710b5685ffc3b5a65c32df185a4c12a60c330fb985d2c3fe248130b5a85d549c0a0a530f4985e4c12660cf30445833049f8a0bd505689a04e128a15cca409c308cbc4a50650ab99def43d261d83049987a8c128a4fc4abf1c59ac6f5647e3841587f2ce4f15be38b56825cc12961795044e96ed42d4a1ec2bef1c5ab4184616fd0f7e82b0aebc716ad061187914c3c60a99064c833642fba08193c71830cac3c709330f498294cfb895ee38fb885ab418465b63067882bc4b1c642e305ee854fc2d6a0be53ee29f18c2ba942e3ac1185cfc2d6a0be53ee28594c2b260b730e8a82e52f1c716933db15638e2d5a15ad0ed69ed8c2d26174b05f29f7142ca61e530ac98764c16e60b4b3c3e85e52f6c70c533ee256d8eeb4608010fb88308c8ac616850ac287d043c523f41054585a4c18a61e3338515158e2d5a0c230bff9718c17ba0aa30491854fc2d6a46630b49823cc3e1615d50eea857942b994663840087dc412a61ff105f287d04189215d505d89f18e8eda0cf2ae31d970c10021f710b568308c2ffe58230b7e87bf413fa1e230b9f85ad4a746169304a987fc417ca1f41062482ec414a61e9306798282c111617d50eba85732a747080106298252c15861ea536d1c7d0417614da3a83285b0aeb4708010b56856b43b5a52a30ef7858fca1460be50fa085e54113a6aa30b498254c2e9628413bde8312416960bb10ec98794ad5470c5304a59e804176152a3840087dc4184616b5205185a142b0a5e250ab982dcc3e821e930ac9824cc2ca670a3bee682262a1470801279187dc2814708010fb89970cbc4a4f2384b982dcc3e8216930ac98254c2ca667c2b591c308c2e1e088f0ffb8583c11ce168f0ac785ad410220be5371182c54a0ca5e252f368e7f412e616930ba59def43b061ea305b196572dc4758233311979b4ac4769c33d115988e2ea25ead3ee25e88e2d5a17ff3a11821b4a0ca5e252632855cc18061e9306798222c946974238bff82a2ce04a169304a2968d2b04708010fb885ab43e821e29043682a2c3d16169304c98314c3aa67dc533e1c2ec418921ff0bde1c5b64b8855bc38fb88308c2aa60933067987c6417ca15850bea855343fe14dc38fc485a4c19a555c38f0182fb2cb87163f0b5a9dad2f3870c532ce1c2b44176169c3bc32980d2938717cd3a785c70e2f9a0cc53ef65870e3d5a1d9d0fce823f2bd871ead0ab58786c11720ab90a8e822a28d8717cb048d5eb0e3faa0bff0bff87ffc10220bc90f748774c17a617d30b4987a4c132609530fb9833cc11161df30baa87ad4fb8a50c3840087dc42ffe1ff1062482ec411820ad10aea82754127a15ccbda1c594c2b261fd320e252d0e18021ead051187ffc11aa1e97063f828243b4617a70aef9e3d43e7608bb065d82aec3b9617cb0415828ac2b960a5b0f5d82cac3cf60b5b047d919e44f02511d067e82c44197a0a8105e0831b4848709550f9a87a52b88708010fb885ab49bfa1fd531c182204190208510628827c42be21d97052b856c418a616530f2985a4c2b261d93054587f4c16e60b4b0b7499f1410da0c9d3f3e58e0e10021f710b569180c2eca1f65047287eb419de179f0f2f87d7c160209ad05d685e5412e615730eb982dcc2ee616930f498264c2b261d9304a987b4c2e660a4b0ba5824cc19e61e4b0b398594c3a9608330b7487ba4fa0a60830f0c8246417aa4e050ff882924e1f960838fb882ffce6065e030608854643fe20c492281876c42b7a1d890f1882e24fc0573038fb88308c127a1d190f519140c3fe20a4905d88234416064c48a281c7dc418460c490be2876c4134a1e310ec485f8cfc07165906345780e3ee208990592879143b6209310ff85180e10021f710b569cff4a00617490464826dc2aee1ee90ee982f4c3fa616930f498564c12a609330b29922f418221e45058c5400e2d5a0c232dfe8204417921ee905e987a4c12661f190aee959f2f7fb17bf2b3e56ff62d5a0c230bee959f2e7fb16ad061185bf43dfa0bc90f748a88c3fa54dfdaafe938742e7d55fdb3be9bbf4c3fa08330ec985dcca3fa71fd8b5a91582a3fb0a7727be587f6100216ad0b7487d24def96efd840087dc42d5a17650fb28239419de179f04cf85e542d6a09730ab982dcc2d261e930ac98254c3de60cf30b29943f43fe20c11052482754e1fb170905d8543f63ee20c490ed8876242f121634b7bed89749efb1def0a9f858fca7b9677d840087dc42d5a088106408214418a21d970b8b856c42d6a0c530b2985a4c2b260a8b0fe982dcc2dd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb930bc985a4c3d26095305299a172c9d70c010f5682dec3ef61dcb04158326c3d760aeb33b58df1c17d217e91b8582904e29a0a24b3b5d55e41801476b84968558af6d70c010b48858443c222e38b9b5c21f4e89a08fcb1b5c24b4ead6496b15998772c16f631debab5d95b4cdba3380b2b5c28941686169b0415827ead2d71dcb05bd525ae5eea0bc30add9ff241559416b8b6c9c5f2fcd70bff0bff87ffc3efe1fd90fd3559ae17fe1fff0b8f87f64154d5a6b85ff87ffc13ee1fd90a93549ae17fe1fff0b8387f64178d5c6b85ff8285c80d6171eba35da5b488d5546b8a989f6b43b61446b850783014181d586b854587a2c2d26099306298754cd0b9406b8b568308ce75616fd0f7e8228c2d86094b05a585a4c3b2609530f299a172e75763ab060f948aac7571f71061187ffce596522b0aa687534169a174d0a9182e9c93564a4ab4d5d754c8c5549abb2459fb2c111e7a4b0b0c9faaedd566bed2b155baae10020bff2a5582a2cf0ca16930ee9825cc11e6084b04a59eab42b2a6cab0a9e94f3417a96cab86149e4ac154a1ee8aa55c5ab4ec5616930f698782c17ca772b3d5685fd42ee61f830ec9821b410660c293f155dcae100216ad0f8a821b418527e2b05e987f4c3d26159306798752cf2561ea50f618270c17ea15ed0ad882d0417a9792b840085ab417621db105a082fd417aa15ed0b615f8aeb79a0ae90f749c8ac18d1762bad25958ae3d220bceb315cf58c1819462bb52592b2af45716930ac98254c2ca6685cb915c74c48b99522b8b5682f9478161f15381585a4c12a60a8b0ba5821b4e316685d0f298764c16964bcab815c7dc42d5a0c5304a59f7149c0a1ff10ea982d4c13261d930f458332c10da718b25e5db3d4476973cb8fb89e72cfb8a4e050ff88254c2aa677ed0b4987a4c3ba609d320e55e72e18a6165335f685a4c2b261ed30fe99072e18d20ae8bf65da92c3d5a0a232ea99ed4c11fa4acb3cd982cf42e7a52cb2b7952b2ef8e64d8ab965c2f84180152cbb93c87f2c2c56082b0f158281c177657a0ba65c2a2c3d16169304c98314c3aa668cba2399670a91971f3b26a9832eaa1971ea50ed85832e10020c230bff85ad4a0ca716d2f12825cc2ae60b7305f285a4c3d26159304a985d2c19e6088b0b29911cce3160bb13ee28270c15a20b412ede85f52b2971e530ec982d2a9297174b0f515c52e3d76080710a75852e3d5a0a23067e823f42e7a0b3d043e85ef4cc971563325687bb2f4977bc304a75692e3ba65bccb525cfe2c7c394a4b8b1f85ad4f366161905f2820042d5a0bff2832978942ae60b730f498564c19e60c4b0b29827543daa0b410a9e82ec42bda1ea504e153e2e1a1248bcbbc5c554c3aa61e9304c9821cc3d66083905dc52e2e155a4659065654e2e3d5a0a230fee87a3c3d5e09053da95362e7f166fb2bac5c243c84e61ed6b2c5c2d5c161e0c0f04269a662d317158721398221ae317628106115462e111e42730beb5062e18020a110f4482904b86208acbb45c288c111e09df045782414b61637ab3da99754cabe6572d23e6823f4104a09090ab187a24142277f2b245c28041001448b848082002f11717390ed985ecc2d26099304a98234c12621f710ff88204498154f0b8b0082002ee170cd9052c55c2e18a61e3304d882a9416315b0b84828288cabe637ab2ea9823f4121217590f0982844144a0c9b054d8772c2f96155b134282f2c67022224b885c340c3a71510b840087dc41846740b04d88314c14a61e530b4987a4c3b260953055987ecc2e961f5305a58790498161ff104e298a04ffe54c0b8f6687c22e8171ea50492911cc12a615530ea985a4c3d26099304a5821cc3d667ff3862182b0c3f720d03041c5dfce3a7a08ad1a40822d4f7e7152d05f48f79c12754bf385bd8b4c4775153f38447828143cdd43f386088292411a269f2b6f9c75946e42099abaf9ca814444955f384708deacb1021d650b4482422d3e71ecd05d887c2414a661f38f4987d4a83e70ab30f5985a4c13260c530ea99cbcaade737ab1dd459bce2e661f330b4987a4c18a615533979d11cc176152f3866c8ee246d0a0898be79c310cb9e71d390fdc933ce4d121db2ba79c584c705154f384828b042c9e7098d37b982f3481e558f38b498314c15a215b0b879c7f1486e550f385f99adcc3fe540f3b304824248cf270d0b7b9c2ab43e761dcb0ae587aec8cf25e72bdb9c2a2c3d166b738b498264c18a61d532239876c286e737010eb25f5ce3fca0b74aeb9c2e0c15856d7385c187a8a9ae71f710498985caaae708010fb88254c3ce61e0b0ff8830342c5a0a21064a585ce3fe209530b499e70abce70c010f5687cec19760abb215e8772c10560a2b052d82d6c11f675611652823f284e717611baf5f1cee4f21fcb0b15820ac3c565473850396db2c8e7286f2239dc2f43ee178738f829754ccada66dd393c9fde4121160738fb88312414924db2afd9c2684af656fb3aea9823f410fa3816abd9c334487660a530f2987a4c3b260bb305a5874e42e4a0ac2a1d9c7dc417627dc50624936ce3d4a1ff121d69f78acb671f510ff8516ce44de08acbcd9c2ffc3ffe76b3055a85ad42c9e15a7059f87f6410225cb33de19ac8aed670bff0bff87ffcd9660a1f058f8329c3f1e08750fec82044b9667cb3bde18583ab96708e938995b2ce10021f712799823a44226713337999789412e60b730b498564c12a616533ee282d04cf856f3384088253a9e671f7106119ac8cd7ba1d4d0ba687bc41646446d0b1f5ccce10021f710b568214418a21d97052b934ce2e2e15b10b5a8314c2ca616930ac982a2c16e650c4b899d78cc3f1e1d4f04a7938942c9d5e338b568308c80a615dd051e824f43c7a66d30ae49c8cad467173f0b5a9794ae4670bff0bff87ffcfba66fd305238305c3b6e0aef040f8287c123e0b1f044f8329c10ea0a930514878bc120a7b5336b695132dfa70be52f1287dc41846157305b987a4c2b260cf30b299f714a146154d0ba682752fba70bff0bff87ffc156a) (ReplayFast.packedGroup 6 0x1ead05f485fa4e44f61c30f0e87bb2c44f1fff0f7c9d09c8f9a48cb0afc8229ae84f1fff27e39e09c100a1e26bc13c288cbaa637ab047e82424abe61e130bac87a24c6ea7bf3045653f1e109a47592ae355f1e9d5a4c4727a399b1c978d5bc7842691d649b8d4bc7bf6385dec3ef617cb04158216c15d60b5b32e35371e2e0a084d2ae3c90ace52165c7860087ab411aa1641052082a5412aa09150e8e87c843bd17ec7b8a58772c2c820c01052082a54a58d66c784c698d1c155a0cad0ee582f3416f66f10a963c7ab411aa1f9b0aad82dec12aa1555067e85874131a0914a263c7ab4144608d50ab18201c3b96155b0b3d82dec12aa0cfd37a3c587419794f47860082d8414c20a40b3a3c288c11aa08db056d8201c3eaa1563043e832d2c68f098d21a3c2ab4179a2720aea3ce7fcd0ba4d4786298794c2d261d930ba582d2c6dfd59478fff99c6ad28f0c0139239852c16f61dcb06358ce043f221767060b8245c2d2e17970f2b85a04101262873ac38339ae48f68472923c5904d88d6247a9008ce02848f08770a9b9ef0c166d6c479c1983002988f15cb0fe5858ac3b96082b0f1582deca8e568478600823543f221767060b8245c2d2e17970f2b85a04101263873a839e41a8f0f1f3b055d8772c145608fb38a55ce1e1446092d2b2d58e1eceb6714b047e8772c3e764d87845a822b2eb0f0a2330a59641c16f6177b047d8772c2f960a2b04038241c15760aad0456993ec125a0c970ab19d32c3ac6173d04628778c10065c292de69b8eac50f4ead31839852c16f6177b0fbd8772c2f96082b04038216c120e0b5b0fed9641c155a64fb0f568288c11aa0aad0456824b43c9a1563047085cf4118a1de30b9a82554123a0914b183c2354da0e1dcb23ad9c52ada0f08d50e9582c42ea0f1dcd327d832b4ccb64dfabc83d1d6c94b55907846a9852c16f6177b047d8772c2f960a2b0ae5831ac13d60c9b046d82b6c3df60807068385fac1236163b05cd82aece5961f55337d8ce042ece0c17060087ab414461f910f2885544122e16970bcb8795c10125dfb0ed282814120a17e70ef398fec3b9a1563043e824b42a260cb5042e8750ac7f70c970b68915eafbf70a190bcc577ee9bf61e913cfd537ee14461dcd327d8558c125a0cacbcfdc288c11aa082d064b95a6c1346173d288c875943bce16d10681907cc82f6597ab37dc288cf1f615630496832b467021f910bb38305c122e16970f2b823542f2e08090416993ee131a522b058b5e3ee18020a2304d18758c118a17cd0b9e8773412121f910f28855442ece0c17048b85a5c2f2e1e5706738325cacf61d65288c8779c2da20d0320f9905ecb2f61fc50bf3915ee3a6279ad0ad8565ee14320a250bcc856e42b920c39059c505ee3b660bb30b4987a4c12a60a533979559ee3d220a1904f385e6415b215c93d7687ba42fce5c2906028340c3bcd5c7b86009b6f4ac360be1060087ffcc8b61f910f28825442aa21767060b8245c2d2e17970f2b85a042b0208090b1391f6cdd7608dd066e8bdd42cba0b17067387aec137615bb0ee585f2c10560b7b0f9585dac3a360a070f488279c2ed258ad0bf38781419f217790ee192e2add770a2330a582dec2ef61f7b047d8772c2f96082b0515827ac2a360c9b0f5d8201c3ad617eb048d858ec120e0aeb05fd82e6cc4760ce7339d822b4125a1563046285cf43d221de3050c87c0c2e0662c4b39dc288c11aa4e3b0582878143bce17e70e98978ecea7615630416824b42b1a0cacba9dc308c3ac61dcd064b85b442b620c530b4987ecc2e961ea305218571418f15e3b8f549b8ee3d2209e6a71dc2354efb60c970416944643bce16d10f488279cd7da7b6d3ff6588ee3e0a443b051182ab4115a092d0ab1823143d22635aa21dc288c11aa77db2b4d820b43aca09a30b7185f0c3d220a250ebc82e4417d177db8511912b4cfb71dcd23b551f6e144616e7362d9796c3e0a4d5d34ad82c5cb0d655db0ac6912b4155a092d3b2d5576e2d5a0a23046a8325c2bca775b252d95a6c16f6177b0fbd875943b9617cb04158326c3d761d6b048d8216c2c7617bb057582fec2c2a082d04d187b8c2dc651190f4885f0c3bce0a2535ad85b44188a15b904f682c7483e60c390436857243e2a093922a685e52eeb708ad18ef99d6e11aa475b8bbd85f2c16560b10b5adc7ab415521eed062e857a2c6b71ead0eb282894aab615c30b818e64c19f1555b8f568778c2f861d3d0f2187bb2d2b708d50fc6832b4116a0b11047e98a6c16555e5b867385b64f786761abb2dc7734acb71563332dc201c3b96167b05bd822d4a2394a5b851182354e2960cfd0ee587b8c1476082cb62dc237419ba0b173de18339ac8b71fff368d8289c124e0ca70b5382e9c10ce16673b8d82c9caf361d270b6c9400cec35579b8fff87c1419ba656d26ae905f43b4e759b0fff8242413120aad0fc68269c2bca429abacdc7ffc3aca4feb04f285794134e1f8d065682ab4125a29313275820ac11fa0b5b059a85952ed3758f304a955a6e144608d50ad28578cd6da082d0ee5858ece296629b8be585dea85370c010f568288c12124feb04c483314115a092d0ab18201c3b9608eb0b3d82dec19fa4cad35c6878742bd20b2117445dc6e3ffe471b338dd48ac134d471b851187e3411ba0cad05569852c125a0b7b04848772c2f9a22c0b68ddb06c1802090931b5822b42f9a711b17ba9cdacb9422930b88dc7aec5e321dcb043e859ec16f6511cb70dc7ab43c3a08a8bb0dded0cf585561b8635859ac12d61dcb0415878ac16f615bb0b03912f2c437522b0ea785a3c2db26382b60ddd06c7f162f74ba0ddd134c295541ba03585b0c12960b4b0b498764c12a61e532fd9856bc120a0c050ac792f143edd4feb8600823543aca4deb043e824b4184a08fd05bd8772c2e5608db056d87d54196a08a10ac8537ae18021ead32759c52c11fa0cfd0ee5829f42f7a156b04758786c2cf615fb2b7685f0ccad61e790ebc82fa42bd21ec10ae48787415520ab905a8820441982))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x773730478e7fc6641608f8400829243d9a0bb10f2087c24108a1e45055c85b9c123609290be5833ac2fd1730f8b568308c3c160a8b0ba58272c10da718b0f519583c3e2e0a2d044a85af4141a1fe30e9885b14178a17e704f3829a417d217792d2e823aaac1f1e9104f382f143d7a1fe30616822b494b6569b0bbd91b0c15717c0f8fb88308ce7ee09313b9b9dfdc3fe21ecd27fb85a4c2e9652b738c58282c996e1e930aa28552cbae61ea2a7fbc302cfae577f784a982d4c2d261d9306058252c19966cb73ddb5cfde15a26a76a9fbc23ac17d163f78502824142fce1de736fbc74c49bef0d030b689a9daabef4ef70f248299412120c6b0b358772c105608eb05bd87f2c2b760cfd27a39689a9def1fff2be3983dc2d420ce127a3823842b961fcb05138329c174e086705838789c3b96082b0f9d859ac8e6e1da7040285a34ba8d68f7851182354197a1ee322d9583de3ffe62272a9396f1ccd8e6e77065382e9c2cce1e270ed382c34eaed6b778afd82fec2ff61dcb0415828ac3d761f7b0b75935deb44e0cfcbabbc7ffcecee6e7705138249c2d4e086705838769cb76e0ad126a3826c473fe4472b73bde09c140a5a76bb3bc7ffc3c4e65573c13856e4b4ef09052bcb5a9de2d5a0c23283b87e0c170648770b498254c1516174b2239821b43d4609b10bf285b34a39a0a52a43bc314caf4e09b0a83bdbedc13621ea5223990eb415856fb786298794c2d261d930ba582d2cf76f718b056156ede3ffe5fd721db9e15c120a7827242b50ede10021f710fff9d1accaae7827045391004126247370ed39dcdcdc6e5f37265b9b2dca56e1693062985d4c12960ac30f529c62c17620ccb0f208764c98160b530ff854ade3ee209530ff887f943d9a0b74b65bc77d4a16d4cb78fb88302c2c16169304c98254c11a61ff1223987f84981550b78eba855d42fca16cd362b57cde3c060a03362b98cdaee6f0ab10b58823449ae5473784c696f72f66f16ad061182a2c2e96086d060187a8ac66f1f71261b820043ee21fff062985d4c12967e370ff8911cc17621e41260587c243b4e0acd04c682ab2fc6f0b530ec99bd5adc6f1f71061185c94846e08e3321b87fc412a60b530b498764c12960ccb11da508de3ee2443705618252c986f169304a987fc4c86f0d090484510de3ee20c2305c19ff5c2d2609530ba587fc42a8a1ea2bfebc252c13855fd78f1c9e15ce8ae65572bebc7dc418460931066890b5c3f060b833aeb9975c148a16450ff887a8c16a61d9306655d75e12061603362b5975e3ee216ad061196b5c2d260953055982a2c2e961ff1061c821b4e3161ea30e9c858f4139a17b32fac8338ab5af08010ed9874e42e720c390aa0907ca85af68d727ab8340caeae1db304a5874e415860c3938c59b4543d6568d78fb8829143fe2095305a985a4c3b26094b37abc332cef794f57b9ab9865caeaf1693055985d2c1872718b0e9c8a29c1585735784008240c2c0641572cab830e42d261db3049c85504d54565578fff8789c88ae0cd6acabc5ab418460bf30f0582a2c2e965256a0abc5ab4184616b30f59826cc2b661e9304c98564c3b26090b04658262c101652578f51821b418ea0a2d044a85fd2d8af16ad12b98308ae8af1fff0ad3829bc88af0a053c135e15e3ffe15b9382b9215e3a621e26b82bd09ccaf2e7826b02bc772c1056155b05bd856ec9f2f0cfd327c823f2af2f64f3294b830dc2fae1e37056b8235c17ae0cd7068183434188641970bab8311413a261970b4985d2ce3160ac30aa587a4c17660a290b9c5865e129616c2a0cbd2fcc19fa08fd2ff38772c3d760807269359a5e1296154b0b4987a4c8c2e09330f1e8bfdaa52f541705bd8772c2b960c6b16e092fcc3c1a6617384b9699c9e1676e727739845c8e2d70978fb88308c2d0a1e8504c285fbc3c5e0baf2a7985b443a627cf2a38bde19c100275170b17859bcfb4e16d106819351caf4e09b1049887504808175178e989785c3b3e1f2f062183344f35a09b10f52996b488e561178b568308c2bba7ee6af0bc2004fb4e094133935d85e2da267273ed35985ec21a0c00a30bc5ab43f660a8b04368590c83cd72178b568314c3c6609b1054c911cc2c524c178ea98f9cc10d954178511833f411fa0a3d055e97f9c3b965de70f0682ab4195a1ee33a7957f9e18021ead04758556c4d0a09551112877041142179d0ef487a5416b21f6904ad878ac3ed55de78f5d8201c99f24d272a739fb9acbcf1f7121f9856c4ed361ff10629911cc2c5a1f1126e15079e2f520c78bf73d699cedce56e72773dfd9c112d76e7a9b3822faadcf7ae724b392b9c175d7ae78bf7826fc2d7e7ba6a573c7dc4184649670f4282614a9e61d31062185b0c6d121fb8aa73c20043ee21ee104f085784170e1f87042385e1c188a40e78f6294bcafecf08010fb88214418a20a51057387b9c2bce0be70f628310c188a0d032e7954d9e3ee20c230aa687534169a768b29f985b441a061d310621855d4101a34b506055259ec2ce1d6f0fb79ee9ac2cf1d3106219d99c2d5e15af35539751aeccf16d1068195e9c2d86594b04d85699e100216ad0fa4833243cee1f37059b832dc2d6e1d310b68831143d8a0bb926799c42af0cf09bf3039856bc3ede4d470b68874c41361406784009f6b4af4e0bb104d885504f11557a78f52911cc875a09c2bdd3daa9cfb4e1d9f0f97859bc3a627dad21d3c33442b617da7acd3858bc2f1e16d106818311483e6417b061c874e2b34f1d3106219d02c3b620c530f2985a4c3b260ab30fd985d2c1696718b05619ffcc1a061ec504675aa9e891608010fb8825043c8215410ea09229c73fe7b8126a3911cc136209310e9887fc48f02162ea453c793c3e5e166f0ee783364188a0a990e989e6b43c66647304d859c9e3a62740b2885826c42e4a162506298794c2d261d93055987ecc16967ff2a693c7ab49f420a22aa93c30043d5a1f3b045d832ec15761dcb0be5820ac14560a5b0f5d8216c16b608fb067e823f4c9f2098d15028f292b44f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7f047f8331c132e1f77050f8297c3b7e547f05475f9fe3d5a08d50bbd9c9fc3ef5767f8f568288cadda0ae3050e825ec2d06082b0b7d5c9fe2f96082b042d82d6c12aa161d048a5b1fe3c2244aea63fc7724188a1738aa3fc30043d5a0a230bff823548c7e0b7b0bbd87dec11f6744d0ee585f2c10560a2b049f8572c18d60c1b0a8d87aec3f7608070595875ac1236085b048385c6c16b61fdb05fd82e6c148217e11dd482284152217210f908553c1622155504aa85f3c561216d90b44822243c1a673f065885fe4be7e1d65225f85dd4182a1eed0454826e4155e713f05118784c14260a5ca25fc7ab4144608d50b26824542c3a091d0ef185f0c14261562af9fc5ffc3b4a5e3f055783114f67d673f8bff8c67c106d7b3f8bff832c49a7e0abf0b2685b443c0a156f0f62874c43d4265e6a69fc7ab41446177505c683054c0be0c850f768250ce27f15630eb18778c827f5f5f051e9efe2bc7f0b050682859342eea0c1504549fe7a8c7f0cfd047e828f4157a679f0410912bc1a121691060087ab42ffe08d5049f9d77c3b961e1b0aad859ec4b0222250bf085a2411121e110b88822841522161d13428553cadda15550be7832f42db21e0d0bc68758c106e08052faf9efe4155e6b5f04dc5d77e2ffe15cb06358306c2a361ebb0abd8201c9a4e4cf90aa79e5342f9e16d9141598dd42fc21689044485c449ebe745f3eaf878e485be083715f78b9ea85bf0a230bff85fe4b4be156f057c8784c2cfa15630b8e82b8cccbe17cb0ead993e43c1a0bc90f509cf2abebf1e33179b824ca9ebf17ff0f7c87694d6be0a39055785be4f0bd6b5f8bff878e4180a0d050ab79697c106d7d5fba2f878e4aabe2e7b0f068c67aaabf0a230bff820dc2ff25a5f0ab782be43c26156305719997c2f961d5b0bed877ecc9f237ed0b265997e3ad6091b370d826e2b4bf1ea90f62874c43cb2778b06598f40488e615930b1685b4c3f11745f8bff828e4155e0cf93c2fc7724188a156f054c87aa43d8a2e84b02fc5e34171a691ebfcfc3014160a0d050b1c8593418621eb8b3cfd76bc1801479f8be5820ac3c561f2b050382eeca73f4cf90ec858e7e18021ead32799267c148215cb05e59311c3b9617cb05bd94b1c2cb65040a4cfc30042d2208a10b9087c84895e52c70b448784411121e890ee59bdcc1836151b049d87aec109a1f8d224f825543ab60b5b0be5820ac3cf60cbb0fbd916ca893f1ead378f833f411fa2a050b0e8216c3dda17cb05de822ec8d296f1f8f568288c11aa177b0fbd823ec2f96082b05158246c10b6171b055d82454115a091d0e8e854b4b03a0c1304899a47c180a16390f5c5a47e190a0a390b7c5c47e18021ead051185ffc3ffe08e9056e9a07c11da1fdd041e8598c3cc61f97053685dfc18ce3c89047082dec3ef6538b0ee5820ac3c720c6b0575934543bd21f2128b75a07e144617ff0fff92bbc91de0a1705db8587c18120ba3043182a9c3a9208e10b2083004abde1dcb0aad82deca58e08fd0f9a82284444a0a41062a934baabdf0c010ae5824ec14820c01046a85a44114255270a96832b4115a098d0416858ec3c7617cb04158756c2ef60c5b15028255295df0c010bff87ffc3d2e177705df85e9c3a9208e13c7a92d0c3e761dcb0ae59549c2d222300a477c5ffc3ffe62cf05bf823fc198e09970acb87ddc11ee0a1f052f876fc3f4e08e13eb7829942c92090906359ce3c2cd57d6f8bff909ccf0e6083704029a4bc140a09050ab782abc111a672f0b20929baa2df08fd05bd8772c18d6688504845b9be3d5a179d33375d9be3b960a5b0f4a599be14221f35048487a545cd20a6aa537d12bc1a126baf2137589be188a4066a137c5ffc3a620c432237878442a9e0c450bf09ceba88df0c0105bd85dec3ef61dcb0be5820ac2b961d6b057587f6c1482164d045087c843c2209550ef48305415516baf8aad9ab14c65d73af8600833f411fa0a3d34d7976be14826daf8fe5858ac988e55af8415878acbf4a0a0705dd933e2d35f0c010f5685ffc11421f210b4882a4412aa093f0be79d85c2c3a1ec5066c99a5ca95e1dcb0f5d87bb42e3a5caf0b1695e3cef795caf9e808334412a61693390b552be2ad608eb28fc512be11aa09090635859ac12d61dcb0415878ac3a560b7b0add8581c19fa08fd269382c42ce5f70d1269792cbc12115b2fa23998eb2d65f0aa13c4852cbe180244f9307c98cbe16b6082b0fbd833f483f208fca697c572c2c561dcb0f158556c16f60bbb27cb5a4be2ffe7b532b799362cbaa658811bd5828f42a9e093f047e85f842e220abd3e1787834e45e44f904845c8beb44e64f90f75878ac3eb57c2f860087ab418460a230bff824241a1216890508875942d8a1e130bac85f3cc6ea5fa5066c82fa4104208a10475833ac3dd644c70ee585f2c3c561d630e9e8326c3d76085b0fad87bb4144a09550b8e856e413ca2a053ada859d43d261553067985fcc11161f4b1e80911cc18ea15cd0f51824c43c5a0bd50bea82e0c3f1208350bfa8a72415a562cf860087ab43ffe734f056485b243ece1d8105b68549c3a9208e10ef4823ac19d60aeb0f758772c2f96082b0f15831ac14b6085b065d87dec3eb64737047e8a8148485734f860087ffcabee1f910f28825442aa21f070bb38305c122e16970bcb8795c101216270ea4823849c9e080505fc8559c109a5098a727daa3c8c9e088d2d279763a8c9f156704269bd62b49f0c230b8282814120a15670bf38779cc7ee1d3106218325c131a0aad065687734185a578f202782f8c3d4616030668941da809f0a232a0e8558ce70e080734b59852aaf1f1f4b046587a4c1326090b0ff9831d41019738f8ee5820ac11d60b7b0add935dabb1f0a232d478325c131a0aad065687734ed1e092d0b09823f42ef61f7b2c0e85f2c10560b2b0575930542fd1768f851195074995a1563181482deab51f167525475aa3e9d5a5526a547df03c10061e0305018340cd8ae1de7398785a4c18a6175304a59a23cf4020ad104d85a23e1262) (ReplayFast.packedGroup 6 0x1f717b50827c412ce8ea18ffc9bd63ed43d6a10ffcb4283ad431f716d40aea04d3321ff937ac96e6419e216f10ef787e3c3c5e16a11a989f4142b961dd30ee585a4c3e760953166460a863bf26f58fe50c5ab41846e721505087fe59a42d0a16d40aea05614215dd05ee85a8c2a7e1d4f37ac85ad43b1a16bf0af28d0ec2ae61e930679820442ba9b0a1ea90b4483a1430ad7061b85f5d9441a0a18fb8827c42be21d170ecb8259d750217170b5a87fe4deb21d8d044b857943a2a30caf390c20043ee216ad065885fe59a421da15a60bcc8410a20c510ecb934cbe6430c234e9082a8c2d46153f5190c5ad586431d155e9087e53fa4308f30eea6f48612e67a2b05b967487a242da813e5987e3b9a4309ef0e8b8277c17beca20ea90c2b5db5021f8f0b6caea043bde992104f787d85ec819921c4909a664c4ba16a12dcc624863b1a17ef3c5e8b0eba243ca214f1085f5cdeb2084d0f068277db502de21e7608253b3c43a6210f868277cc9e60b0d045f7d8863e760abb0ee5828ac11f6ea80d310f6a057441c6218b5a911b30c4315cb34b5a97037443094f0b6caa885d443d2817b206a886f7fa09dee510e3f0416f608fb0ee5828ac2b960c6b055da5084e89adc21158482ab3b8431e0d05c8b6a05ec82d421052785b643d42be40ea10c7684d7b99421cc10b6a05ec822dc10f06bbb0464d673450484660862d423531233c8575c6702e020f810c288c155a0cad04968b903c0431dd70b5ab3f04155a090905e682f5c3a2a090d0af28a3b39f831e0d2fb663f0619fa08fd72e0832c4deb21e0d042687635278235310ae582f2c988ea5c10ee585f2c3e76167b0a9d889bc639193c18fb8b6a05ae0298810684bd7042dbe1edf56e08e7fc3fe1adc18b168b3744b463ee2fae0f3b04f2b9b5c18f9d8772c2b964b44f2e0f6b053381a5c18fe5858ac10561e2b050382eed010199c1eb80a07056582da817b20a62042eae15d77aa085b6417ae0c8d2b3e607063c1a8ec10b50b6a05ec82eec18bab8575d9d8316d92b3e63b072d82da817b209af742bad96c1d360b53042bada6c1a33c825843f421fcb2ad7858abb5839d410b50bcb048cf209610fd09b6bbe583088d46606cb061802bcc10f9d8772c2e561ebb0403933e59981bcc1851182ab4195aecc18f718584ca839ccc18a9087643198388c16a60ad306b8f6a8c0ea60e6304d7b994c1851182354155a1ee3041689c843b960a3aec60dc0b43fe198c1e4408eea3d1830c492ce16a3068f0e4c4734a3623063d5a0a237f208293c2e7a0b3d2c35a7d0415b209cf063e87ef4cc959f418b56aad04d0ba0c530b298794c2d2615930ec985d2c3fa60b4b38c585ba4ef7a29b504e183274f66dab418b568254c16a616930ec98774c12960ccb0b749def4476a718b064e8e5b413859d41ed40b5c05ec821ea10446b0503ea830bcd05568284411121f3b30548772c3db60a74fca0c7dc43b920c453e829c3c43ba60bd33bf685a4c3d261ff10619824cc18224fc4e0a0daf74149efe418b6caf906f6864e054f20c7dc4f6860bc93ee2927843dd1f641860098e7dac830a8169806590617fe17ff0fff82dfc2efe1f7f047f8331c158e09970acb87ddc143e0a5f0edf87e9d170208490bd28219414ca09490b24820dc12120c6b0535859ac12d6c8810ee585f2c10561e2b0aa7823ac3c36155b0b3d82dec3a361d7b0fe5856ec2c0e0805067e823f4429e4cf92b7685f3cf29a0cd965c082a3d57021ddf233c993e43c1a1ea10f5685ffcf78a6e1d3da1876c41762156f0b1882d4415f2722704dc6ae063d1ab700e5c0dc9e4b44d8b818bffa62041a12fd8151c082014106da3818bff909cc3ff20a8efec0c5ffd0d020837213982a3d7d02da815ac0b12043bbdb5818bffaa60416f6326b15848772c1a0a15cb05578a0acb0f2e9818f0699cfb5303d7010ad0bc6031303787905577c60743020b4506828c5ec3c1a5d5cd0c0c5ffc155e75c50f069e1e37d030ba11a989c2142b960bcb0fe59311c3b9617cb041582dec3e560a0729cf823f30d03b4814d40b2a037503744d6b8076a062c226c7ecd40c7c34a455ea818f5d8201d0101ca818bff8777d7102c4816940c25843f4246790ae587f2c2c564c470ee5820ac3c560b7b050382eec11fa4cf92fd26d2062ffe16a104d08777d7102c4818508955fb09031e8d7c40c2684a455b8818bff9c47c3bbd98818600afc04150244aee440c31ac2cd6096b0ee5820ac3c560b7b0add8581d01030cfd2693823f37e03516f0484831ac3b960b7b6b80a1c031e031eb96b00826e36e031da12afe75c06988e3f8b19c090614429dc7018f7c93db30e0309090535859ac12d617cb0415878ac3e5615bb0b0394e7b66030c05057c74c063d5ab6017c80823f42f3a6e6f0604a3404131a0a150eaa8556c3e6a766ec680c7cd43d2a0a5b0f2d8772c10560a3b0f9d874edbc01f901860082dec2ef61f7b047d8772c2f96082b0515824ec2c760b5b055d8284417821d5504c68bc85bc030a23046a82e8c10c6082d045685cd42a59b601f600a5803ac030c050b1c6580618020a1105e08584412aa155b0ead82d6c3b9617cb0415831ac1276163b0f3d832ec3ef608fd04848288c11aa0ba30416822b4116a226ef600c288c131a15550aad82d6c3b96082b049d832ec3ef60cad1e40823f3f0030c01051185ffcaafe1d8505c285e143f0a15b70b778587c2a3e0c9f06048218c3c1e60ff31ff826349a5e0a4129ff8555416b6082b0fbd823f42e220abd24ff54ffe11420c00b1ffd63fc11fa0abd060085c4493fe0a410ae58772c2ab62685296387cd4444949ff860085ab411421691054885c843e4252c705678772c15b2151b0abd859f4f29a171d0b7c85ebc13f21ea90f62879642e661f330b4987a4c3ba6168b0436830a419d158ff860082decfcfe1dcb0ae594a42c1ff0c010f568235419fa0b7b0bbd87dec3b9617cb04158572c165617eb042d82d6c148208a105888555412aa179904c69d5fe3a3a0914aabfc5ffcc73e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabd18e988310c3f718bd18bff9f8acee560bd30fe987a4c2b26088b0ea5857343c06b9d0eee8c200418a61dd304b98252c2f2aa5d10f7487d04d5460bf50ad869746154a16a50ed882fd43d85b9d18b618270c17ea50caf4e8c7dc418469a810aa687534169a174d0f788548c16461f0d3d258586410020a0163109faac2c7daed185ff857fc10ae0b1f05af829fc15feead0f368c31ac12d61dcb0f1587cec2c0e0aad33ed832b3d5a3b8d10f86bb345a1a216930629825cc100216ad05f287d041852179505d882a74982e4472f668c20042d5a0bff050082f957a42343b0bca82cfc153a73cb05ff87aa57ea1b8d1efa887c35a1a2169306298774c100216e905529b68ba1a3095305ffaf484d0ba446135f682cfd7ea31e91061777d463e1a966105747bd46100216ad0fffba54508a217490fa482a1c3d0e1d670bb38249c3a92ea21043b87fe516a21e0d0f86ad54316a3f55171a8a55442aadd351a23993815b181e351ed40aea043b1a0b37053b879dc2db216b50e8a8579419d2206f0eca7d547aaa2b551eb508555baaa30cb14aa8c768569820a770b5a82ba410661d930e8a85dcc3f29e951840085ab43ffe17650fb2823942c8e09470b0b8245c19de179f0f2f85a9c3a92ea210b4f87fe56ca2c4510f46a29436ca31e0d452887b5d75021d8d04cf8767c6876097305b985a4c2b26174b0ea58dbfb14a31f710658876856982179504cf825cc2ae60b730b5a85a4c3d26159304a987bcc19e616532239943f417621ff1058485c2413a9c451b7ac87b5b08a31f710fffbbe442dc21df1058387c1c2d8e17c70ea4ba8843a8eff910ffca01443e1adf90c028dbd64110dff918f0687fe5bf23da814fc8d05ac170def91861187ffd87221f2304518328c104e0a570f2b8599c3a92ea21041fb2e443c1a1ff95d409ae442e7dcb91d1c8832c42ff21da10f86ad305c723a3210b9f68e47ad421e36e1c8c7ffd4ac20a270b138329c174e08670b8387fe43ffeeb110593b22050c42f62142c887924121185918fffa62443c1ac99104c6821357c221da6e4c8c30043ffe09a76e488769c2bca21471f319ee04c29616410ad09158416f6177b3d5682905b3421dcb0be587c543e4e080704838751575221d2d56486ea4610020a230fff822b4125a15630eb185cf42fc21de31abf8200c3e825c290f7482b6413221726ee48c7ffc3b1ad8910f136b2463ffe1da70af28851c7cc6614b0ad085e5416f615150ee599d1c2f9a2720ec48c7684a45598918fff91d64155a0acd5f888789c111a1fff6048b78448e6e1da6e048c7ffc134e1da12ca36fc4619622b710fff8769db62209a70600a1c458e2209090544875c43a422e88e388c90ac121187118fff83414d5e21f26ed88c265545c2cfe0f588c7ffc2c3216d9588882125ca221e0d66888789d2a221fff5688b4f83fa230c010f56823542c3a09c10f0a6b44745c2b360e688d11cc3d6209530b498774c8389951186868769bca23a9110fffbdd84132ae9110f13a8b85a6c2cfe0f488c7a85a8c1a9118fffbdd858222098d0ed36c4463ffedbe10ed3a78443c1ac1118fffbdd84109abe118f13b78463d425d46cf08c7ffd042215490f24a8f843c4e09090635859ac12d61dcb0415878ac2ab60b7b0add8581c19fa08fd10a7933e55702172704d3993e42d42be613a6596f330423a011068687ffcba8e1e277208bd0452822d3617bb07d0463ffe1605370e8229b28234fc77bb07904745c2f760d208c300412120a8904c4b7f843ae21d65781087484180e0a070be5820ac3d564ac505bc822c3402316a17df082655a6c21ea167f077f86144617cd04c489944a839cfe18fff8789c3ffe4fc727b6858141a0a0d09045399e243e4dfbe18fff85684134ddbe1e1708783547c21fff79f0acd85a7c1f3e18fffa4f85a7c3170d04d364f863ffe088d717068f8618021fff0bd28219414ca15490f248789c12120c6b0535859ac12d61dcb0be5820ac3c56156b0f0d8556c2cf60b7b0e8d875ec3f96161b0add8581c3d1a0cfd047e8853c99f209a7051e95bb4c9f217273ca685a8525c286e10f93a3c04197216c10b1c829043a420b21598061b863b920c450f74be5043ba617d30ee285a4c1326174b0b399c62c134992e1c7b083003c5c31e275170d98249c11c2e18fffb1d84f6866e1d04539bd743e4e0c055bb0bdd8509c2660959b0938243c4e1db10498a790309c30c010fff821942a921e490f138242417620c6b0b3582d443b96082b0ab58786c2ab6167b05bd856ec19fa08fd2b76993e413728f618f609b86beec31fff79b06dd863ffe098d0ec68269ca4561e26e3b0c7ffc2d42ab6104c687634134e1da10f136ad863ffe9d6159b0bcd86e2fa09a6d9b0d9b1da6c31f3b065d82aec3b96082b051587aec16b608fb27cb675863ffe15490f248789c12121da10635859acc0ae09a6f2b0c34142ee1a561860087524e596a1a10fc88794412a21551060b85a5c2f2ee3a10bfc87a8542c191618608827343e11a161e8308779c111ad46147306f9863ba61fd30b498564c12a6165334656398610020a017130a99852cc31dd33d1587f4b4cc31ee9057485a9594c21db10e989a174e7961f8332d6729862d5a1e533ed68764cf3960b4b2b0278986100215c905e487d042dce0bb10ea29f6b4d7da17e704f3830143f8a79cd045c751862d5a1ea50552911ccaf4e09530ea985a4c13261dd304a587a2c3dd216e90f61877b49eb9d061cdd083344111a417b20f9830e5df420bb1059287f241271efa18b568308c18a61e530b498764c1516174b05a59c62c918a77bd04e187a8c3b063f02cdd0c22343a62586b4fa09f6b48b99f3a18af29b0b410aa5625746078e862acea9a10f0687634109ac9a1064b82c5c3e2e1ff90af28f98cf70215a1042ab66843bce0d057cd0b3b042dcdf9a1b0a582e445fc5d9a18681882fc13a227ced4d0e0a84a131c9a18f0682134162e1ff935c87468614460aad1318832b34343ea217e50878353d4217f90f86b34833d43) (ReplayFast.packedGroup 6 0x75f2cd24fc92594929a810aef729268cf2278169b07c9263c1a522b0aef82634ba8e0cbed124c2ffc3ffee58905b28785c2a2e17b7057787bbc10be155f0eaf85d7c19be0adf0f5382a4c10ea1fd90f50a21243c1a9a810f4f82634ba8e0b9ec424e1e243d3edf8905cf82a35ae12be610acf87a443d9e586b2de677e263ee21f0d5e90a70c42b3ec3090ee5831ac3d221ecf04849afb4efda4f8ac3c4f07c4173e088d4dd0b4184b0d6086f0e97a7d04180a16d9056c8313d52121eced1c4c288c2caa155b05ad8772c10560c6b0403832ec3ef60aad0656bc08411faecc1067e7962617fe1fff584482a14102e0a170adb82edc2dde0c1f0a8f8747c2e3e0c9f054f82a9cacd60a93043ab72243d429a896830824bd0d12c4890af787a3567e25c6b05f78301414fa17af3d7682b3b0d132f75058287aeca65a5e18cd44fca24132a8889233cbe2242b95f2898af785d0c3d1ab3f16bf8971ac17de092f053e83015c911dc898f50b522411fa0b7b0ee58572c3d76e8894a447522789129489cd40857bbc91317af2c5682b3b891327810f5dbe2263b969ba168308266cf979e88984ca919e44f0288898600b5905f001b08985ff87ffd42120b4905b387d9c3b6e1fb705bb85bdc13ee0bf70a93969ac152608750f50ab423ae1316b545f865c2611aa0a3b0f9d820b4155987098f9d878452981bb098511a2c243cfa0c7d0bcc823142ac58b09851187df43eb2173d2a6264c262d26494af184c33f5a34208fce184c288c3e760aad0656a6bc43b9a092d3eae6b4273742088d6f0887adcb0d6522b04bb831dda0c29f41055b85b6415b20c050b9b822dd52131d450fe2875941336179b0ee5878ac2d766346d084c2ffc3ffe82090fc885d9c182e09170b4b85e5c3f2e0c570f2b8255c2c4e0a93043a87f64111a1ea12915a6e85a0c2586b058b85f9c3bce9f416e38830142db20ad90f5d85b9d7fe209e6c104c2ffc3ffe97f105138249c194e16a705d38219c18ce0a670b338799c15261ea10fffb41843e4eaff14ff887ffd3742088d0453961ac180a9f41046c85b6415b2dc71059385c9c3d76bff18ea287f14e6599ff18fffa6a04134daff18fff82ad4176a466d79f88269bafe3e91151d865fc617fed3f1055a91dd498da466d043a8768410ae0b1f79f86afc6160a08830fe162fc6151af3a0f9f8c7c358641b3f18f469832ba7e30bff40f88e40415261f1304038281c2c0e15ff042b87bdc163e0b5f053f82bfc3b96082b0f1587cec3f96096b78f887835d3e2098d6f0887afbd3e30bff0fef87684c1967714f8f8cce05c3e2341115b885cb3c3e30bff0f5fb07c62d1ade10c0f8e7cc5bde2088d477877bc617fe0af70f7b877ddede20876c778c7a85e5e1f6f18feca75c36de31dc5049887c443f11e6f1f5788290418020cbb041582d6c17821d54cd78c7cec5b81eaf18600832ec10560b5b16827cbc610021f715cd887f65a9e208510628827c42be21d170ecb82e5c2cae15b16e3898834131a4d47044b753c63ee2f0f1067785e7c3cbe095f046f85a7db8e2620d04c68767c9a8e39ff69a87c3c61846ef71057e87c8c11460ca304ff820fdb8e2620d04c69751c137def71d1b8827bc13be0bdf4bb897d74152209cecbb8c30042c820a410ae58772c1336d46151d8a31c4165e0c6f0602a4dc4139e399f0fe29dee326e30ad92c35a7d0346e3c8714b38b75c532e21fbf4eb8775c6123e9d71ee38bb5c63d7609bb0add8fe2deae31dcb0be5820ac3e76167b05bd854ec2cd6f9718484878443d1245b2ccb8c30059ce209dd6e38856ecc41a082b04c6859ac2d7e16410ff28290415221fcf048482b643c2256ad0ea7739c61802d461463885905b4e20a40cb38c572c2c561dcb0f1582dec17763c896e38769c61002dfb10f568288d38e2dc71041e830f479120b6f041782dec3f8a0b690ee587fac3eb1dc7193c0bbd4338e3620d04c682a45bc221dcec638c20043ee26aed57589f6b43b620bb13ee2878c43b721f410ff887ba412a616a522d6721c63d5a0a2305fe87ff4113e097f0f7f855b52f62d4610400b5ec5bf630ad935f682ec43e821ee90ee985a4c12a6685cebd8c2a44145d97b18600b51842c820a4105e585f2c2ed61d1b41d8828bd47621daf4dd0823bdeb621fc50602858c411f1a3b18668bbe84176183b18fcc9afb4f5da17690ed8823bc2c620cf90ed285be3eb63d4610ed8bbe854b6216d93da1696c6145e1f4f0477b4ac43b5db9b185ff857fc10ae0b1f05af829fc15fed4615b5882ffd5d62176f4b3082ffd816216e9057485b6415b21fc945586bac610026aed3ed69b68c15d1b6b1fa58b8ac43b620bb10e9882ffc2ede0bff2c35a7d0411b216d9056c8334515630b4f0617826bda5631d4506029c3cbc56316ad06298794cfb5a6bed0b498764c3da6174b05a5831a4193a77bcfa58c20042d5a0bff04d482ea41242546b06179edcc3b62176f0f6c821b42ca6efa10ac9826bc3fa60c0533e282d3c3a8a70f2e058c2ffc11b215d90f7482f24169d9f3185ff826543b42db310f6c87f642bfe08570f7b82c7c16be0a7f057f830bc3e1a5f5ced98c20042d5aae310ba487d2411921d6704db855dc19ee0d010bd682ba43ba61fd3041985a4c2b261d930fc98254c2e660a4b0b298752c2ee644730f8687dc417fe1fff05d8876c538624e050e9887fc4192216b7068487d44196e424714da87514180a15bd36f985b143f8a09590f9b6b8c61002aed1048085ab418468a31057e85bf43dfa15fd0f918228c19460a5704ff87c34a8365c7b71c8628c61846bc31055185a8c3b2e1f0d5e90a70c42a7e7b6b310d6f0c610021e017618670c62d6a617cf618c7dc41846e9d10bf887a14130a0cf10b788748c3e1a648b05f2ae0c3f06316d93c5e6e0c61002ddd10b498254c3da61fb30fb982a2d57a287d13d5682dcc2ee615930ec98594c3a9608332de6b5f4417621f410f749f8ac2d4a49f4ebe8c7a94154a1ec30b7487e0c18d187d18e8a87c542eaa34c106149e72d17a1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf020eb8cc30043ffe21473dc09eab48ac216416cd0854543e4e0d050ea2b64654632fd1905dd878ac2c566ae9156b68c6616f61dcb5a8c8c67bfa330c014a8c8aa5d6a321dcb0f03a64642e42750505036d466180215cb357465466406a1f3b045d8772c2f96674704839270bb233afe9137f664661446092d0e96ae0a392330c4d04428bdd4a05a66dd3fb6935743d760aad0ee5856ad4822c710ef0cc7ffc164eee198b6c87fe4acf9ce19d9b4b71a4132a0b9143b4bdda5dea2b7e9420cb39a43c1a1d8d450c76867983230b50484831ad28320a6ac50ce70643ff24f6d13908242464d61dcb0535859ec2f96153b11378c2d338337345660c7b0678592de217ae07306664d6bf29185a8572c179694198ee585f2c2cf6153b1137610672032d8190ec6a39a3b0331e116380830041212166b041587f2cfe0a1721126f64066180269990ec6878441212166b041587f2cfe0a17211daf6bfa618026a71052087cc4e501b7e98fea90af4e89a1ff946f469fa717d2bf2905a2877442b961d650ee582844419616792f6162fa6180208d50484831ac12d61dcb0f15874ac3c360a3b0b038b4cd73d20b11043887705b5518de9846a95b143c1a1d8d74f48242418d61dcb0e959edacbc99b9e9851182354105afaa8f4f4c7dc418460a2305ff83424f6d61e890456824b59ed2bf290ae587f2c3b96082b043d8781c41966ded0b358281c10e216c50ad28558c2fc20a110b8887a446a0a08b50eb19c70c2cf21f7d0f6e97b0c147a171d4c74b63a509d2e4e9507485a142b0a17230667878bc3f1e52f3056c9efe42b7a1e330b498292bc9d340b50ea7877242d5d84e9840085ab42e925934ec74d7f842b5d98e9840085ab43eca0ce50b67854bc109e66bd056c8c314f7f1a0e9e164b78847cc620b70ad0a70a43c9e0b8f04e89b3139ed3160506828ef3beed30bff0aff87bdc163e0b5f053f82bfd76d187698626822152751bb6985ff87fe42e1a3e63223082cfd38527b6b05a76cda618020bff0f28825442aa21f070bb38305c122e16970bcb8315c3caee3a154d087834109a1d8d058b8325c2bca1ff965349ee048ac2d9a14e148779c2dce0d050ea282e443d5a097117f1856ac3b561dcb0be587aec12360ab9045c87fb43b325148e734da6651cd31ff92dcc7d9a63ffe15570feb85b5c13ae1ed70f1b82b5c186e17d706438559c3c4ef2696e34729a62d5aec2906117c9a63ff2170d1f319118538521dd73db585d5b04d31fff0aa4875243c4ddc6985ff87ffd28d21637049b8575c3c4e0a9305daa75c328d30bff0fffa9ea4144e0ca705d38219c14ce1e6705838269c15260bb50426a8b85b8e21ebb0add8772c10561ff90ad587cec2cd60aad0656830b58e221605068293db4114e1f2706849a2234f530bff23baa76a415fe1fdf0fb082135a75216651c8094614100e3b6b148374ea7475293a9ae4c898ec5b81a3a985ff87be42c0a0d0527b699024135d9da98549b7bc5f352b5a90f7c950249ed9b5a9ae4c82ab54b52263b1ae0696a63ec209ef061fa3a83f3531e0d04268afbc13be1d4704f782f7c107e169f061f87fe59a420b910600aaaa412124f6d0635829ac2cd6326b0ee585f2c1056167b0a9d87f2ca48e30b511379fc142e424280fd54c558c125a08aced54c5d1535531d650b3c822e355530c010511834256b82a0a91935afca42b960bcb0fe58772c2f96082b04cd859ec41961eab0a9d859ac140e08710b9085f85f2e21e11050885a241162418b04968293c3aca1679045a8558c2db25ec30fbe8758c827e0b2ed054c58141a0a0c6f35c482cbb7e53f5290ee5831acc57a282b15e373ca617fe17ff0fff82dfc3efe08ff067f8331c158e09970acb87ddc143e161f052f8597c3b7e0bbf0fd3820dc1292d5290b328e404100e0a070b038772c10561e2b0fe5825ac6a6209097a94ca0ac4195b5298ae89aba3aa5317ff549487ed43b6a1ddf049fbe4a63ff25b90dc94c288c104a1679288c8558b525396410ffcad8a42d42de290684a04a5f0520d0519358c5eb025317ff0f0699d151c51de298bff824242cd6082b0adda38a64f0215a10eef6d8a62ffee2290eef87d844f021ebb0add82eec3b96082b0f15856ac2cd6162b0484822245056e9810ab8648a69eda6898f114c5ffc2e1a3e634e18824fd38527b6b0aa7670a62db24d3cf614c25cc16e616930ac982a2c2e961d4b38c59def413863bbf0f019cd33f05317ff44c06e0a6e9e21562ec14d55541335982985ff85ffc3ffe0cb10bfcb87242aca1e6578e4bcf2416fe177f0fbf823fc19fe0cc704cb8565c3eee08f7050f8587c14be165f0edf82efc3f4e16490484859ac105615bb45e4a59044f0289c90eef62f262ffeff48f9e4c2ffc3ffe1d490f248289c2c4e09270a938329c154e16a70f5382e9c2f4e086706338299c2cce1e670583824242cd6082b0addba724176a09a70ed0abfc3d3931fff6e388269d13931da14d407c7262ffe1fff0b8387524158de1c9b965820043ee20bff0bff87ffd299217010f80877c417e20b070f8385a1c188e1e470fa38331c2d8e1ec70ee385f1c3f8e1fd90549821d508a2d2c90ed0a75c43a8dd2c9ce64878350592dcc96164e7e443a8d82c99f31b732569921d46ee64fb5c44f019cc9e6648751cc41a2780e664c7a353f223e635a64e70c4f6d60b46ca64c2ffc2ffe1fff56a482dfc2efe1f7f047f833fc132e15970fbb823dc143e161f052f8597c3b7e0bbf0fd39f9ad9e91ff49855a87ed43b6a1ddf049f87685e7e1cf498f50a6d231e930c0104038281c3b96082b0aad87f2c2b76467913c09d584f3d21d54cda4c22342ffe586b4dd0855bcf78a9f41060285b6415b2154f0be787514e1e639010b03878ac12d63ba8d6a4c300417fe1fff512482534152e1e970ebb85ddc103e1f9f062f821fc18fe167f0abf875fc2f4e0a93043a87f64f1ea1f3b045d832ec15761dcb0be5820ac145615cb0f5d8216c16b608fb4d2485a843b4215df25a1858444f02ca490520826342d22) (ReplayFast.packedGroup 6 0x17cb0b3d854ecd1ee09ed043687e0c112a0c0d0f058242c2d261e9306298554cd0b9ef79c7bc9b5b510f208fcc7bccdeac5b821e4d05ed820ec3b960a2b0f5d85bac7b15fb79cabc95f5c9beeefa121d3b0de4ebae57a770bc7cde63ee2095305f98782c3fe20c7553dc70de67ac6a17904a585a4c12a60bf32239831d413620c0d040687d44112a5572cabcc74c41886a978d2bcd234db501c579848282814165e0c6f0e988310ceccec978d4bcea1e592f379ad50bc8252c2d2609532239b85e619a209b0d0bcc7dc4ef7a1ec3066595e3c3d4a1d930b16826c416a665b2c73cc2a2c3d16169304c98252c119648c511da719e618021ead0fff82b942dca1eef062f826043cda1ea70f4f821d43a920add0470825542ab61d5b05ad8772c2f96082b0635824ec16561e7b065d87deda8f30cfd047e8235477520b11539c9a3dbf0f30add51c46e1e68d8a15baec3cc299c3a924775729c6a1e62da20d033137621e6e4f217a105e587f2c8f3e162af03cc7ffc2f4eefb90aef601e617fe1fff0b8f82a9c2bdeefb9a3babd7635f7347753c3973ee617fe17ff0fff87dfc3f4e1ddf0fdaae2034f73162d049887fd30f730a0723f195cb377730bff75dc82bfd1bb1ebb98fffaf6e410ce8dd8c5dcc7ffd30521d26d9dce60a484d9d3b985ff85ffc3ffe16ff0bbfaf6e418cdfdb98bffb32e37b731d49043ab56e33b731fff0502bf764114dcdb98bff87ffc16fe08750433756e617fe17ff0fffbdae413ba09c70bcb85bdc2a3e155f043f82bfc3dfe0b7f043387f6415268eb90f46ad4e42a7e09a151907fae63b961e357d1c87bcc115a16930566bf4831d7398290b477dae617fe17ff4a5c8599412ca390104038281c3b96082b047587f2c2b76b2b9515c8597c1526175ed95cc2ffc2ffe1dff0549833fb457317ff0fffad2e415260ac70acb823dc3f4e8cb9665ce60a4151d8cb9b93c9c1546415b4b985ff857fdbbb194b985ff85ffc3ffec8b90eff85d7c2dfe1f7f0533adb6417b2e538e45cec2e53052158f42406c2e62fb21e8d7b9cb82e63ffe8f397c4082bf4104e1e5705fb855fc13fe16675a9c9a8cb1e730c9f7c407dce619bef880db9cc59ac8fc63e0acb9cc8245ce731e2d0f5169ce63d124d86e39cc235412120c6b0ee5874ac11d617e90ecc82c4396731ebb04ddbd5c42b75b3398f568288c11d6167b0bf49689c3c3a09bb0add85f2c1056153b05039a3dc2e7a159915d66d4e6d496d539a6239d134c48de53985ff87ffc2bfe1dc705e38215c18ae1ef704fb82c7c2e3e0b5f053f859fc15fe0a67576c823a484e6163747ec87835ac721ef97c4082ffc3fbe098d59ec87afb6c7309890eb2758e6100acfd97c4082ffc3fbe098d4d1c7e8e62b96093b19c0a70e33473aa390fae9f0b354733e0b641ca08e5e473a2390ae58772c3e76afd90456688e74fb235c10456608e728721dcb0ae5824ed38730a23330b824242a5a63750b448244cb85a0be8ca1cc300411d6099b0bf482fa43e421dc1048497e942d1215590eb2720e618021ead046a90af4c57a1dcb047587e6c2ab6afd90bf4822b43b8217353abf825535fb33641160473f6617febed8c7ecc2ffdf7b2ddd90fef75f6617fe0a057eec85dbb4fb30cbb041582bac6415fbd984ca82384c41a83d975ecdc34535e21dcb0ae5b0f645b81b3d985ff82414140a09af36fb85dbb87b3e6f1060060f663eba4cf4feecc7a34a759bdd98ad094bc3bbb31e8d46ec6776619626f58f6ecc763d5bb398296b2cbd9a31bb308057c407d766132a711edaecc7ffc3e760cbb055d8772c10560a2b0ae587aec15d608fb1f0e833f4b44e16a12d7693d1c3c4e09a7040287a34c755c1d98fff8749d3052f6d8df6cc5a8411c2522b0fef7bb67ecd20b56d76cc2ffc131eb6d97b6ce8165ecd1b6d985ffa60a4131d96d98556832b4159a0c2d59acbed642b3e16b50ffc8242418d60a6b04b58772c2f961e2b0ad58266c1476087b0b3d82dec2bf61f2b040d854ec2c0ee3090f6e8288c3a2a152d11378ef7417c67ac50b098304c629216a10eb287df557e21fc30b3a85a643a5e08f50eb885c443b2216310fcc87d642d52cf590b498774c3f920ae8e7acc5ab417fe1ef305f98782c14961535063a876f43e3a160cfdacc242418d6ac990ee5a530416f65258e5acc308c2e9609cb37de6cd663df2160506828221410de1d2f357889c841886170d0ee594144d5da15a1043d82dec3a2a7cc50f6e8567c3d9e0a7d047e615663ec2383cfcacc2e44707a1e9f60ac87be49fe208bb0be58776c49721e1105cf8313c191acec0e0accfa745a720bab4f8c820ac3b360cbb6ff082ab39cb31f7104a98334cf469b65985e882bd3acb31ead051182ffc3ffea059057e877f43ffa0c6305318309c12ae1df7044f8237c12fe1eff0ad1877fc3ccedc69054982655e8b2cc59562c9c7c47f61ac598ffca48a398b354091b90a5c23e8b31e0d0ec6831342b7e15e50ffcb29a4f702343b22b087cfdb3429c290ed787d3c1a0a1d45161f87744157255550f0d68166e5960bff0fffbee642cca390105498201c2c0e0c570b8f859fc14ce1dcb0f15953b476d6096b106582423f7330bff0fffb1665ed320a85050b856dc2e3e0c090553b0e64d3326f590efc824bb87330c010f06821343b1a0c4d0af787fe49eda16412f0c8266c3b9615cb1a98829042e427280e2ccc30043ffe094d0f4b875dc103e1f9f043f85e9cf1ea1f3b0ee58572d9d321e0d0426876342bbe0cbf0af287fe47cc6343b2650878fb9d334cbd0f7c97263ed330bff0fffb38642c4e0927065385a9c174e086705338599c160edc6977a88265529321d8d464cb32655932090905e882f34155a1f3b0ee587b6c14ea091130546b267cda20a22e64cc5c35bc318c998fffbe4a42b4db499846a999e43a2194998fff8769c2bca090d6f0cb24643ff2ca6938f6b5c65113271fd0ad3622663ffe7b813d56856848ac2d9a10f8a87c9d3e32e56105a885f846afd9f198ad582eac3b96082b06358201c1976)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b058585c2c132615930ec982b4c2ba60a735b7887ea418f1e3a58e988310c181a1e0b048585a4c3d260c530aa996cbc7f01cda5aea99232d4af257e362d282425def20bcd045671696144689a51137854b42cf616130ee5823f43d763e1cc4d2c24ec2a761dcb0be582f2c14d609bb393c8f8752871fea5d6ec8243b7d4b08010fb88288da14a08810fc8831442ca215f105b38205c152e1d97052b823c5614a08e921399e1cc12ce1e8d0402ad4e42e2e73330b5a85a85514a37ab2465a95e415ce17e1048487a242d1208ad3c40830b412268f790b3a950743a2a1ff50eb18824c3c166c570b49878f43bca4892d452c281417ce1d150621998ab614badd904737429618021ead5ee282d24159216c904e485a1c3ece0bb705bb85ddc2dee0bf70ec0825b416da170d4e9279c963c2209090635829ac12d61dcb0be5878ac17d61f3b05bd87cac103616077184aec243b21e325851185cf4173226510ab17f496144609a3043e944733a4bb8250e9ba60a52a4a1d56c692c75142f3208b90418a1c232a4bb12505bd823ec3b960a2b063582aec5b821d8d04bb87fe594d29c291dd485cdb624b17430ffcb28943dba0cfd047e9e9741446087d053e822dc15b2e6250f9d8772c100e15630b9e959f42e6de62585118f98d385217370b9e8558c100e1dcb539c9b103544b15a13d767289611aa087b063d829ec3b9617cb0415831ac14b608db056d8201c12360cbb0faa85f845b821d8d04bb85a542bcaca691a1d882fc2cee0ab70682b5f13704b08d57ee285c142ec209e90475833ac15d61dcb0be5820ac18d60a5b046d82b6c12760807048d879ec19761f7b0faa85f842d2af9716be2c288c52821e910496822d4121208b70ab187df42d121e1104448758c147a1737045c83364156e0bf90622b0f16bebe83c5851482a63fb8bfe450eab6f71610021f71616285c043dc209e10ef082fc43e0e0c470fa385b1d458a08e93c399a62c3d1a08054b6282414140a08474f82b6a0575020b474f62823ec14560abb0e8a8d42c185a2b09045667b1619fa08fd051e82af4a9ce9881050882a44cf3d96c5b4d59754c91960b470b5ab8b146f565881656285d74faea538ce562c33f411fa0a3d055eacce43a2afeb8f162c5a8491e1a2c5d6ec8561b858bbe4556ec8563c2d1e153704478323c3c1e0ce7626287835298a1f0d776c65316d3329dd905fc8303b898b81450658aa3143df24f6d4eec879c4e689a8c5fea2aea05b0520b910b5687ab464d69545215e8fe2c3b1a1f0f0af2a8d143b961d2b0b3d8781c5a667b6b0ffba4d154e720a110f4485a24a23a1f7d1a82948b4147aa7e90f768303c2e3a0bf9473cb8d1410d99345846a97933c68b1629301a68d162b960c6b5f9482423fa8be5451935a55143b1ab5451f71833f479321dcb1b1a6d517b43290196c0c6551782b27098f2a2cd4c42b960bcb0fe58772c2f96082b04cd87cec2cf60b7b0a9d859ac6392090948a2c288c44de152d0fa289943028beed97f22c20159171be45840085ab411d29c850ba487d2411920cc90bb3856dc2aee1d770afb909cc2aae1e8d0402ad4e414eea4451f0e85d74dada15bb05dd820ac3c56166b0b159985c2fc217110f9bb9114120a0a05065b85adc3d8ad4451dd482cdba88b0cd906228d43bc88b7d752846691163d5a0a236d4082cdd370a5d5324659ed4c11faa185051e82af5560a72790ae582f2c3f96162b0ee585f2c10561e2b04cd859ec3af60a0705dd9a3dc99f20c6d0f9b859f419b21e130eb2821142e2259f50b8c66e16120a0a05065b85adc188aad85393c8572c3f96162b0ee5820ac3c560b7b050382eec19faa985047e6b617430a17e10b8887cec15761dcb05158572c18d608fb330b833f411fa1f37051e82af481cda985851e82af499f21f37066c87b142e323685062c686162fc217114d4282414140a0cb70b5b831143a2a0c430e98821e43f660873053985a4c3d261d932b8585fcc2e1616d12ee266a16baa67b535b9c9620411fa0a3d055e9664c3c6616930b99acce43b9615cb330b9dc2c3e6d9c858b86b5215b10a0a17060f933a5760a16d6ea42c25343d2e087f3c7a9232c3df21705705c87f5bb10b80850b4b85efc3cfe518b3c39909cc100ab5396042b6a04134279b2e042f2ce47c398085f1829e1cc84e6af054f82cf874d496cb38d782e5c143df2bdb9061bb54e4d7221dd6cb82d754c9196462b3da9adce5b60a08fcdd82c2015ab71db05f7bca21e4b102ccf8d582c24ec2a761dcb0be58266d66720bcb393c78c1618021e5104a885e5d4a0a15670b8285d845fc609710ad585eac3b960a2b0f5d85bac7c3a4d76d282c2015ed71c5058f5682ffc2ffe1fff708287db42b8e16ff0bbf8319c152608757aecb4ee42fbde105860082ffc2ffe1fff3965b581410821597062b8589c152608757aecaeee4162dd6058bffb181577720b7f46ec718162ffe1fff6102823dc2cbe1fa767dc859947202080705038772c105608eb0fe5856ed1971c20585ff87ffdb00a16651c8082a4c100e0a0704fb85d7c15fe0a670fef8772c1056cfd9047587f2c2b7683d919057601617fe1fff640285d7db0f1c8058fffb19e500f2e079500291dd5c00b0bb504d368016100216ad0f568288c3ffef5d9063b82f7c134eafb90ea4ad4e42dbec57924659754d4af20a4f7dbc82cbddef21675617c874c418de0811437c85a84dada72792c359ed4c11fa87b90ae582f2c2c560a3d055e8772c2f961e2b04758266c2cf6153b0ebd82eecd1ee4cf90636827b43c3a09cf0b3e821b42bd20cd90f0987e0c112a16a90eb2821142e228ef90b498314c3c660a990fa082ec4cde609250f2c63be612a6f3792cab911ccd0ba17510529987cd22c186f9ac408dead25f27b53047e97cb566720ceb0ee585f2c12761e7b7cb864be67c3a175d3eba96e3385f3d4f92c408deadd9f2175d3eba95633d9f37b53047eb33e766721dcb7d1c8adc41159d4f98b5685a84dada72792c35943ccf6a615cb05e5831d43b96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xceb057585a243c2217cb04158313c3cf61d9b065d831143acaf971539c87f143efa511d0f67828f43ac60cd961e27c4d67cc609090f088313c188aa1358511b05642d1208890f4487634173e15e51a1d8567c3d221ecf066ca28d43aca159b0be5879ec15f609077e928260c2ac61de30eb1828f587898a358511820942ac61d632fafa30d413d2157904b8876ac2f960afb04838260c3bc60a3d41e2630d62b920aa9054c875ac147a17cb0fbe822ed4e71843585bd85dec3ef608fb0ee585f2c10560a2b0635875ac15d60b9b04848f78c2d121e11401ac75941552157904f477f57a9aa1d8d062682e7c2bca9dd50e9782fe41a06b3d5067e823f5e3aa0a3d055e82fa42fd216a90ae4a2f543b320c4ec5eacb25d1cf26034d9eac2dec2ef61f7b0ee585f2c10560c6b0eb582bacbc2a17e8ceeaea7556baa0b7b0ee585aac11623de2daeac33f411faf1d505f4a67543b961f3b36208f2654e723ee2cceac2dac16b21f68d4eaecb5419fa9ed578eac23ac19d60aeb0ee585f2c10560c6b049d82cac3cf60cbb6a3c67b5617d217e904949d9fc8482f6d585a287745d5aa1d650acd8766c2f96082b048d82eac1572097904b87ab562af20a7904b882ae48d861daad96ac23542ef61f7b047d85f2c10560a2b059582bac17360be90bf4824a416220b451ef1855e43ac9d4d5e0acb1ce412123d31067e71357202a09d6c26ac308c12a6174b4b9cb2d6331ab1ef90b82b141413adc8d5b96582ffc3ffe08d5690aad855452a0a270b138249c2a4e0ca7055385a9c174e17a704338299c2cce1e670583bd764134eb295454aa2654b5daf65504ae833747c3a1ebb04dd856ed6bb21dcb0be5820ac2b5608eb04cd859ec16f61eab0b2d85b6c2a76166b066db1c4412121f550ec68cf5c3b4e15e558aa8569d228a343b04568bc6594d209890afc87594104a08a6d8aac30051caa1f31052085a557caa087d0496832d37cab0c012656833143aca15790ee0827a31cab3f7906007d95618021ead35bbb7e55c4aa0b7b0fbd8772c105616ab0f5d82eac15d61eed1b8582fa42fd21d693a1285f04b149e255867e823f510aa1dcb04758266c3e76167b05f49689c137615bb0be5820ac1536166b0503b8c256672614b7e92829f4d71a1d650484828942af233d6c42ac24ec3d76080738a5baa04b44e37ed067585f2d6bb21e7b347b77e563d5a0c6d6cca8772c3d76157b0403b9e544af6b5d951ca79e561802177b0fbd85f2c10560aab05d582bac17d217e90f9485ca414820ca105b8825c4633e255ad1cac288c11aa0cfd047e9c52dc6125a270e9e933e42cfa1d8d067582bac2c261e130be5820ac115a163b0ecdad8e41059d9958f56823ac16f617e90f0e833f3132b1ead05118572c17961fcb0b158772c2f96082b0f158266c3e76167b05bd854ec3af60a0705dd8f874988e8621067e823f499f268f70636859f42c261e130456875941312207ec54ac7ffdfc8a1e26d94ac7ffc3df21705645c8789b452b1ead051182ffd622a0aed057e877f417fa1ffd06318298c3f8e165704ab877dc113e08df04bf87bfc2cda15a30effa64551e2a0c3f047082b74109a098d049b856fc100adf150482828143b5e6df7047777c576e727b535c8a823542cf627a8c78aff914126e17050bb0876342b7e15e5768a8772c3a561e1b0f9d859ec16f62c090456a0c543b5e0bf965348d0ec3e7e08b53db590473062b2e53043882ae42d721689260a7b4562b96172b06358546d8a2a15f904778ce2c670266170ec87145794d2343b19c087cfb722b1dcb7d1cbc8e3322beee5049bbf914187e08e1056ebaf63622be5397aeca199413be1d47043b827bc3a2e083f0b4f82c5c2bbe15ef063b909cd202a15d6db0ac5ffc3ffe08ff067f8331c132e15970fbb823dc143e161f052f876fc177e1fa72139a4054106dd2158bff87ffc2cca3901595c8201c140e1dcb0415823ac3f9615bb6a0a8565c11ee8cb90fd37505617fe1fff0549857fc3b8e0857062b87bdc13ee0b1f0b8f82d7c14fe167f0533909cc2c6e90158402b5813c02b0c0105ff87ffc3c1afce54772adf941882098704fb85fdc2a4e0a9367726df9617fe1fff55f2877fc178e0c570b8f85d7c2cfe0a672139822342c6dabe5860087ab43ffe0a9378f282b942dca15470a8b87bbc18be0adf04c087a9d5bcaf8790f4f6b7971bca1f0d04eb637962e0a176160ac8242418d6096b0ee5878ac13361f3b05bd988f42c0e0cad719287df4116a3bdcf8f2dcb2c3ffea1e50f33bd765a7c1a1e58511b3b9418c60a6304abbbb94111a0936f772c5c142ec293a8e772e1995ecc98ee585ff85ffc3ffe1f7f067f8331c158e09970acb87ddc11ee0a1f0b0f8297c2cbe1dbf05df87e9c84e6083741728e4051e92bb050eef60b963e1acfb8fe72c5ffd76caace57edcbb3979e520a8ed672c7ffdb1ca0a9362728551c2a2e1eef062faa3943d4dc4e58fffab7643a4e1d8743b27639617fe1dff0bafabb6351cb0c010f56a1d9416ca0ae50b7287b943c8e1e170bdb82bbc10be155f066f82b7c13020b810f36875b41a1e982904ebbe5650ab21e9f2c50a5b630ecbadd90ec7a799376cb0c010f5682ffc2ffe1fff062082b242d921ec904c387d9c176e1777047b827dc2fee1e810ec08549c3a6e0a934332a60a418ee1d570fb0a259582b2090906358772c2b561f3b311e85dc4195ae7250b9a986c312cb16050686825ddbcca9f19564ca6bc412121dcb05e885aac74f9de65903e8fdf33ccba26556ec8339d298a088d05ab7d997ebb28079703c82c5c18ee427304468575b0ccb1f7106118265548ca0a850f4282614182e1db7040fa899484e6c2650f4682b5b44cbadd90b077099611d242733c3982b5c100ab5390ef7b3694140a0baf55e887ecc2d2609a104b9a70c348cb08010b56afa943eca0ce50fd68591c2c2e09170fdb85bbc2f3e1f9f058082eb5fd4a08e921399e1cceb1608050f46ad4e4133ecda50482828142a5e1faf71d2878c4138a0c490621858b54f72) (ReplayFast.packedGroup 6 0xa891f2987cb3c39b1dc10e886873794d24560e0e6c7634428d81cd85ff85ffc3ffe16ff0bbf821d418cdaecd8f568288c17fe17ff0fffba3342eda1f6d0476827742cc61e630f638571c172e1f97057b8247c12be1fbf0b7f827fc2efe0c6705498752479120b7b0ee58572c18d6f8cd0f47a60a4146e353167348ce043c1a084d25f987fe5d83217defc66d09cdebb20a377f2285f7bd19b17ff0fffbcd342acaf1c957a6833fc2b2e08f70b0f8597c177e1fa76fc6a5904e0aa16492cf06bd3617fe1fff0ea4a09a4144e0927065385a9c3d4e0ba705338599c3cce0b0745dcbd764134e1e8d0402baee3e69be0156186b7e35761a838d75c682a4d0a9aed4d05db87bbd5bb21e0ef6a6c7ffd6a9ae54d0a8bb65343d4db54d8fff87d9db29a1526f2a6eb76583b20ce76ca6615362eee0c5f56ec8323bb29b0c010f56b2135e49a0c41056485b243d921e810ec0a19955e1a084d0fb0aae343f4a1605452682425caea0c6b0535825ac3b9617cb0f1582fac3e760b7b0f958206c2c0e17997184a53057612ac990ec86293652fa4ff0f926c30043d5ab84d05b282b942dca17b705778217c2abe0cdf0687a15643d3e0b914fc687be42c0a0d050437874bd544abdd90f6787a442b3db84dc332ab76544ca94c50426abc33909bbb8d776ca60a41a1e86655786ba8844f020bbb0f15858ac8cf2f78cefc6ff6e565199f8d8bffaae35771af78d7edc820dbef1bbb0d41c6bae35ddb20a934c148343d0cca9b8d57866ee363a6e98290eab66e37b9928888f5c6f8e341801ab8d8600832c5651abb0d41c682a4dfb1ae38d8bc087e055bb21d86c1c6c2ffd8519fd8d860087ab417febe8d05b282b942dca1e170bdb82bbc10be155f0baf8337c13020b810f36875b41a1e383d0f4fa26343c72928cc4c6c74bc3bf2a88d60ac87634173e15e51f319ee05b3424560df46c30043d5ae5394332abc34109ac1594aa282424159216c90f6487a043b020c6b72bab9c943b969f19564c832ac17d61e1b458690b13651b17ff047bbb393251b0bff5d86a0a35851b09f76c7260a3618021ead504682d9415ca16e50f238785c2f6e0aef042f8557c19be098105c0879b43ada0d0f1c1e87a7dc11a1e115446c242418d61dcb0f9d821ed2db20c4d31c878237dc320c4ed046c30050cca8f0d57868213582b295450f40b95d35e1b0c7756ec82c3b1e1b870d0ee5831ac1212c1590426831dcf6d6fd44c386c2fac3c36eb0cdd86c7ab419da0aed76ec7ac370cca8b0d56ec9962b161b0c010f5682b243d9209c9063b821351a49c30d860087ab417fe17ff0fff823a591aa0b65057285b942dda1e470aa38785c2a2e17b7057787bbc10be0c5f0b2f8557c2ebe0cdf056f8260417021e6d0eb687a9c152698d5626a85d850ab21e9f6fea833759d6a880d0437857e47cc6f20d0494875143c2209090635829ac3b9617cb04758266c2ed609e90eb2855643ed1f20df2ba82d1582b21dd10ec682e7c2bca343b0acfae035181a1d650f48828943d12a40cc606c266c3b361dcb041585aac175658a4d206c288c1346092d2a1e822b3701b0c9b0b4d8772c105620cb04d5822c3101beb750f9282294194a1e250a92b2dd41a12c15905a2877443b1a0b9f0af287844189e17e10f4485c45fbea1dcb0f0d8266c3e760cfb106587594115a16310fe2859e4185a1ecf055cb39642d0616930eb1825cd65ea343b0acf7f7d61446172b06358306c1276080740fa8566c1736179b0be5828ac3c56091b0f3d8241c11f616bb0456be5c4185a092d045a87a442ac61f7d0f678758cecfe98f50ae4a3c0303eb0a230eb2820943f8a15630f67876443ac6b2f5045d832ec157617cb0415828ac12361e7b05d5823ec12e216796d5482ae42b9208032b76bddd365eba7390456830b5a9ea17cb0ed5833ac2ef609710fbe858c42af20a3d672c827a42d2615c92a32753d612361e7b0483a63d42b9209b96d5495bb47bc61f7ccc7ac5ab41846df75051e82a643c6615330b498264c1516174b5dba82e2c3d4655c32c4277dd63efa1de31ef18200c2c629775672c7ddd63efa0abd5dbaa5dd62d261e3304a582a6411861e3d362b6edd61846174b36b9a1353d6eb3e6362bab2dd7caea09290ea28dc8411d60beb0f0d8266c19f609e90eb28242414d20a790f35822e419720a2b041885a0c3bd6173d3efd795d611aa27bf0588715d63ee20a230684b0564168a1dd10ec682e7c2bca39ff1a1d87fc42b3e17e10f0887a242e221e91062787b3c19b21dc5413a82dec2ef608fb1ef18772c2f960a2b0b188201c12360b9b055d87594115a16790412830b411720ab90ab18572410061d637f5ab36d4bebe4930c13af51d43b961e1b04cd87cec41961d65539c859e43efa767f055c751d614460c1b0403b3ed42f961dab06758566c117609710eb2822b54e7216310abc82094185a1f7d04f48558c147a15c90eb1a86d4bebe1693054c82c959cb1cfb586118288c12361e7b0483bf4942ac61d632fafb16d43efa1de3539c8200c197616bb0415878ac1756179b04b8858c5b55215c966da82a643c7a6c577f5a85b0c3c5a930904a5736d618460b250b928270c129616930ba5b9ce59cb1c5b58611828f4ecfe8f010ae482a642e4aa1b50b4982a2c2e9660350f5187e0c3d7a84d4d0dac562cb76a55c3362b7fad62d5a6c57104985b0c3e2a756d04a573ad63a5e0bf96b5aa10d52969d6b58437bf2d582b21d8d05cf857941a06ca693bb08310c687616c30598827142b3e1e110627831142fc21e910f6783364cd2dfcb58484831ac14d61dcb0be5832ac2b561eab0458930f44ab60970ca5acf98d4e6a0a23459a878443b96090904cd828ec3e760a6b04b585f2c3c561f2b0b03a5cd43aca08250fe28558c3b22173d0fbe822d4195a3a79045687634159a0b9f0681977432e6b0a2310ed8ff6b4e6b08d50627831142fc28b350ee5874ac11d60b110b44b4cd3166b0c6b049d8201dfa69d335d09a8201c3b96156b04cda00d44195fd358bf0bc4d41212))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e66f92ec2ffc3ffed45d05138249c194e16a705d3bf17614ce16670583a04b338bb0bff0658b81752b9a1dff04fb85d7da8bb174369766517618020bff742e827e43bf2176f04d787cc42fa20a40f42ec5d0d60ba096557669d0448cd9b05de976831954e5aaeccf02ec2ffc3ffe0a2704938549c194e0aa70b5387a9c174e17a704338319c14ce16670f3382c1c1526cb9d0f7c831942e0aaecd2136919b4b722dc68e5cec7ffc2e86a5ad0ed3aa475d19a21130bec827643bb21ff90b9382c9d053ae69d51b68343418021ead051182355ad3a15cb05e587f2c2c561dcb0be5820ac3c5615ab0fcd8556c3e760b7b4b84875ec2cd60a0705dd875c5298209a3781085b04428e278105be859f418da179d048a85953ad3b1fff2704bd273cd3bfded353887ffd979a09a704848300418d6166b0ee5820ac2b56155b0add85dc44f0275610eaa82a84fa21829d8fffb5c75fbda8e6d0ee58572c14b61ebb5a4ebd277979a09a6da4ec30044f02b89d0bb8890ac2ba20cbb359782903713b0c010f568288c11aa1dab05d585ead3e3217cb0415828ac3cf60cbb0fbd85d6c155a0cad3ab08a4c42f9a0aa10f4a8584c18da0cbd05be75c77ca3a1dcb0ae587aec1a1a1ead051182355ea3a0b710ed582eac2f569f190be5820ac14561e7b065d87dec2eb60aad0656be734428e17cd0b0989e043aaa6f4705be7d4763ffe16a12704b1474134de51d8ad587cec8cb9c51d8fff9af75544a6f5d4f8c87c9c3ba21d70d48ec288c3ffe0ab52336826d4176a09a7064685795d4da21130e93b0fb5843aba1d2d768572c17961dcb0be5856ac13361f3b0a9d875c415120c8910a987cb3743b0b710ad5876ac2f5678cd0ee585f2c14561ebb059585bac7c3ad22d0bf4708761802fded500ea20743b9616ab049d87aec7c3aa41d0bb885eacbd9a0a2b0b7588ccb483b0c8951d682bac2dd6082b05158766c197617ab78e687593103b1fff0ad594f943e4e0bf965348d0eb403b1ead05118572c17961fcb0b158772c2f96082b0f15856ac11d6099b0f9d82dec15360a0705dd85dc47c3a0a89064482fa43e5a1d650489855e4144a15630f34875643dda1d3d0bbe70fb7cbdabded7ef6c5a858bd9bded8484831ac2cd61dcb0415856ac11d61fcb0add85dc47c3aa3acf2f6e8db4d4e25aece2f6c30043ffe17b10e90aabb4156a09b505da8269c191a15e575368844c3a4e5aed0ae582f2c3f961dcb0be5820ac3c36099b0f9d854ec2cd60a07048487ffdd5da15f905fc8229c3e4e0b450eb2ae4a4104a5b54f576f29a410a9aaedf46687764d86215cb0ee5a8f33a5db0bff4ae6857fc3b8e08570f7b82c7c16be0a7f0b3f82bfd4b5a1ebf6ed6b99b4174a21130aec87b643ff20b4f0617ad9b591da1f610fef83235f0629c28e476f0db546daff6d0ae587f2c3b96082b0ad587cec2cd6c710ffb6c300412120c6b05358772c2f9615ab0aad87cec3e561771065682d44d5d20c0105ff82a042fa21fc104d78340c3b224c7f0b9a82ecc3caa1e930fef855cd1799a36df9e682dc386db0c01051182ffd1cda1dcb0ae585cac2a36be6d05b8876ac175617ab4f8c85f2c10560a2b042d832ec2eb60aad06568a4c418260d0d3cc68764411420af9054085dbd02daaa250fef605b63d5a08d53bf86f9b61802ae6d4f8c85c843b21ae6d8600ad4a42ee18e6d8ad587cec4855b66d855a91dd4191aa1ccf336c2ffd5d9a0ab50ada91dd4191aaa6d04c7ba9b63ff2a1ccd536c30043d5a08e90bb0b1eb5e8da15cb0ee5856ac11d6099b0bb882dc4191215d10eb285c84bf4a155945567d1b618021ead4bd6856ac2f561dcb051585cac3d7616eb7036a21b417d217e91140bdeb310db1ead3e168307413d222811519781b618021ead4fd69f0b4183a09e906508912b3f5b0c010f5682fa42fd20ca17bd6c29043e52514d0ec865eb6180217715a9482dc38f5b0c010f569a9c412120c6b0ee5856ac11d6177105b8a8eb4f85a0c1d04f4832845d11a3ad860082fa42fd20ca10be082903bb5b0bff0b1badb64100a168d047482f65ac09b5ad85ff87ffc18ae95cd0b13696b617feeb2d4ae6857fc3b8e08570f7b82c7c16be0a7f057fafab42c6eb6d90402823a417b2c505576687a348ee9beadd456823a417b217612139856d48eead2ad3538830043d5af3cd36e285dc416e2170d063587f443b960a41047583285155b0be904f483074f859d2ad8f568288c179a0bd10bb8856ac3b560bab0ee585f2c10561edb049d8776c15f61d9b065d87cb42a5a09a304898759414ea0b455b2c85bd4123a1e82d456c2ffc131e1ff94056856ac17561dcb0415832ed4e5a4346c056c30055e5a35310bb882dc43fa26ae8d796c572c3f961dcb041587cec2cd60a074396a9cb68cda5b9123ba61cb617fef021239b82cfcb7221fdef596c2ffc3ffe0a2704938329c2d4e0ba704338299c2cce0b074096bd8b5b25a1d270ffcacf35d19a1dd97ee682c9c179af3cd353887ffd979a09a7270489e0570f26dc4ec96c5f647c3aaecd0add82eec12fa1d7d0415878aca69a166b0b1596bb4db89812d8fff8789d17720805047485f658a0aaecd0f46b8013ec5bbfcd0becabb34136a0bb57116856ac3b5617ab0ee585f2c145615cb059585bacb5da17e93c66b48b6180208d570e6788b618028c2d2d7685dc416e26dc50fe8831ac14821dcb065094fdb185b15cb05e587f2c18561dcb0be5820ac14561f9b0aed87cec16f6153b0b358276c12120a2305e682f443e5a17710a968584c14ea177d7e88ad9637f9b1fff0e9387fe5679ae8cd0eecbf734164e0bcd79e69a9c43ffecbcd04d3938242ee26dc50fba831ac3aaa1dcb0aad72f37f0628bcd8b86a70a3e79b37210ad56cf363ffe466d05da96e44134da3cd8e95856ad69321770fee6c2ab43e7608bb065d8772c2f96082b063582cac1756b49936e2657363fb20875576669736a4d646535766617363e1ac504fce6c54b4a83a093b0be68772c3e760aace4e6c5ffc8ca60ac6f8e6c288c2ee2) (ReplayFast.packedGroup 5 0x8e90b82a16f411fe0cc704cb87ddc143e0a5f0edfb1414106d85bd85ff919b498da91bd23baa57342bfe1ef7058f82d7c15fef15d0b1b646f63ffeecbd05138249c194e16a70b3382c1d8a0a1e26f75ec2ffc2ffe1fff765ebf2f42f220a2704938329c2d4e0ba70fd38299c2cce0b0758eeabf74136a0bb50f06a8af5025aecbd7e5e87635f179a2bdee5eacee5839aeed8fe5ec5ffd6b5a1596ee5ec5ffdc97a08f6f65ec5ffdd4ba0cfee65ec2ffd6db2eed904c787635d4da1ebef25ec2ffc3ffe09f74ae68549bf17b0bff0fff823a44226aecd055aa07348cda4c6d0596a82f413ee08750a93682f63ffe08d57f6eac8f59b72087504938329c154e16a70bd38269c3b4e15e54a9e85a84b5da156105388572c3f961dcb0415874ac17d61e1b04cd857ac140e48f10afc82fe4114e1f270a888288c168a1d655a4c820943f8a09290ab18286413720ae30bcc654f63ffefedd651ea44f42b96162b0ee5878ac11d60bbb1f0e8c47c2bf20bf9045397cb43e4d913d988f830043ffefedd0afc82fe4114e1f272f6687744168a09710f98829041652fa3d0bf4827a47c3a1579399687aebf47b0ceb057585f2c1056091b0ecda6aa3947b1fff7f6e95004ea99b23d85ff87ffc2bfe1ef7058f85c7c16be167f057f8299c3fbe17617c1e9729417fefedd0afc82fe42ede09af421eabd74be59843dff6e98cb3f07b1ead05ffbfb74b94a15f905fc85dbc135ec03d2f969f0b43fda0c1d7b6a827a3807bfedd047585bac3b960a2b0ae585eacbe89afdd85ff87ffdfdbae2dd0b328259472020a9357668201c180e0a070b03857fc3b8e08570f7b827dc163e171f05af829fc2cfe0aff0b7f8299c3b9617cb0415878ac8eea15b50ad5823ac3e561fcb0add825ad33ba35310b8685dc416e2945d04c7b81b4121199dd85ff858dd677208050f46823a58a09b1dd8fffbfb742aca1e650ea4abb3418cededcff6ec5ffd62ba165eef6ec2ffc3ffea6dd752e875242a924c6d05138249c194e16a77e2e69b762ffe1fff047f833fc198e09970fbb8287c14be1dbf0fd3b7e359f7209490474a3d73c5bb0bff0bff87ffdf6ba0b7f0bbf87dfc11fe0cff066382b1c132e15970fbb823dc143e161f052f8597c3b7e0bbf0fd39f9adbf1acfb95766823a4156a1db5049fb5d751eba176167ae857e417f2156f055797b34880253e504846bd766e4208eae7aec5c34ea998f5d8bff820dc100a85ccebaec5ffc3df217050502820ddfbb2156efdaee97356b5aea5d58aea85743df20c655766a073498da466d6aae82ffc3ffe0927065385a9c10ce0a670b3382ed4134eb55d0f13a76e56771b55d8658b8173aabb0bff4ae691dd42bfe1ef704fb82c7c2e3e0b5f057fbc5742c6e1705742e8263be2bbd7d95b6c6c57617fe1fff0bafa57343d4da15d85ff87ffd8cba0a2704938549c194e0aa70b5382e9c2f4e086706338299c2cce0b0765cea04b38cbb0bff4ae6827dc2e3e16ff4e2ebc973d4bb0bff0fff877fd2b9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb274fde8269b48fb0bff57de823643cca096510899f9adc5ba08e94c14a57342bb215ff0f7b82c7c16be0a7f057f858dc169e084d0fefa7ef63ff278bd45e66bef617fedcbd576682ad5039ac9cd775e87be414ca1665716e87835bb7adf8d59dcbbb648cda4c6d0ec6821343faa214723baa57342bfe1ef7058f82d7c15feccbceedec5ffdd97a) (ReplayFast.packedGroup 1 0x2ffc3ffeafbd046c8799412ca21133f35b8b7411d29829523e8249c194e16a705d38219c14ce16670f1387764109a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 104, 121, 141, 143, 155, 158, 193, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 5 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 104 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h5, h65, h77, h87, h104, h121, h141, h143, h155, h158, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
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
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b52 : assign p 52 = false := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact Packed313Bank.L1Data.block (assign p) result b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)
