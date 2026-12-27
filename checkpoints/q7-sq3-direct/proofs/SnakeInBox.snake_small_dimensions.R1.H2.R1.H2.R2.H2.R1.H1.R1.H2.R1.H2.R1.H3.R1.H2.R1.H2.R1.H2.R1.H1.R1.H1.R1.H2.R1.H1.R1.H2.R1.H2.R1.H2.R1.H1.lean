import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 31337759301641) (.fork (leaf 48932092846101) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 34637770743847))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783081) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987412517) (.fork (leaf 64325255864341) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508519)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 65424633258023)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750395977)) (.fork (leaf 132505178579089) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762026649))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 144474900589715786290544798) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 70925010329693)) (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292913) (leaf 4309297))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4473223) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4407711) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4506021)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080734260) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (leaf 117659019165736)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37984780302))) (.fork (leaf 38521847846) (.fork (leaf 39058980934) (leaf 39193231434)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39864483934)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128759)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5636775) (leaf 5718705)) (.fork (leaf 47653020231) (.fork (leaf 48458424905) (leaf 5997267)))) (.fork (.fork (leaf 49935000141) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ffb3ea5162e04004297229790b508ffe27d4b40b8a8ca840c04a30251c09480719071b039bc0e72076c076d03b9c0ee80776077701de51dec0ef704071523114de051003b222768350f24f214bccfa96a3e81d91177c548104ed814b91ffecfa9432accb38297214e425c297ce131f052e452f23ffd9f52865504ed132cd0a5c8fff67d4a24e8093c12e1466f2337d0cb80cbb03b9219a40d4806a2059b0154015ec4a020800852e452f216a11ffc0fff67d4b40b8a8528a8702a2015141c8e0725074301d101dbe0f5e03d803e181f0e07c607c701f251f2c0f9702028203c0b580b5e2a1f83c1913b41a8724d6a127847ae978725b7052e47ffb3ea50a200bbe02bc014b91ffecfa9432a815690d2a8d2e4697a32d819760cbe0337035f81aac0d7b0970c8cd8477214b914bc862c47ff03ffd9f528655299f212000a240a26028a014540e400722073f81d041db607b507b703dbc0f748f7703de023d811f40630055714ee5098a051005df14ef9094409db2806214e4350e53cf69f7af1dd0cb48cbf465b019800d2a0d7706af81899a7e6854a02ad215407b3c16a19f5285b5430c8f678200214b91ffecfa9432a87fd0a7b853e4026528afc3e587e020a5c8fff67d4a19540cfc9af6433001a60ccbc14b90b508fff67d4a195430968d2f434c232f80cc00d7b033f06fe8627540b80f64857a093d8a171a2680f1a60ec232ec0cc80d06035a14f0110f484303a5705a847ff3ce9829723ffd0eb4a839024f3d018297229791ffecfa9432a81e0513b453af03ad2127a69ec14b91ffecfa9432a940b811b4500c424e029bc0a7248bb26d981ec91ece8b3602a814d35a7228cb602ed019980cf00681068b01a540d520d6e06bb82ae9a6ba2d1e0800852e47ffb3ea50caa502e059b01540a69a8cb60333019e00d020d16034a81aa41adc0d7705a3b4da815748ab6521821588152c0ace02b30356d1abe84d5032e019801e34869e065f8f3f815ce881a42220795a7d4b4d7548608d5b46af21970197c066903520351815ec0585699f85848200214b90b508fff67d4a19540ab48c4e42e281060159c0566060f222bc09aa095e13d7052e47ffb3ea50caa502e033401a801a8e0d5a057b090c00b0a85846337a30da405c14b91ffc4fa9699201fa41cbe0730074f03dd80fbc0fbe03f214cbd14de0510a1f7052e47ff03ffd9f5286552898a4b850ce286600361113503ec414b914bc85a8431623ffd9f528c46032a940b89fb452ea42d8017a00bd205ea05eb02f5c0c6c0e5a039701d301d360eef03dc01f9816ac0c5e244f02ab80fa2d2ee075fa276c9176057a025108b181e1e927b245901440177c285c689a03c99a5e48cb6033706a1c25c323160a5c8fff67d4a195645c414b91ffe849e0d43c8c58297216a10c588fff67d4a1954a5248c07031a01cc41ccc075003a901df01ef40fce05ab816b8155c52c603b1212780a2219f846bba35e90d7c8cb6065d819800cb4066e06ab0336c79de05789fbd052e452f23ffd9f528655294e067e135ec0d77435e235ed196c065c065f019680cdc0d27069784b84a2020fa644ed814b914bccfa9681714a79098a0bbe1e3b812880af4127b0d438a1711576d13402a623c9d09d27cb2a05c48bb0f15052e452f33ea5a05c0510050d028780f148f5a63ce07a48477214b914bc862c67d4b40b8a46c8b1e058f816440e540e5703a483a581dd407b603ee01f80155c524003af349d90a200a1a050f01e191eacc79c0f410a5e44ed814b914bc8fff67d4a1954a05c5255426294968a20205a547cfa1aa51aac857a065b032ec0944127b032d0356819f40d7a142e2f1dca2693f820a5c8fff67d4a19540a7336c20a5c8fff67d4a1954a05c0786645d936c81f3e8b474354a3559196c0cbb032d034ec1ab40d2e1218062d5977c1f560a5c8fff67d4a1954093c05a54354a32d80cb41a878377520c2908148a81d6c0ec603b0038bc0e6c075628481440425a143f20a5c8a5e67d4b48510e42074007bd9487914de051003c12276a6d4414b91ffecfa9432a944c525c28671433001b0889a81ed2a40e873203a89424286f423bd121e0e6729038718829723ffd9f52849e0288d1318200a14b914bc8fff67d4a31180caa08da28f4229bc0a204da928faa104810cc0e2e071d2276a6d7540b8a3d451ef438b0396c9b0e393aa05c50de444d83a689fd839da0e340738a1bb052e47ffb44c50938093a049d814d40a7251dc438d038dc0e714242a3b051cc444d81c5a848423b910cc0e2e0240a19c50cc006c20394a14b91ffecfa9432ac4d48200223b914bc8fff681714600a1208434021b0396c100c040605570276ca314072868dc81c719177466a098a052e47ffb3ea5188c065528171466d0ac2057a120312ad924f61a87059b01540a306cda42628234ed0d3c8c4e465b019701a4c0d4e035484b6d1afe24960a990fff4727215e4a2c0052e47ffb3ea50caa5183469da1a79196c065c06c301a841ab60d7f8a0d4fa9521826a1c1ab6865c034f01ca11ffe8b3602a80ae78200223b914bccfa9681701138113c089f022803a68155c09db28b6b22ec0e8c8e8f68b23458d87e690c29f52d02e073b22ef8a2cc857a093dd15383a323a3da2c00fff459b015402c2c14b91ffecfa9432a8351d0d488cb6032e035dc1b0c0d5b06bf9148c313540b8350e2358142e344d00e78cd5b0747a14b90c588c5a47ffb3ea50caa4ff6059b015401cf4858552228351d0d488640465b01970192e06a906bb835fc18dea3ab168f4fa94623140ba620414b914bc8ffe07ffb3ea50caa50012891221980e2c0721072b0396c1cbe89db99e90ffe287a944691c6e076e077581de9a1bd43eaa22a052e47ffb3ea50cab33a218b4cfda2888231f81cbd4022a1485101288581e08a14c1e1211de852e452f23ffd9f528c46032a82768a1fa890f9b5d052e47ffb3ea50cab30769b514032a13e3aea78c740321ffc0e3703b703baca1d01dea0a5c8c5a47ff03ffd9f528655031e031e818f60e67075301fa925a133d214bc8fff67d4a1d59163409db029723ffd9f5286559a3550d3439d01de00a5c8a5e47ffb3ea50caa09db2677a162877343169a13050c9431e0e9840a5c8fff67d4a1954a09d33be0a5c8fff67d4a1954a16ed0c227dd87d287ffb3ea50ac20b1702bd014b91ffecfa9462301954a05d302a0a5c8a5e47ffb3ea50caa502e2853142a0a15a89daa005052e47ffb3ea50caa0b1799df0fff621e4fa9852f2276e84fc14b91ffecfa9432a82c5e69f414b91ffecfa9462301954162e057a9b4d0a5e44ed814b91ffecfa9432a934f50b141d22080288ef4297229791ffe849c024f014d414de05390970a19b919bc8cdf4338a32d80cb80cbb0330019e019ee069506c301a90197406a2035701b0815ec505b44138114408a4074e0753039b913b64f39029723ffd9f5286552817039dd11cc8daf436401c00484a4afa074731629907f1416a0a8852e47ffb3ea50caa0b17226a0faf829723ffd9f5286552826b40e03ed416283ed53ce40a5c8fff67d4a31180caa502e1e31940f81d5c8756245d83ae9954e45468b0b052e47ffb3ea50caa503747732162a26a53ea52538052e47ffb3ea50caa502e22aa015e221d414b91ffc0fff67d4a1954150c0724039303a1c1dbc0f5f03d881f100f8a0f8f03e401f290f9850144537907690ce28660036102c5c89a81f0a14bc89db029723ffd9f5286552683216283e1414b91ffecfa9432acd3d8297229791ffecfa9432a8276e69ed15503c24100111dc889e022813fb8350e0e8f429723ffd9f5286555e61052e47ffb3ea50caa48ca44ab01af12fbd2aae1ffe8b179f530a5e47ffb3ea513b40b17029723ffd9f5286552568b22ec2ff81d1a0f2284e9517b052e47ffb3ea50caa668e0a5c8c5a42c7031fc1cac072c03a503a5c0ee80eeb03da83e1c0f8a0fba07dd81f840fc44fbd453784b850ce286600361014b91ffecfa9432a82c5c89a81f5a14bc89db9f75483f9035052e47ffb3ea5188c0655058b93ebd95c68aee02bc936983e8414b91ffecfa9432a83c390a2134fa0a5c8ffe07ffb3dbd11b4049e240611ba490004d9422cc03ff89f14cf9503f483a780f9207de03f213ddc7ffd335c9f22873803be41d4a6da9206c8b6241b3052f2276c5313364e1ffc4f8627c0333dc74fc1ce01dbe0eea077781df0716106fe1ffc0fff66da93dd80fd20e9e03e481f780fc8058c837f41b3266b9206c8b64484022ca81f3a6cac29791ffc4f5c443301c580e3407210392039581cb60e5f4399038bd0e68865920f302c6c78c64df484990ffe279a81fa40fd40730074f03a7c0ef2077a03dd03dd80f9207ca03ef03ef80fc807e507eb21d85163646014297229bc0a7212e143372337d196c0cbb033c033dc0d2a0cba035713cd91ffec1e845a34dbd8af8969d8297229791ffe8aae275481ef80fd80fc707e303f5c1d4e0fcf03f403e6c1efc07ce03aa01df80e6a0efb0763b3bfd194c054002a093c0912740a6f029c84b854442866e466f2337d15dc057a065b01970197607d4433c033dc0d2a06a9033481a90197406a2035703ed99b7b3b9a9b2acec142bd2221852f33b941e2e89da265aa14b91ffe893a053b04b850cdc8cde466fb2374196c065c065d81f51712c06950354819a40d4806a207db22bda6df414b914bc8fff42628276c09444ece449d024ec14de05390970b36950cdc8cdf45a3032d819760678067b81a54197406ae9b7b052e675b13b110a7043ff6760a15e888384cd542c443f2a1f293b059d7c834a1ffe87d45c8f46f482bd13aec98801e5283b08cbb066f835580d80ed920a5c8a5e42d4a316909d204e803ca33aa91e6c857a106928b1a454d18c03ea429790cb24dee2749a25180e700edb03b703b7c1dd40eef03bc01df01df40756458d84b4085be437845e701d9583e30fae0a5c85a9462d23ffd8366849c049d024ec14ec0a6f029c939f89cc485bc06078182018f60e67075303b191636ec060b528c5a45bb017a018fc0e9a03a703bb81ede0f8e03ee03f380ec0a3ba4970a2bb80cdc8cdf465b032ec0cf00cf7034a832e80d5c4dbd03c422f3945fc23bd14bc8c5a672c21458145c074203d883ad913b702c69c824e4a2729139201d7e075a9c714e4d271c21cb81f1e3d0f1d7f072207af8f43c3ad41d041d3738e29c884e38474d83e3e72141d041ebe4df4517f0a5e444d838b81d0e07365e8782c6c13b64df486f10a5e671322a180e8a075c60ed22c6c13b6066e466fb0de1196c0cbb05e7033dc197406ae20f28f07a7093385d16360a5e44ed90de1512087004364036bc9c3242602138bd0f8200add98477c1d881d6e075503af103066d2c3ffd78c64df503b1039b80e300eb703af03ab925c28bce142e019b919bc8cdf61bc23ae9196c065c065d816200af045a9434a81aa40cd206a4035102bda15a537bd2bce289045e702c6c1c744daa16370de20a5c8a5e47ffa16380e58074a074b81dd01dd607b507c381f141f740fbb03f081f888b2c8ebe4d43824e814ec0a6f029c84b850cdc8cde466fa276c196c065c065d819e019ee06950354819a40d480cba035101ab815ec4dbd078722f386ec8857a03e8316a50b130ad2080085a85e3b90760386641d602652e1604cb43ff887ec1f96917710061ffec8bb819f1a87213c8fff871b01c941ccc0e4f42bd4d8b82b0c89287ffa15e26c9415866c2d0ba8477416a10b528d77435e232d80cb80d3b06ad01a08956a060145f781758219ca87033154cb51e2f071a878d1a879a3f0ffe072301d080edc07b103dc92bac7bb41005104c0e5e26b50e4f852f322f038e410019afe840c071b01ce40ee932ce080085a866b6a2a18150e0544039281d109ae20fff42bc0de200ab485da95d5052e428803c19350f28629ad4872603e2cd3d8297335510a204d6166b121cb01d2e1a8795331a8797f50e3a073b86add1e1c0fff42bc4bc1871324ad40e228e2743640366c0da4dda211de8c5a66a021648164e072c074b814b914bccd410787333a41d7c84a226a181e4909d32ff208821a6370994c521fff4d3e2604cd1aa6160fff829723ff89a34872003a081db01db60f5f07b781ee90f78480c4623134749a3c8561245d92ad991400781428806a1c0a5c8a5e4d57a13a41e34cd1f03ad2128a621c236a3b0520683d942bb80af447400f6505a947ff134190b740b7605bb8396c0e9c0eee03f2b0fd9188c4d0a4577015e88e801f4a9a1045860fa50fff42b0cc0a8200a3ff899e88827020a01c580e720e9f4753133d899ee8c46267c26a1e5ebd2068747506cc3aa42bb80af52bee080088ee6677a10d0086d0df61ffc4cdd03f501de40ef44ce899c31a8791d90ffe03ec23ffd0af037eb1bc40a34662cc3ff81facc60120df876182d4b32cc90004cd7266aa2dee368416a516f50fd2998041b3265a83c5d14bc8fff4557115880fa8857a255b333090944127b262001e518386bc7742bc28d18763a6a1e3b041df99694bb4605e703b9986f08b1b03ab26a1c83769ac16c654ae3645db8968200214b90b508c46263ca2518128e04a4025303b781dee0404040702d6816be4c9b428881440143c0a1a03aaa1d910ed2c6821dad0fff42bc1105c6f103cd425aea17680ee48fff459b0d8c90aa0455018cc02d391976055a4354a1aa9199e066a067d01a300d1c06940352832d80cb8054c469d81ad41afc0ce602b0c7a88200a16a5984a4c5f44a70253c1df44b4a663683ffd0af04c0e9647052e452f21444143c099743ab23b990ed486e44251022ec0d9806da260b08e6a62ba6a1c6fd628d103e12d89493f0a43098350fff6623b314490340fa702bc4ae3a627c8bba615862687ffa15e06f1049f85bf58a34448604c1a0fb50fff6613a15849861302a0bec4c4045fdb84d822086a480b5285f6261c218050a9c05d633150441044d21b491b4c86c80365037b80df322d20a5c8fff478b214400af12b1e1aee8cb603500351ce70530747c7e1e1215dc057a23a012c8c1f4e07c025718f5b83c243ffd0ac205798e810400660aa154008492ee6117e0fff42bc0f350166c05501b1922bda5d5c3ffd0af037eb12184b8c82bc4bfa8200a23bd1ffc04120413021b810de090f0244039780e608e6725f90e3a82972144220d4100511decbee4437021bc1cbc3a6725f8a8ffde79414b91c748510958f4bd75d3512fa893fe1d8208008a5e47ffa1288401285da07d7aff356c4a363f465d8f35051a20b3602a801a9415ec055a60de85858200a23bd0a5c8a5e65d2a14440a200a1e050d12ea5978284510229039dd1cf68e7e44ed091091b5ec746436401c01212cf18c95c64bb887ff040047ffa2cd80aa0493d20de055a852f23ffd11763cd4057b11070094408e6445f81e157f9a8b3602a8032ec0d4a161614bc8e6e0c942276a50c52e6d14bc89db2591217686fd648cc062721899972a1d2214bc89db259132b8c0bb428d197270fff459b46779e5f8de20882e0c4e431321e15922016a2080288ef4297229790b52894e04a7812a009520e37039d12d2993fe075644cba1b891b8e86e443640365c0d980db706ef01c441b4e06f4036d04ad02048057a022624ed44920048a476721264126c04481187ae8000a848768476ba1464139e2485045d876a8200a16a5957e4b2244a302538129e04a9071b81ce00e74076e076f83ba81dd6081f2591b2d290af52d2687d61d960a5c8c5a44cd21b891b8e86c806cb8367c1b6e0dde03888369c1c2c102406032180986a805f605f503b390c808c9702fe019480ed089cf0cce01131225e0449450b0249c1dae94110292029dd364836f31a3f47400ee34b15454303a1c1dbc07c402d42dfac6f1044171218031390c4cc9100f8504014477b2c2510dc086f0487812201c5c4aa042bd0938547fe6f5e080288ef6578a226c08a204520243024380e720744074b127fc1cdccafa23a00e8e82bd0910d1b5e86d943640365c0e000711070b1798a57521d001db407b003db12b1c95321e0a95c4858e03a501dd01f0e4ae325638f0e8262ca18a56812b79959884c59583040042d432b4495a489470252012981cde0404040702d7c956d23de956d2b2a098b2b1a1dce0f86255b11d007cfc3c19956d10369584474003c2323a1e5fc100193768816255911d003a343a181f0d28620800840a043301c580e3407210392039589552c8b914bd0bdb02fb06d9071dc3ff81136074003a503a681d3c87519177052e450f176e820021026550c3ffd1634058a0bbd05ed91d7f208e8e80393a10cc0e36039101c941cae072e25438e4f8477a14b918b48fff650c21458145c0a2f076d01ec00f700f7a0242031dc90808655254303d99907f1d021ffeca8342c507b4852f215e894a88d8f4364a36690d9006ca06cd836bc0dc4070906d701c201c0e2425252e127fc1d6c9b9142672266d0a824a6442d4b1398096808bb02df223996fae11b20b528f3a652f03d3d0980098794af446c246648d382972287814340f3a62730f4f82df22fe817ce180293fe0eb66516029790944191325250dfac882e24309473040142972287814340f3a47a7adcf96d340dc746cb8369c0898889a443f0105510ae0856141f05a84627218990c144a2d02daa18301e74b73e445d83719282627ea0c321ed208028a5e5212a17940e0086c80369036bc1b7e06e202510113111348441043f0105510ae085604cba5854473423bd0a5c8c5a47ffb26ed0b240b2703ba03e1c1f7407e10242916590caa49bd24ff2909593ec87004703a1b201b3606f806cd015ea4ec527f0297414b993f6851191d90ebe64fb215ea4facdfac4861235a8de01f4214bc85a964ee2363d0d928d9a4dc8a1b200d940d9b02a081b480dc406f803680381c099c899b64ef816f96fae04c228ab05a945f3817302b6527291b8c86ca037c810010802b7eb14688de20486048d65f5881055108c081a420c015690aa01f5a14bc84ce44cdadfac882e243002510644c6e7c1bbd03d0a3d5d91908ff61ffe858a0fad040042d432531150e054402a2816d00f8c0f9602028203c0b580b5e2400b268111b4052e47ffa31180caa0b1724d2122ec7bfc158425b68cb62483b6f2829723ffd817c0eb7645d83dfd79c0b7880623019540a22055a4a3d217680d5286aa4356232d80cb80660033701a201a760d7e0663819e41a2e0d3606b381a480a5cc970481221c451c4cc94403640365c1e5c86e206cb01c08710e13c5079da1e390a342aa7491108ee4297218b11ffc0fff571b213487a00095e0cce0f3f891e80f2e479db254092ac0a7764ac24ded167605f243210120508ac13e215cc89ba15cf052e47ff028dc146c05f2021e056a829725f2d0a4809de683b493c42c4125188b5048dc4623298987ffb22562d841c451c4c86c806cb81b881b2c07028397443d0801052e42d4218b11ffec8bb249822d9c18ce45b147d3231180cab19ca0a5c8a5e47ffb2314920a88da0251124890caa41b303ea2f3506f1046101f6d48eb429723118921847401bf58de20882e2430248a2287814340f3e628e07a982d4231390c4c8f9e42a806d3c0ab485c587df04004202020380ee0947a61bd810ca3ebc10010a5c85a847ffb2371188c06552477a251c094804a602020203816be07705729064623de412c4099c9a0e037121b222b451d001d74a8d1837748e88377480020d991b043ea4196919748cbf465b032ec0cc006a906bb81b001abe2430919b322350b9480020d983f5c53120ec75fc7373a9bf58a3446f10e0a647faa4231218260700d5c8cbb5197437c189d0d7750c48d7a831330fc4627414b9143c0a1a1e6f052e42d4218b11ffe85ea05eb116c10caa0b1760db09da052f2c88c6ee4a1720d020d6e06bb87e90da0417d808826ad60a5c8a5e42d4a316909d204e8079321e69798e85f602208903117ee05fc0cc521720136e852146bb37765c46441587ffb225d84e88cde432e01a7815de7c521ffec89442c50fae87d7318887ffc14b91ffc484e446d014440a18050e050f92000901848854775116c83ef43ff890ee0fd647bf01df81d4e0fd7039a03e6c0fd0075407e381fb08b2b163a1ffc0fff643601fa41cbe0e9e03e491649162c057922b03c658200a29790b528c5a60d9a2538129e04a903b703bac0ef00efa076ba1da90eca89da05e7013310dc48dc6436401b281bbc071106ed921400c808a56514f0a5e451fa3bba40cb0b7c1ffc483e2418a14480e420740076d01ec00f6c0f7647bd120fc83663dfa90663ffe1ffc0fff4433038b81c6c072203928395c0e608e6621faa31180b15156e1ffc482403f481fa81d3c0e9f03dd01f781f7c07e503b0b1809188d2062253920762efa17800bd98e2000eb407628b5f0fff60d9b91ea0d98ea78bfe47408bfe480987ff01fa41cbe0730074f81de40ef407ba07bb01f240f940fbe8b0f0ffe8dd90400421204668297320190a211ff21ffc480023a023b7c0f92c1b31f370ffe04a301de583663bee0a5c8a5e47ff02878143447e823a0225181c6c0739076d03b780ee80eee03bca3bdc0eaa876443b4b1f6476b429791ffc0a86039281d101dbe07b007c383e380f928f97075ba3c190f508f3b44ed04bca28e410010b508ffe06ab232ec19f40d2e06bd0f3948e80894604a381290094c0719071b01ce41db40ede03ba03bb80ef28ef6077b81010101c0b5f03b9261f588ea45501fe6a1aa50d548cbb065b01970199e066a034601a380d4406a50337034ec0d6a0ce602972297915ec476603aab1e6d0a200a1e050d01d910ed28ed644ed4682852f24b408ef607644219012888f200769634108211186c3b5a0a5cc77a23c3214d00a34384b03b3249ec717c85da313908ee431623ffd13d684f64457a305c08f00c6f423302cdcc3f42efa3ba414b90c588c360312a281d182f02ca11dc852e47ff03ffd0c4c898f4617830d809d005fa059b015400b0a937415d7052e452f223680a22475f44ed810c5b73c23b90a5c8a5e431623ffd0ec889da1b73a8211166c05500617830d80b0a8c6f476b2118811b605950240a28ec516c09eb03b3316043b4c36bd0db486c8036601c000dc9113e080088ee639ba102011fe071a039890f198cba1ca20a5cc6f0637e11bf50a200bbe2396a39fc1eee46351ecf04004297216a10c588fff638021810181c063403a802d5c0b5c19f84d7b035dd0d788d7a46bda1af9196c065c065d832f80cc0065a0667019e41a2e0d5606978336c78ee0b4f4cf182aed15748596054b02069115e0429106da13250a6804e93a4743cc43a4918e8e99d1bd237cc3b6c1dd4077c87770ffe03f483a780f7407de879545b222d8906cc0f7d158a1ffc46a5237491b951db607ba60d987be8200a3ff8082443f50e610a5e47ff11b3d0e70076e077503bac0ef0077a43be03be80efc87655da30a6cc179c09da21bc22c6c0eacbcef6d1941b30f9d0ffe236081fa40fd40e9e074f83dd80fbc0fbe03f283f595366460120dd8761a2d9106cc8b620ea722d62a6cc88ea3fcd4c3ea61cc197606a9435521a880d4a0cb6032e019b81a760d3620bf2100111dc85a8431623ffd166c05508bc504004477229791ffc0c4623392226c089c089e0228023ec08fc0e2e039c01d001d0e074a074d03a790ea00751073b227681d1e852e4c3990e9830f62430233ab19ed143c0a1a073d21cf914bcc51c62812150414f60a7e0c1d242587ffb0e31189cc6621c51a5ab05a7414b90e6c8511818f463d62ed9193232ec16a1306405b54c25a34bd197c0d7b0627218990c180c3603ce314707a7416a10c32058102daa15282ad416a11ffe8b3602a802d390d528d56465b032ec0d400d4706ad034b84860055a42a502bd9c524100111dc862c458f016443a66a9904354a1aa9196c065c032d034d850b4c0cb79c307d907b381f562c541aa5196c065a06ad0f1dcc5ac3ffd166c0b4e4354b09d9424c14b90b50862c47ff03ffd8b9c462142f502f580fc88fae62d8219540b140aef60d9052e47ffb18210caa460c60d9916c41f6c93af62ee8e2581afc86c0465b032ec0d2a06a207ffa2cd80aa00af67ea50ffe03f481fa80fcb180a1ffc460003f481fa80fca455407eb22c6e1fc4100111dc85a8431623ffd8bb845b120d983ed9712c45dd1b19261f553661873223a91588197606a9435521a880d4a0cb6032e019b81a760d36059b0154082fc8af602c22161508483fcc103505891fff455442d4218b11ffe8605030301f652ff8058a059b02d390d528cb606a3a0848477214b90c588ffe07ffa2c78163e059107db81f7911ee0c5f03eab16c90b140c46032a816950d54865c0663834d81ace0fff45778e2a10878c0cb535941b31f8d41b31faf41b31f9f052e47ffa19562c55166c1ffc07d843eb45a6946324da9212cf18c0f680faf07db229790cb2078545e701f6886f08b1b1d77052e47ffa127a2c943bac1f7cc1b31f8f0a5e60d98276878bc3ff81dcc07d860d98fb687ffaa6240af2283d6c0d0c4622ad81ca62c2d1551c4a515e62ae41f081dcc07d622bcc576852f315d10962051e1212b15a40e009788132f0fff42bc9158223741ed08ac23aee89cc86e246e321b200d940d8f06db8376c710e199c22b42bf48260105a852f212c40a3c3cfe0d13a2facd2a413161f0c1d222aa414b91ffe849e14d9bcefa2aa0760877301f08285487d603a4051300f68453147d7a3ffd0b15152a0cc48cc6465b032ec0cdc12e16c650fff42bc911d48a72852e429a829bc25c2866e466fa32d819760d7706c301ab88a4624300c4d052e5b19261f5305444ce465d81aa914cf142a0a5c8fff626f229bc14ce0510050f028680af20b170c150f18c8a44450f89bf447c0b514510628781f6825e40f3f43d5222ec8a3224258a0508ef452f231690e008702624821b201b2e061432070785623a8d8c930fa8cbb035521a880d4a065c06c382bd80b509907223da0848200a23bd14bc98f92227a57180dc48dc646e3a1b200d940d9706c7836dc1bac071106ed81bd0710e12b4045d8239908d408d6024521055147c0967713b040144cda133989c0898604b390029e2f05a987ff07d887ffa2c5c1ffe8579223f0f18c8992c475226724b850cdc8cdf465b032ec1aee06ae8999182a0c8c090c00c4cb8a3189d04014477a29791ffc07d843ed01e15094444b00c150646028f4a4300354a1899189c8cb6030b01828562e0d7e079fb0f381176449d0f5504014477a4b850cdc8cdf6236032d8197607aa46bb81ab8486024530313231391e7e86160305022ec892024252227b11810dc48dc64235023580d9006ca06c7836dc1bb71206080288ef438021c091c0e86c806cb8366c1b5e0dda06dd0366811cc846a046b01229082a89673239052e621f4134830c816d50c588c2f1c51831bd0bdd054e1afc86c2465b019800d5206710970987d87ffa15e6226419b919be8671465b032ec0cc00d77035701b0848600c4e61e706268200a23bd14bc98f90ae302399116c045c2227a1b890d900d8f06db810550914898602951b0082d4a4bd178b8133a889012e11bf3a60a9218416a10cdc8cdf465b032ec0d2a0cba03570612c4860b18e0a7309a6108f0326162e05787c4704004297216a11ffe893b053784b850cdc8cdf4338a32d819760660069301a541a9c06a906bb832e80d5c06c2121801899189cb829524b016d5174c055a420c054c86d7a84a836cd076184d00cbb78670d775bc30d7a9bb3a6c2420e887004703a1b201b3606d24833040042d423ffd150e054407c301f181f368f7f45df02c5c30b8156a1ffe8aef0f65052e61fd81e01143c3c5e0a5c8510050d87a687ff1074c7eb506cc3f4506cc39ad06cc3f64de246adc22ec23b41830182e05a8431621864185e6cae1ffebb7742bc0f1dd1974bfce1dcd052e4533014d883aae1c60a5c8fff61e8232980caa43da42bcc3bb87ff03ffd878c0579209a23a1c0e940e9a074f2f8a8753c3ffd15df0f320b50c3800c5943c821df90eec878d04d21ffc43c41d3d0ffe21bf0e5fa1dd90efc8366437e0753c134829721440177c185c8773071a039c41348200223b987448867021b01ca10b50987b21d3031390c4c86191c51a16d51afc854a05c3032d80d3415aa0c588fff46bba61bc6bd4100111dcc134444f011401d1e85a847ffa61ec8718861902daa15280ab4858105a721aa51aac8cb6065d835f8714692960c588fff4313235dd1af48cb6065d8351c1afc0d5602c3261a45a7c18680c30e27e83661cd2350f0de67120189a0cc4ab04198d285a0e51052e47ffa311885bc42e921aa90d6486da871a0717a127a0d9c14b91ffec36520d9a12780e300e6e03ae28338200a14b90b528fff44a70253c0e70077c03ab21330093c41d40ecb0c5a43712371d78b61b9211b50d3e18b48e16071301809376e301a0802c34a420881048104cfa0a080285a9462d30c7d128c094e04a781c680e700edb076f83ba81dde077c02dc83b9986520765426621b891b8e86e443640365c0d980e1a0388838581c3e38b30301231590ca0188a0a5cc1f12192a14ea190c3ffd0af03c7660f63fcd8d438ff3e0dac10050a5c8fff60d9a24e814ec0a6f029c90c550828935e080285a947ffaa0cd150c0a8e02a401c901d0e0ede07af81f101f1e07cc020702dbc83b4866e466f2337d84d00cb6032e032ec1e0e86950354819a40d4806a203e122bd80af00fff6175a158435520b36104222d1d0c2c0594490f42b40f8142680903052e47ffb0b7c8366c0c1424f1097449ae2833613028929cac0fff857710a688182052e47ffb0aa48366893a024f029d814de0539075f839b80ec40eb703aa81d680ebc075c039b038bc0af412e1475d219b919bc8cdf465b0197019760cf7034a81aa40cd206a4065d01a880d5c41e8057b0a1c508008fff459b0154078dea08445a3a161526b48424061b8466829723ffd128c071a039c03b6c1dbe0eea077781df00eac857a024f0dcb5507a1dc611b4052e47ffb086c8366893a053b029bc0a72425c6141a226c0e2c073903a081d101d2c0e9b03a424b850b120cdf60f623eaa130109c483cc1bf9454303a1c1dbc0f8f03e6109a20ed42d1d0d529fc9465b01969e3bc18b10c6c0c6e25c308660717038d80e440725072b81cb81ccc12e143372337d196c0cbb067b81a54197406ae83d10fff612e8e8d5e87ce4947ffc3ffd84624234211b9093084a2424f6129ae496066c3ffd0b121e160802882683d3424a47439033473b41c90797c1c728488c0cd47af81f101f1e424083b5078103c303c3c25c2866e466f2337d196c065c065d81aa40d4806a2845d0e6603e6103343c542a180e4a40cd1e0d0401420a0f28873bc2bd8845640cd36cb040142d4a3ffd151c054803e1215e80f80a084459b01858168e8c5642ca04d69192f05f6080285a947ffa2518129c094f038d038dc0e70073a076d83b7c1dd40eef03be03b990b1241f403b2a13310dc486e4436401b301b6e06da070f84ad018ac861620fca4b8583ecb78919bd3fcd465d81a9408ea88bf837141f12081015e83b8c14b914de12e160f5a337d3582f1de0a5c853947c33c971c753c770d439fed83923d0f8200a16a5151c0548076f03e3c0f9841d620ec01e7982643c7a1ebe07c425c30cba1e3ba3639e3ba5a08b873c778218bd0187ff106cc1cbe0e9e03bc81f240f943c0983930a5e44eb287a87ff106fc0ec29a8720e10f88c3c4d048429744da82d3ac1ba0b533d014d43bf8e82120106040d4f3bde32c2f180bcc16fa1ffe8b3602a80b0f9e3b8dd45e3b4100514bc85a9432c90481150c0a8e02a401c900e4c0e8703a283b781ebe07b103e201f141f1e07c803e603e68081c0b6f0d438276c82e8c19345e703c1d70788fff5c92c1029c1e306350b10413d058d904f83ae41f0914bc8fff42c48f3506f1041021fe6a32ec0d4a417e541e82bd80eb884a280750af678df0c5a470da1c390d9006ca038881bf00c80861015f541230783a2f3882848b1b07ffb054882b61aa903e1216247f9a8b3602a80f35019763cae4352832d80d5205a4457b0165041088616490f0fff43e1216247f9a8cbb069701a8815ed00ea2f603ffe14bc8c5a453d829f82568a8a606dba36ed18ac8c5743640366c0e120e27060326e9430143ffd0eb8bc6542c63f8e9e77b617832d232e9196c0cbb03548337c0d8013af148e87c294d98f1ddec042979184e051e045d82bf91bee86fc46fda1b200d940d9b06eb0379c0e1c06ee510d0fff5c92be238274c0ce82d4a3169818c85ba02f4017b017b4063e063f0396c1cbc0e9a03a703bb81ede0f8e03ee03f380b70063a208022f380f109a87208083ffd4774857a03e92eba87a6cf6020862f19681d48588207e02c6c3b04e9a817fe8709438621b201b360d8f06db81b5481dc3c655e77aa15453661f4a15dc0fff4de602bbc3e9503680ec0ba6a05ffa1c250e1886c806cd8363c1b6e06d507ffaa1540fa48aef141ebc659d3502ffd0e128e1643640365c1b1e0db7070d01b641c3ce2f615de3e7e09a4f15614bc89da794b0400441740c882128ae7820c056994a4047087ffb02650b1012d01c8a40bc87ffa16240b183aee1ffe858c1d6f08ef462d23ffd81588489028b028b81ef6058c20588eb682930c6f9f4e22979401684a21d97289087ffae43c1ffea5ac0200a23bd14bc8fff604e221b810de058c038c212880894be10517f0fff42c481631445cf9a87e1a92d002d4a31691ffec07146038303c0c100c7a063d81cc81cce0751075303bdc0f780f9703f001f981e2c8bce1f67290d979de8e1b470f232e90d900d97065d8363c1b6e0da703600a154275e0fa742bc1e118200223b91ffec055444d8227808a008fb023f038b80e80074a03a601d401cecb08603a323a3d0af00b3602a8016151a8e86a4465b019700d520d7f50954029200ba16381cac072c074b81dd00f6a0f8707dd01f841e1c8bce0d4382979805a3cef075f22c6c0944376442bd01f4179a83788057b0f1c91ffe8b3602a80fd486c648cbb0352882110b0a8616045f8315970fa11d619748cbb03600f3983eb43ffd0a240721076d01ec00f6c07b807bd015e080300eb65e77a32e9197606c009d78d8c83da42369f4e4ffed179c28904af381e280e380f0603c083c3c1c74078603b201c010e048e0743640365c1b3606d206dd03668350e3ffd075722c6c25684c8679dea9b37a050fff5ff60ffd17fe2871603a203a59ff843ffd0f0c05787fc328bf7fdf05787fa53fed4d43bcd28d43bfe182d4218b116cc0b670302818180e620752145f81d89411af3be7e2c3cda1fe901e041e1e0e3a073b81d90517e0eae5e77af4c8536607845c3cbd0e9fe3a23687d0aa2fe19748cbb03603ce6854b020b80ab48b9e1e772e9182d4218b11ffebfa2439101d040ed80c6603ad2a17079de87b247b3a1969196e865e42a802cd8196c065c065f01a540d52069e035201ae81a8c1bbb457b016110b0a8464061d22e780ba2055a42b112e59fca0fe310e720e9b07372f3bd0cb48cba465b032ec0d520cdf03600fe343a4438d80e5c07185e77aa6cc7a64f3ca51a2f3be275ea4760b50862c5fc1216c80bd40bd6075faf3bd196e865c78f104004477216a10c588fff542e0a3447e780eba475da2cd879a8378802a80c66015ec3f521b19261f55f9a8cbb0354a1aa92e6a0cc60352835d8196c065c1042216151a760ce6030b010900c528432461382a58105e075942ad265bc173c04814232812502f0c30ea11dc852e42d423ffd194e13af46bf235fd196c065c035481a780d4806ba0ddda82110b0a935a42328125018748b9e57c704004297216a11ffebcef44a38129816be0772459b0f3500aa00af61f92a329c275e8d7f432e01a900d74208442c2a119061d4d8c95f9a8cbb0b9a81a300d4a208442c2a185811b6046e0314a1828184e09ef0ed3040042d422a1c0a880e4707af01f180b580b5e79c10a5e5f7f2391c1d0c074403d803e1c1f2c0f97078322f3813b428bf0d438db9c75bc23b914bcbeee444d823ec08fc0e2e03a001d280ea20e7645e702768350e28bf142e29ab8297216a10c58bed945b3818140c0c0634031a81cc40ea40f7a03f0816b80f148bce0d438a2fc0ec4afb4429c30139f678fb110a24074103da81e05179c1a87145f8f1943ad46a1d7c7416a518b48c0f0304031ec1cce0ea60763218a5163650f625a03eaf42c703ee81e1c8bce0d438f1941d7c8b1b1e6a0de206c5293af46bfa1b010cb80cbb03523c74854f021f856d43ffd7d5687b602bc3ea39f5122f38350e3c651f420fa8d1d2c28bf79a53e757d3f0f0f03c306a1c78ca375d1f48223bd14bc8c5a428b028b81c8c074207bd81e091d6c8b1b05e73cb69f4483c581c740e77075722c6c513e6d96179c3e841f40a39b91636f2e61d8c8b1b78dd28bf0e3128bf075dab92179a8378809d7a2bd81afe86c0432e032ec0d48f1be0a5c8e9b03dc03ee81e1e8bce0d438c38d517e3c65029d2e48852f216a10c5884c51f2c216c00c6c0e5a039701d301d3607b807dd01f9813b63d0f075fa6a1de63423b97c8c8480028901c800e440e7f03a081ed41eee07bc1f25af43d41cc297913b63d0f03ad26a1db0f4f8f10b1c0e5603a501dd01f0e07e11dbbaf1dd350ea3460800be2a420601c641c6c0e6f039c83b681dce0ef6077b8f8bd7a1ea0de14bc89db1e8781d55350ec60a350e3e21439081d000f6007b607bd0eddd51a2f1de7a5412d01ebc0f7e908623e0f4433038b80e4a0e5707330399c0e30bb925e3baa6cc400cb87b0da53e07460381cc80ea20f9703f00f41d5366f1de7a683d351e9b8f4e078ee865a465d232d8197606a9066f81b003a667abe080088ee429723ffd7baa88170227011f81c5c075003a88f43c0e6c8a1f10d2a11c90a7404e9066b219b119b4873c465b032ec197c0d5a06ab034bc38660b4f455da16500a9229ab5e66ac1ad4752a2427ba28866039283999dbbc16a10c58bd7f1ec6a2d980c0806050303030380c68073105ab8f43c0a5c8762450f8f6e90ac23d061097a1768392096d0616f04004477223bd0a5c8a5e47ffa3e997aa085da144821c010e0486c806cb81b781b74199c1eaa0e2e1616eb026429b01969197484d2065b032ec19ac0678067b81aa419be047244cb21150106e04b0505101205124e0b3b0245216910a40087f2ff32f8e0200216a178ca3b774543815100a8a054607c301014101e37811d6f3d410a5d052e460381cc81f2e07e01e328f505171cf5c87ada8c07039901d441f2ef5ba10cc0e2e0392839987a6cedde11dcbd3d1eb3211f80af429ab446d3d3782d4218b10af43d4a45b3018140c0c0634039883e997a1e052e43b12287c7aa085da1eaa0823585bc14b90a741e1110841c0c829728ad90a7407d95484ae2a5042410017a1e3cd21ea1a10281c5ea8541c9d3c65075bbb77925327ba40a741c336fcf04311e9a0f4d47a6e3d365e878e2f9e8787369e993c779e87a83b875baf42126a4196919748cb6065d81aa419be06c00e99a4bd8200a23bd14bc889b0228811480e2c0744074b01d481d4c09db1e8d2f1dd7a2ca9b379e1052e43a42f1d90a74dd4608623c7747372a6cc163620065c270474846d28b39454217805120a2db0380265a542ac2c6d44fce985171c14e809d219ad18400f27942a87848d43bc6586dba69806dd4402d0dc48dc646e3a40f90d9006ca06cb8363c0e0006e806d390169270a91ec727c15e87474be94200416a11ffc0b7f02daa5f845dfc1355134c85c40be313af6c65040042d422a1c0a882ada108e206a1ffc378802ad22efd0d62b7860d6504004477210d0086c08fe072d286583502a33c35141ca80e920fbf03af2a6edb73c14b91cec843110d2a13a40e78857a6b2f05a84316216c418dc07b80787a10c58cdcf1dcf64c21980e2c0721072b0f294717c23bd090c090e794504a20b0a0150928e20dc7070f04bd178f2133a0d320d3b055f82b9915ce8bef044301809351a1132706c12f45e4304ce8737250d1706c0daf46db24bd1099c86c806cd81c000e20f1e6080288ef452f2e0d825e884ce5e43221b810de04a2022521b491b4e86c806cb81c001c3cf1e60802b8381e3ca386d0e2086c806cd8363c1b6e0db6095a011d978be11d650e816a60d3c7c52492e10026c64a3116c7f0af61e3781f580e903c691d773c681fff0c5a463d031ec1cce0ea62b6907b42ddd0b3602a80a4b49cfc3ffd0b18dd4214bc8ffe04ed813b03c4c10b098141339133684b4633506c806cb81b300e220e16070f9ba982628f0c078a2b8b21d6d0ffe1e25af13471641d8614bc865978953c491c590ec79e23ae2c875f4f115716439ba1ffc0fff5dbc0eddd787e38b40ec33c3d1e1a3c3a87ffa3b19162c1f6a78620fff42c6016240e30075c511738b20ec10d5603603adf9c5907568200a16a511b439ce1e0f225380952076a43bf2ed181636052e5db0214e0783e85da1db38ee6845da4a9852f216a518b48ffe1dbcaf02d0b780c7a063d8399c1d4c07ea432c8f030494c3a6107d3a15e9171ce43c7ffcf01c76ee8ffe1d728fff852f2196477a68aee0477a14b914bc8c5a5c938efbc77c285160517839180e8407b9079d22c6c09443b604a0c2285c512096f81e9f08ef462d21648164c0fbb03d0a7b250b1008bb06138e79d0afca8904bb28df787ffa2c6c77babaea3d931ec95dbe22f1c512087004364036bc1b7e0dda1dc5a89e896808ee8779e87b176ff0b1b052f2eeb0779404a2778f07a15cf3a1769dcecef1476f8e2e6178e2890438021c050e048e07436401b281b2e0d9b0369036bc1b7e0dda06d7036e81b343b921dc58ee61089884755c5d01120111e11b211de8a5e462d21458145c0f3a4251015091bcc86f443640365c0e000e1e144815af858d814b976c085381db387d68200a297913b60475422622158897c100511de8a5e4437021bc74ce04a2112f04014477a297908a2045204530206c1cf6896f0251027ed0c50239e0e8a079e5d848a5e87ffa16240e906fe676ec85880d439ec982972ed810a703b6c1db68ed910d528cb606ad3b699db58cdf8360232ec0d5c1c3307db23ffd0b121a876c7f0fb647ffa1624350ea47670e22363465d8337c19fe0d060348835580d8006c407ff0ed09768c3b4a03f501cc01d3e0f7603e503ef80fca16941fad0a5e47ffa1964723ceb7e14bc8ffe03bd219643bf4eb75767c8fff5cac3adf8477a297918b48ffe1d968ec710a2c0a2e03d881ee41eec8f7b07bf2a24113b604a20d7d87008477a31691ffc0592059301f141f760fbe43f103f1d0f42a89043802309c117606c806fb857e87ffaec5d0e9085890d43b63287ff0ec3c0f4c8e3e07a3a3d180f3c07a5513f0a5e47ff0ec210f948f9a03e721289d47416a518b4bb004607818201cce07ec4a1e862a8200a23bd14bc8ffe1d77221b810de0e5e039821cd574ce2890425101c010d9006d2044baa27925ec3ffd75d2a3ba525ea16247d7c3ff81ffebae41d6fa16243ec4297909443ae05ceea8909d6f06a1cf57ce4787ffc3ff81ffebad603bf01f381facb91e73210ffe0adc8eb301e8e8f46073d81e840ed4079e03d2ba8f9cf3829790b528c5a5d5aa14f014f40a7b1d4b0eb050c125062080285a95d5d8eaf1095250621ffcea46080288ef44138105008a20452755704014477a4bc875548827020a0114408a4074e07530e798473c23b911de852e42d4a3ff81ffeba6d1d2f2241c124e39ed0240a147014eeba961d49a16f016f407ea5c87b99082d4a31691ffce9161ffc3a881d312ea38513ce642080285a9454701520081c0b6f46f704014297216a50c588ffe07ffa253c095004a903bd2e8241daea89a02930267c0ed08c6f5c5726cc4165c06c803b8a1c241c36057a062bae2ac603429791ffc375a74c90a5e47ff0276c3f2c29791ffc09db0e610ffe096801f28eaac29791ffc09db0fd508ef452f216a518b4ba5246078399c18ae8e1b545321b20147c8ffa080285a95d24a253809520e3703bc0207c73dae88a0b528c5a47ff0e9050bd80bda03f2a92f05ffc100514bc8ffe07ffae88c0a848a3f051f0e8d1104c07305cc821624394c100511de848a46dba36e91b7686c806cb8366c1c36070207138315d374884f9027d01041d114e77c37a4297918b4ba0d46dba1b711b7686c803650366c1b5e0de6070d836b81c4e0542462b2315d0c8089f60310011b0473c23bd14bc848a451f39ff852f211a874008dde4364036bc1bcc0e1b1cf488e782350a0f8477a3169091488b604fba37691bb686c8036501b580e2206d803870239d18ac8c57423621844b6042979147e061114530c5782a1227d862bc22ed25cc36bd1b6c86c806cd81c000e22071037490d97070f15af8200a23bd0e0087024703a1b201b2e0d9b06d7836e81b340475423b222d808b84c4a0a5c84f1050d8146812ac399e42ed06cd9132c8cbb067ba19f10cfc9b2e467f834180d500d560360032d80cb806600533035681a2e0d2706b781a60725a9a8702d4218b11ffeb9a211c501699193c0c6f432102f7809f085b54c960154455bce4740be00bdf060d96e987ff0e65d1dd607c507df23ffd4b58e6421ffc398f43a101db80f620f7650058f7e8d43a2b687ff0e6241d3e077a03e5075547eb429790b52b97945bb02ddc0e9c07e8432c88d8d197623ba466f835580d8024bd42c416ee852f2e55472488e37039d03be80efc8659052f23ffd70e22363465d8337c19fe0d060348835580d8009db1c96a2f6c72c2b95870970fff460321c291c2e86ca036601bc41bd4395742c48ee687ffa8e70d7e410050a5c8a5e42d4a2a380a9007ce432c8e4a070e22363465d833fc1a0c069104ed8128814ee8a471c96a2f6c180c870a470b2385d0d940d97036601bc40df80e1e06f50150916360c5a462ba323c148c88b70ba60afb8fd224201133e84dc12b32354857703ffd3d9285890f850fff5c8722bb8722239190f64a16247db414b90c5896ab029338c0852f2196472268fff4f64a16243a447b250b10a27a1ffe9ec942c487da852f216a518b4b8f84607818201cce0ea605b7018e40fd886590314a1c391c3c86ca06cb838381c2c09db109602fb86034100511de8a5e5c77a11440ea886591c5ca1621261c100511de852e452f2e35110dc086f048301cd50cb2387111b1a32ec0d220a7745238297913b604a2044ba36990daa999443650366c0de2070c631b1a8709680297970e223634f64a32ec0b100cff06830128824f6289e1069063c00fa88c0645ed87e914b284202133e29f518df127a351712b41c5d0188862b46454477c6a1d092c3ffd0b181a870cd6b0b7858b07d88b618c5a87ffa1631255c3ffd162c3b9a18b486e90388a883830502f6c32344c8866b416a11ffc0ad649e185698c8385b582d4218b1185e06190637a30582dac150914bc8c5a427f227dd0c281ab809e10fff457787d4829723ff80ec285111fad062c47ffa2d3d26582d3a0bc80bfe05fd817f80bc26b3620488711471321b201b2e06e203811bbf87ffa3a9d16341cda1b6c8d9b0e2106c80380289086dba36e91b7686c806cb8366c0e120702360304004297216a11ffe8a66029b04ebd365c170e06bf21b010d828cb6065d832f80cf00695035708d8c4b401c3304cb21329474e85a21c2a220e8095c1fe8156f040042d4220690960842905c70ab78adaa8908220a40c82fb1a6685770dfac707ab7501c208e0a80eaa1ec91bf3a90c172443b783d9237e75218316e9c1da15e83e04dd407054057a1d75070249b4161483712371d0dc886c806cb81b300e000711070b0387c256017e717ff057a704d192a055d21549bb1410010b50b7f944a301290094a080e05af81dc16fac1ee9172905e71702285da05e703bed30b80aba42a80de28a3d4df7528f486a9465b019a00d0a0d3b03500351c0d6a08ee47ffa2bd80ee48550059b082110b0a8c3602332125409280aeb426f18ad8f648dfc53dd237e75218017686d1237d66fbb07711beb0dfa46fd0b763521823569519e1aba0bb4363f1f3d05a847ffa7ba453661f0205a7a2d3933e88cb6034a9efb9bedaa2fc77dc7c3c51ec28c0458d8fb6826212f48297229790a800659081222ff80e228e2643640365c0dc40d9603810ded41df607d45253051e91e2e86ac4d2ba4f1425e89bbf143d019800f289bbd03d323cd90d24051a0a9307ae9bd0814b90ee01ec903c22695d278a12f44ddf8a1e81e3e9bbd079f23cbd0a3407a942920921514ee9cb248611ee91729051e90800852e42d421ab10cc006920c5aa12902f389a5749e284bd1377e287a03b326ef40ed28ecf428d0549876b41dc8c5ac197035241a551a5c8cb6065d835581ffe85786de50a5e47ffa128825ec85da02ae21a551a5c8cb6065d815e10c3c297913b60a5e5bb3a14f814fe05410812266501c4c8e2746cb8366c1b2c0dbb50ab1caf37b30451022908e7858da833945f87d48200216a1103485b552181eab87ff0dd6525a01f9213b61dea25a00ffe03bc81ee80f920a5e47ff013b1ba2c80d029743ff811b4373a03bc81ee80f9207de03f20db501ffc37440f6487898262814b96e78853807ff0a3d83ec4133936da266e1ffc31830fb112d01b758dcb46e6037321b9523e381f2edb9e0bd007e66dcf051207b781ef1b4a41db80ef00efa6d293726476d03bb81deeda1e14bc85a9462d2db506ddeb70b1b73a16f0181e0608073383a980fd8865905e7018a51c368e1f436401b301b1e06e41b870c60c3ed414b90a1c050c485b052e452f216a518b48b7602f602f681cbc074e03f421964179c0bff4384a38590d900d9706c78371c6de0850e028603d1927481eb2196c066e06bf1eaf98c18faf9b760db9d3d921e223d923c5a1dd407b603ee01f81b43c23bd18b4b694428901458145c0a2f072301d081db4076e03d801ec40f6c07b81b6a03df96d9e8bce6da1052e47ffa19546c4ed90e3d921e0a0a5cb6c81b5c0dafc0f048a1f1b17b6b9866b219b1196c0cbb0337035f81aac13af148e87b482972dae06d4836b7079d21438335a678e51cc1ed20a5cb6a4079d2143833c004724cd686dd5115c24d90337219c533f80cb6033002ad91a4c06c21425360882d4a309c34b084b403da2a3281e9eb69a0b83863e42df437791bbe86c8036501b880d924e926d0e8946076d83b7c1dd40eef1b462a3987734da216c5e3627147b0ee69b1f8ee68477214b914bc862c5b26a1638163e059002c88395c1d2c0ee707c301f101f6e06320e99a1aa51aac8cb6065d819681a8e0d5a0336034b86ca036640f81067891f3e8a1f028881e196b103f1a14bc85da0e91090c00f0c8fc6432c81f55080285a954650bdf1525a0f5654c12105835b0898604c382df8801c14b91ffe86555e1f052e5b0f21dd00f6a0f8707dd0d8d06c8885386403363f0fad052e42d4218b165f23ffe080085a85b128d8c915768aba465d82a98154e0cba03571e8f9b138d8bdb154337c1aac06c0523b052e450f870cd4066853a35633628147b07d6947307d6829721445b0641a551a5c8cb6065d819b81afc0d56523b040042d42d85d150e054407af01f190c6414b96c0c873903a083a6c6c1a8538050f8144451ec1d2263061d220a5c8fff432a86ac5218416a10b8264b211dc852e431623ffd698e8a260513814540e44076c07af83db811ec08fa0318031986b5c8ca6032a814e00a7407be5ad922f386bb6865a465ba1979196c065c065f033580d2a06a4035d0351815ec0fff47b3a8211166c28ca14968c3a8200210050b528fff5ad523d9d166c0550149783d395304b586025c82618130e07955adc02069082c0a96020aa2ad91b1e8d9a434aa1b201b360cb6070d8381c0d400d4706ad016f915eca35e118e04440238a10a919ac8cb60cc307814ffa074610bb4c2de0a5cb5a9450f81445760ca1703d943ffd6b0e07b24e75014b914bcb58f1acb01e050af4359542ed02ef83a3087be4274819641e3485f6517d35910cf123ffd0d2cb58c1a5d05da1a71a85c87ffa335d0cd8865c065d8353c1aac69fe0cb2c21a0ac2d6121e9c84c053050fff5ab90bb056afeb54f38672ec147ffad5e038188cb606ad07c08df7c1969197e8cb6033001a541abea10a188c355403c0a2ef86a2205a847ffa703138e80cb606ad01ae43e040b4e5aab216a830968d2f465f033681af60471431323139160c05c6061f21408264c16a132d016d61ffe84c51a718d5394860abe51ab50a5e42d423ffd6a221c0c465b01a141ab406b90f8102d39166c2e3642690d429484a8700470321b200d980dda03760d4990b54184b4697a32f819b40d7b023921899189c8454061f218280c1809fe03ce213c00a3c27ea080085a847ff016d53254992f0697234bd457e0626465d832f80c3405d1068701a4419b419234a03a11c5084ccf520b50865a465fa32d80cc0069506afb4ff82d423ffd38188cb60342835680d721f0205a722cd869fc184b3869040042d423ff81a5c8d2f465d832f81a1c0691066d035ec280e8471423921899189c84ea422a0d0240f389b9c0306030f93246a2bf02e881098270414b920488711471321b201b2e06e206cb01c08484a1bbf04cda4f14099ca87a03ce26ef41e34879547a72273c14ee8d1f4348a32d81976065a03361b9c852f216a168e48ca6029f029fc0a8206590812266500e228e264713a1b201b2e0d9b0371036580e040dbb1a50066b4693285b2039703e3c1f9ea85503e8ab859694e34771e1f0bbe0cf1a3369197c0d2f055d2c9f855dc14b90a221ab754d421f380e6a2425377f19ad0d588d23469248e36076f0a1543b84c229486007ce039a8a1543ea415845ca43482171baa048592605da03e701cd41e2e93c55a5f040042d42251c09480e36076f03bed68ec04c903b22b859484a4f160bb40bbe03b224f156f2c10010a5c85a847ffac66c661633d244a381290094a04a6071b03b780eec040405ad03bed0caa05111a0322ef80ec8a85c03b82646028f486a94355235591aae86ac465b0197019760cbe0330019b80d0a0d3b06bf0331c1a2e0d3606b38361c0cd80d2e068781a4808e28472445f8115011dc8a5e47ffab85909a4340903b4a115808780481423082cec092a0494076b2d060156cb41d02b522b5d0ae005950d62a13800c2c0c470767a13d90a5204c0028c8928d71a418b11ffc05f243220305c27b414b90c588ffe055782bad15ce8ac602b105e7c18de864c02fc8189509d404f414ef0a5e428f012c59974297967a6856117290646009920626462721d915c2c84d20a3d21aa50d548d5646aba1ab1196c065c065d832f80cc0066e0342835f81ade066c068781a4808e2847259f081da5183c851e025881904d2b423b90a5c862c47ff0305c08ac04f40637a12051936064c024a029dd09c013aa50b81dc20a5c85a8431623ffd673685e902f502f580e5c0f8f07e7a19540a2219ad19dd8678d19b48cbe069782ae91576b27e142e07d182002a1700fa2ad4e0334019b81a7633a719d6232ec0cd80d2e055b215483a4c67f211dc8fff469b835583c1015a2080088ee47ffa2abc152c0574440d2221c084c04814238a1658bf2c14b9662ab340429c014c014ce050c050f81444356ea9a843e701cd450b807d454e607ba428f486a9435523559196c065c065d819b80d720d7e069b0361c1a5c06b2052f216a10b528ffe1697aa3d80a3c04b10d088683834ae335619b002efd1736055102e702e780b7c8ab65683a18540be80549032082e6934a886c80e0905a842d502dfc0b8005c109cfa18780ad0864602b82d078200223b90b5085a94316231691ffe859602ca812052fc60c6f440d2325c152c0640455b22fac0aa21a4202daa2df82df414b914bc8fff5996a19540a7413af43e701cd4406624ce06bf23c5d0f4c8cb6142e033586638b8ca341ccc5e335a1ab10e19890c00f9c0735078ba297950b82e3243ea251e91aaca4d9065d81e990cd8051e0258811c9341c0454027f21850d2b4cc046406852e429c014440e6a285c03ea251e93dd27c0a0a5c85a8431623ffd0bb43301197b238d80e5c32fa0e6b052e42d4218b11ffe8ede07c781f390caa05110cd68918cd3c410010a5c85a847ffac9f0535032ba44a3812900eec0404040702d681df68769432a8c8400ee0ae52026481d91484a8700438121b201b2e071406dd0389811de862c462d2c88c5c6487704a3d2646031de06a946ab21899189c8aba465b032ec0c140c1702a8019a01afc066c0637a11c5192e06180320211a117d6092714d3048a87ffacacc640219ad0cf1a7031271c19b20800852e42d4218b11ffe8b5605ad818c41f9e87a2432a864e832ec31904cd681899189c99e34e062936419ae8cb605a7219701a3406b909cc0345c1a4e0aba455da1604187cb2800787ac2dd0a620534194322a58103488c602148281909e413260800854c4c96020e80992850113d7327e191187d1820022a59135414b90b50862c47ffa13c464d085b205ab031781f9e86550288866b433c68cd7466da19700cc00d6f035f1b408200214b914bc85a8462d23ffd6448323d44a38129008080b5a077da3b590caa051119080b8c90ee0851e17290646009920626462721d910c30060a1212a6d190e00870247032c8890c8206c806cb81b301bb40dba071301bb0510219026408a425438021c091c0c86c806cb81b301bb40dba071301bb009e032230477a297918b4b2225719214f0096209f7427e211780c286f3a63d6c88a0af4c8020800852e452f216a1640e894702520101016b40efb42888c8400ee0ae36572901478099231fb0ec9052e42b0815e8640031d843b228509608404e90ecd31ff42bd0c800356e32010cd6b08a98f8852e9210a425852f2b8d90a3c31f45212a1c010e0486c806cb837981b7491920a5c9ab718f8229998d9466b438188cb606ad0b8dd8ed42979148e053c053d829580a52052a18d606adc63b031b20cd687031196c0d5a171b8c7400fa89a7d0f0904004297216a108080b5a03b223b3d09d0850a11de8c5a47ffac6c8335a19e3466ba19b10cb80cbb06a783558169e859418dc019010e228e2743640366c0dbc0dbb024521101463c23bd0c8224454597a1c51122c6da60a5c8fff4653819500a6c053a615908ef462d290950e00870243640365c1b9e071406dd037381c4c048a426881901633224455c6d0c46631909870b7d087f28fb0fff4337219c5196c0660035481b08275e2d3a1ffe8b4f4cd6a4d992678c0698c1238d80e5c31870f648e3a82628c61151cc1ca651ec1ca651cca62262da8ede07c78c5f1179c1ec91e0f052e58ba83c1d4066a812027486aa478f414b9098a316f18b80a6203e14a3983e1414e051ec1f0a0a5cb069189fa29b80a700530028701430143e314118718c50950b82fcd57b82134851ec147a43d523cfd61d286a946ab2a60908a808be022f032d8197604b9026002618493a8668067f01a140cd8079844938267811be84de42220468947b078585e70a3d8d60414b90b50862c47ffac29d194e06540533014d80a7430f71890a1768179c30d65856217a417ac0bd705ab03c3d475430b7432d232d80d021c9056a20135510ee8d5a080085a843162c38c18dea0161473093382e1c30ac46bf235fd0d808cb6032e032ec19ac069503430346c0d1206ae0238a13b80f0aa85c03c823e7959b405b545cf817400b9c1bf0055b21ea9152c2982440d21300084c09bf0f31062c42690c35861c60c6f500b0a398499c0d7e465b0335808e4845403c2a29791e7e8c27025881478341c13fa0b50862c42f502f5816b630d7426283eb90aa0139f4972a32ec69f48650787c23b90b50862c42ed02f38615885e905eb02d581e1eb0b7432d232dd19748cb6032e032ec19ac0678067b872415a88069e066f811c908e28996425821158090284963eab04004e3a026590994a2b7466d232f81a5e0aba455da10a4fde418b118de970e06bf232d8e06466b4610a308e58400bdc1613a85da05e703c3c3dd2b8de6118af7f052f2a62028f48d56526c832ec1e7e866c0613812c40a3c04724d0723ac97d52c2181e1e29880f0b1c0c4cf1a32d8431019b2179ca1720b50862c4f64a17a817acc1b60af405f6145f23ffd0bb428904cf1a1c010e04866c43640365c197606f806f7835580ac00b4f42ca1a6687d721540978417d808822b7a0800852e42d42251c0948077602020203816b40b5f18190b955098a0a1f181aa13a409d007664767ac10928f486a946ab232d819760665069d81a801a8e06b5033602bd80ee48fff459b0154041089b730c569bf183b8215e80bec04411206217f017ee24180fc6a176809929c9050c48cfa90aaa5e710bb484f60a5c8a66029b014e00a7413af4d97026380d808cbb03b9215409cfc16a10c588b6605b3818140c0c0634031a81cc41ccc075003a901df01ef407cc02d701d891e4eb00703eca15404108939f46a3a1a9119760cb6032e0337c19ac0cb751b304c510ca21768512087004380a1c091c0c86c803650365c0d980dda06f3037dc0dfc0ddf06dd01bb0333804004477a29795fa4865a465b0199819ac0cf7034a811c908e28996426522aed08a80837045f812a812ac1753425c8152408b28c27048b027ed09fc848a4278214f041388c4f0a151c7411b0a2659196c0957413b052e42d4218b11ffeafaa45b302d9c0c680635039881d400ef807cc02d701d891e4e8fa642bc8beb85f6884c5050f813a4432899ad5df30fff43eca2cd80aa00b4e4967939f82002217c085c1e111035052e5797229b80a600a675f47085f0217081a97b706a1c11dcaf9d447d811f94d5cbe500eb40ebf03aa83adc1c5e075e075d29299724414b90a1c050c050f8be385f18be1611dc88fe50dd08ee431622c7c0b20059103190a4a43eacbdc15f028f5e03e3186897608bdf951ec3eba3dd229b35eed040042d42206940da8aa705cf139f8200216a151ec147a43c821dc969043dfc51ec3e7a5e700fff42bc010015ec2075a0757a3afc0eaa0eb7071781d785d6c3aea08008fff442f810b808dc2f4c17a98bd2c1efe07700727020690cb493bf25b9040042d4218b10b6205b206370396977d41ca94ddc10010b508fff57a0215100a8c0e4707af01f0528f48b3626a12f3d439001db17604100111dcae7c421a010d9432c100111dc8fff444f011400e8c85790747a2cd80aa04d46080088ee47ffabc85089c089e047d811f80e98073643a3211c10af2ac1a11dc862c47ffabc35163c0b1f02c8016440e54063203af23e7d0b4a857906ab2a6ec1976066c03eaaa329494c10010b50862c47ffabbc50b6205b202f4817a817ac0c6e072d03afd1e4c87d142bc8b54510be042e14de081a82ed071d033c68996466d2255c197c226941a708ee47ffabbad11fc0e4e42bca86e820023ffd5db407b2075d23dfc0ee02edc442f810b81034865a49df832d80af05d7e350e29881f3d08ee431623ffd5d7c851205130289c0a28072203a081db01db60f5e07af823d81e34875a42bc8bb000a5caec14262813a4389085da36c128f61ecf040055f48fff820023ffd5cc0ae8c0757a1d541d6e05790f748a6cc56a624970200223b90b50862c47ffa3aed28f48b360c39815400d5286aa46ab232d80cb80cbb0337034ec0d400d47069b0331815ec208442c2a109008648876054b01569173c05b545ef82b5d0b2c05950240aa75c637c10010b508ffe07ffab9f1150e054402d602d780af2043103e0a51e930e60d56549d055a820023ffd0af2085f02170a6cc103488ee47ffa1d990ee4947a459b015400d5286aa465b019700cdc06a006a38339815ec0585446d8118809028596516d040042d423ffd5ca0840c04a3812900ecc857917290b95051ec1dca0a5c84e9131d0cf756f90cfa829723ffd5c8e0eaf475b815e45c9084e93e1d28f61d77040042d423ffd5c7e8a8702a2015e45abe2ada1ffeae3b02bc8a6203c843ffd15de1ee914092cd293068fff94c486a1d7194297935f6674a0a5c8fff55fa0b2305c2c0eba43ea23e7c0e8c0f7f03b801f441f4c0e4e028881954335a2e1c465b07031334c9ab44861066e06ad035f848601eaf4bb099e38200223b90a5c8fff570322058102e044e023f01d300ea00ea7439b219540a22183b3441052e431623ffd5bda8634039883f5d0ec486550288867e11aee8d7a435f232d81976066003370355819b6668e196c0cbb0337035f81aac7bb611dc852e47ffab79511fe0e5a039a21954c524100111dc852e42d4218b11ffea9ac16ba21030128c09470252812981c6c0eda03bb01010101c0b5a05af83bed0eaa8766432a8144432302d764a3d21aa50d548d56465b01970197606680337034ec0d720d7e066701a081a2e0d6f06c3819b01a5c04724238ab64d0bb42da8022ca11e00a380877026b217c018dea995430c030bc234423b90a5c8a5e43162146808ac04f6555b01205188e0c6f424a811845a0e8ed645f7817e41d9e84c002948a4c4d7c423b90c588c4e431322aed5b0c8c17022b0b60d18de98aa0240a2b196bc414b9183c8a3a546708ee4297218b10a340c17022b0135918de98aa0240a2b1c0c98049415d5052e56b58764829723ffd5ad40ebf0763a3adc3dd206550c5a947a8274a2028200214b90b508fff56aea2a1c0a880f9b455b219540a220d2f4cf299e08297216a10c588fff5697a17a40bd40bd607e7a3c990caa05110cd6810015a868cb6066b0669908e28cde432e01a785a88081a4cfe1dda854b1f9c8200219a00cdc0d3b169c82069152c08760e9327e74d05c23b91ffe855202ba22b99125c0481443b816583b762d3e0800852e42d427ba4592607945681a29b80a700530053385ebc0a1c29cc0a3d21aa50d548d564f81232d80cb80cbb06bf01a081ade0d871687a16a817be05c209cfab3504d7416a11ffe85b5430702e780b9c2d0742caa49a831623ffd18de8b3a358b04004297216a1502c2cd24533014d80a7413af526705c381afc8d7f436021b05196c065c065d832f819ac0678034081a54381886860340011c559b405b542a8817400b9c0ab6454b08d591034895f043b81098134c89bf133f040042d4216a817be139f52422154810ec206a11dc85a8431623ffd335a29880a3d21aa50d548d564f81232d80cb80cbb0334019b81a7606b906bf03638199c0d3606b78361c0cd80d2e0239211c532662ca242d50152817be139f4cfe2154810ec04550d038aec915ae848142b801654092a04610637a187864fc10010b50862c47ffa16d50c1c055102e702ad9152c081a516481098493412d415d7052e47ffa19540a2224300c1d8670cce8c23b90a5c85a8431623ffd0a240a26028a81c800e440e7f03a081db01db60f5e07af83db81eee08f6047d018c018cc07be478d21ec90eb4865502888b0d9196c065a069d83568486018b505a7ab1891af68cbe06978612c332e16d6189c86265626016a158a08bdf0c25a17180d2c8d2f432e032f8199c0682066d0135908e4887608b305a842daa307932b6665e080085a84306068810b6a88ae04f50665d0ba20551040d21a591a5e865c065f01a0819b404714213015d10aca056409ad0400429723ff81ffe8cd603408347c0d2a06a906b7035dc08e484714a03a612c169e8b4e44e7813a40b28079543c0a2cd857f485da121822ed81ab68d5f432e019800cd2069e035b032fc0bf42c0c0234210a0084c057442b10ab6820021005118c1b9c040d21e71082c0876041b8135917b62bfd14d2010550982a93214bc852c02fe29aa862722aed183c85660567027a826b410010a5c8fff55ef21c801cfe076c07af01ef90eb48655042f810b81034865a465b01aa4df7c16a10ba2055102ad215882ba4100111dc852e42d423ffd5732840802048102810ce0434021b023fc1cb4073104030101808f4047c039a238bd1c9c8e3b432a8144450b42bb01425235f91afe86c0465b019701976069a06bb81a780d5c243003132aec80b6a85d102a890ce82a502f7c2b541aa50d548d56465b019701976066806ad033381a6c0d6f0336035e848600c4e43132ac5c08b22aa00238215a908d0854a303904004297216a11ffeab150757a3afc0ec40ec743aa83adc0e6c075e075d219543dd2191812180ad4c56ac8a6e02980299c143c1e111420a1aa50d548d56465b0197019760668067f0333819cc0682069b035bc1b0e0d2e15b221654278405b542a881569152c081a422c0211c084828b62e2505a8431623ffd18de8b3a15ac01891358a8c1e42fc82f7c0b8c5ed2491e8bdf5655185c06272ad48313467e46bf418b11ffeab4b465b01aa4169e97ff169d04004477214b90b508fff432d019a00cdc0d3b0f76a1aa90cb80cce0673034d81ade0d87158b8aa8056548595051d04f080b6a8ba602e881569152c081a422c0211c516c17cc09030400431623ffd18dea48f464d0326c185e061802a501569084a081a4467820b80ad48ad742b8816591d841830182e923e080088ee429723ffd53762b004227022780e9807500753a1d190caa05110238233590cd88cb6065d835f81aaca106080088ee4297229790b50862c47ffaaa75150c0a8702a2015140b68072503a203b7c0f6007c607cb0203c16bc0f9b43c723dfd08620655028883c193230147a4354a1aa91aac86ac465b01970197606600332819b819ec0688068d034ec1afc0d3606b78361c1a5c069202ad21768554e2aae053ba273c1e5c84be155a2aad818de92d9459d0193015ce88860223212500a0a07a84260014a413369788330b0fff42caaaa2831623ced09dc2a4c42600a94c3d4414b90c588a3a028d031bd25b2864c532b062c4be5a17c018de864e25b305f0060b864685ef817c0491ea6560800852e47ffa217c0862042e15472195414cc0536029c014e81fae0efb07e797fb8200214b90b50862c54e602069128c0947025201294094c0e36039c83b681dbc0776077b02d6816be0764477da1d990ee099180288851e90d5286aa46ab21ab1196c065c065d819800cdc0685068d034ec0d720d7e066701a081a2e0d6f06c3819b00d242a0f4298814d0139e0ecf5512a13c4546685da1526213001dac8a064503a186008c20c470637a4d6924d4297918b4899b4371237191b8e86c803650365c1b6e06e50374837580e00071106ed838380de80e160cce013405334287d02a126cbc942c23b90c588c4e43132307918b605f0026b221dc0902845902382118808c230fa14bc87694bba2115811b617124503022181dac84c002948660c330a86c803710266d0bb424254313238190c2c06cc479b08ee4297218b153ea0c6f550001da52ee8851a0bfd2115814ee89a6456786c6c240c18b109e22995460f018601936064c062723b59530e84c053e5052e42f8028e84d3c23b90a5c8a5e431623ffd0bb4055804cda1b891b8e86c806cb836dc0de8199c14ea81509148e1b24453ba11e016760a3a022c8a65518de8470432601250575c23b911de8a5e428c828f8134c848a443b8249c240c14b91ffe865a465d232d8197606a906bb8337c0d800b4f45a72a6f027048fd7428899f88f0887d1820021d241dce0f860e99a1aa510be042e2da3065a465d232d8197606a9066f81b00f76c3e194c841d414a84668925e22ffe0a5c850e305d0a5e429113f0862d2363d1b2c86c806cb81c501c4c0640452f228fca06416a50c2a1791430a818505f7416a10c4c86254cfc0170060f41d241dce0fb707df83f193a6699481f3f17fe1fff28ae5213040042d421290094a09be1d9f28bf14bfaa4c4388c16a55272294242db0a5a112cc05f4026621b891b8e86e443640365c0d980db70707838581c3e199c05ffa18a5207c062017f50a5e462d2a4c10d9006d603800383c13368dc743722365c0d980e16070f818a5523806200320251c10a5219854bc6a223c0890235e080088ee4227022780e98073643a32237d19ac866c465b032ec1afc0d56509505a944cda1b890dc886c8036601c001c3ea3de1976a0c614bc8c5a4613818400c808620052b065f10d9006e2133704641220a8ca82d422a9815748b9e0b0905a847ffa15e00aa01d334354a32d81a760d47035c82b9939f2161240043ffe14bc85a9462d2315d51f406294266218800c420dc64320216f90d940a3f05f301c140e2a0b9a42be140c820023ffd335a19e00238a11c951b288c7033722069196c041c035482ad90b042d3a0b528c27025a050f8314c16a11ffe8b3602a802d390d528d56465b032ec0d400d47069704e7d15ec208445cf0aba8297229980a6c0538029d04ebd2e1c0d7e4361232d80cc00cd60338811c5516411ca0b508b7e0309016d50c528616320d065a465d232d8197606a9066f81b00f57c14b90a18046408e3045e124d0fff42c482c5c51808a5e432c8fb694190fb6858da83292030c0682d4271302f70a4a54313213290b8c8f3a0a5c8877028e091e858da88f8200223b936e61b4709030fff466b219b1196c0cbb033720048e579bd883100508852f2386d1c3c86c806cb836dc0de860ce26d4a2421ffe858c02c481ca5445c14b90a48230d425d06cb8275e84ca518886c0871d22f38b7744dd82d4c16a537f28bc702f0178982d4aa1c5178e05e0144105be8613822ec46b818aa365e190226d43aee11de8a5e452d02958bd6423bd14bc853c2f5d040142d4a266d099c84c2026093b1862ba31590bb24f1e2ddc3aee16fc05510b6b0400447723ffd08680436047f8396850ca85890e510fff43942a169166c055009d7a2b9d1afe865c0d3d057a1210a47387ffa2cd80aa00b4e48480ae782bd1bcc87ffa16305092284a46bf21b01196c0cbb034a81ab9421c4ebd420c1aa51aac8cb6065d835681a5c1c330cf91eaa831623ffd169e98bf169d0400541b0fff83c5210c43b141e0508621d6a08621d560b18042e042f975b93032830846d16ee83590bbf8477a3169500ea80a1259a14480a2c0518039081d001db407b003db01ee01ef4281407b32a0744cde1e0a0a5c8fff500583ad9093c058c0218a81287ffa1631409417d808826ace0a5c8fff42bc892993dd2053a0e1987c08a3d4316918fe26874d490c5a53e409f140b528c5a53f6231dc0f04a7f142788996d0e008701531d01b200d9406e2038481c201336860242ec0bfa937d03ce9184e1bbf4bb30c57934386ee0397a1b680603218092e908e1b4387238791c3e86c803650365c0d980db70388836780dc00ddb06d381b9033381750044d29f45377e93920802878053e5a20fc107c08be2fb905a9422126ddcc8e4131418b4a7b7463f89a1c0f428c27062ba386d1c3c8e1f43640365c0d980700070b01b9135cc14b94f608f7a0793a7554397a04e94a8704004477214b91ffea77e42040102408140434021b023f811fe0721072d0201808f40e3b53438755437701cbd0db4013a41c5e8e4e4603218090b180431024f0287c0af20bdb05f785d2146aca1a5470da32d808b286c8069d8333d0e220aea465d8421816740d06118b9b64829723ffd4ed88539027483c981e34078e03b301cf01e361d550e5e83abd1e3e858c0218815e4f64c23b90a5c862c47ffa9d690a240a260513814501cfe076c07af03db811ec1bfb4e5e81278086271820a5c8fff53a9a75541d7e849e0218a546829723ffd4e888e6f076d03b9c3aaa1cbd03aaa1dc1093c0a1f02c6010c40af285560a5c8fff539a89cd909e2259a450d81ec00f6c0f1b4b3383ad9093c04314bd726fa4e4d04004477214b91ffe8817022701d003aaa1cbd039b21d19093c058c0218815e50d2c3ffd4e3887b00adc892c51d6ca707022a0163008629a963aaa1cbd0db4030190c048bdb05f784afd1c368e1e43640365c1b6e071106d386670210c089a4226210e0110c9bd60800852e47ffa127814de167903af03abd25c28cdf465d832e8492e8d8e0e009bb8436403ce91c3656be0a5c8fff536f212780a640535053781d781d6e0eaf43ac24b850cdc8cde466fa32d80cb80cbb034081a1846c689ae426309bf820023ffd4d7ea4d40218010c410bc075e0757a1d611d74881a42bc81969196e8cba465b0197019760666033901a040d520669067701a1819be06c00f57a4ebc0b12500a1ffea546075b83ae9494c85891d77052e47ffa1dd01f0e0fba03f081e8549728792532286efc08a808bb03cca3c391d7c89cf0218812780b181a87434b08ef42d4a316937c08592059381e8549729ff70613822f818ae8e1b4387238791c3e86c803650365c0d98070006f581bf01c2c06f60db905c5d180c85ca153f08ef452f2316909e2259a42c701648164c0b27072b01cb00e940e9703ba01ed41f0e0fba03f0831d813b62606131583c394cce9735062ba31594c5a8700436401c242e6c180a0802a65b4380268450d900df703848386c0c04973f42110108057dc4c3d0d900e1a13262365c1c2c0c06430124afd0e1c8e1f436501b300dc006e449c905a946e38387813368c564a2c01764311416a5180c860245fb84afd0b7c870e42e4817280d9406fc2e2f04014380268450d9006d2037101c241c36099b430125cfd138e083e112d1bb449e013c5829723ffd14362608429c814e809d204e803c921e653fee07d042bc898604c340ebe4218a612852f212892d5c1b490daa86c806cd81c000e1841e61ffe858c1181066b438661f020e0622d3d169c8cb633e925aa12eb25ff86c7a36690d900d9b03848386c1c0e51360a5c8a5e52ed01e490a34095611b1a32ec19be0cff068301a440d8013af053ba97ac1d7c84a20b80897a47abc3ffd0b188c3a11dc852e431625aac0a4a052604cf8120518de89a64fd226cc408700bdb0d3207d087ffa7fdc0fa0a5ac494d04004297229790b5084300218821781d7c881a42510196919748cbf4b80832d81976066007aba33dc1a2c06a9066f81b001abe1c3312d881e490a3409560b872263d0a4a04bc028005c890b6a8c1a09ed0fff4ffb81f410af21eed42c487d6883e8401820024b850cdc8cdf465b032ec19ee0cba03570925c080085a84e1985fa0132c9b140995052e52598935c4a7084c5050da592843b88c984cfc297913b61bb80e5e86da0180c860245ed85d211c368e1e43640365c1b6e071106d384218491224e1029723ffd3aaa199c12a18959437f6075e03aa83afc1d5e8eba475b838bc0e6c075842bc8146812ac254f4970a19b9196c06810dc609ae843ba326829723ffd093c043112af874612a34100111dc840902050219c1cb40e3b438f242010d028682465b019701ab4067c0e19a4aa844d2113108700886084021a05196c0d7e09d795ae87ffa16300af08ada0a5c862c47ffa18d40e620fa643b1215e4093c043102c622b6852f294910f1489da0ddc06da0180c86024b5ea4c3d0e1c8e1f436401b280d980711037001b900b52a4e22ed104004297229791ffe89db0ddc072f436d00c06430125d211c36870e470fa1b200d9406cc038881b800dc81086127d093d949c824f7478783c181dfc8764077fa39d80f08878103c301c700a1c058c028d0273c15de042e042fa4d2829723ffd093c24e436cb052e47ffa93901e1e0f06077f21d901dfe8e7603c221e040f0c071c04e782bbc36ca850e126e8fff82d4a133926665c16080288ef4437021bc44b41630499c147a4f0881aa548d0355a080288ef4228a4c38eaa810c475bc20692e1c8a663c23131018b5052e4533014d8275e970e06bf21b09196c0660066b019c4c99c100511de8a5e44538120813b66e2e15dc7abe184e0e1650440c578477a31690b240b2603d0a309cffdc297913ae6f8211de8c5a428b028bc1e748c27282d1a87406723d10b510c27062ba50504fdc926c7ffc1ab81af4927a14bc8a7b0cce214292f141b723898313a080292b811df05793f77052e451d017c032342178d47c18b11ffe8c160597831bd19342d1e0bec922e0b50862c46ad035f92194110434fc136a331814ba139e29de1636161e18ad242b0a5d040042d4233580cf006810239226b9106e05c212bf06d2436aa1b201b360700038881c30484a4ee2378a246c436401b480e121bcc4bc793b886db81c4437989a8d27710cb6065d819b80cd864ce3338150a0c58a43c4c9d02ed80c4c8c4e5229830b8182e0c6f46bf21b01196c0cbb066b032e8c99c16a10c58866e466fa19c5196c0cbb0330035dc0d5c06c2031323139182e90ce14bc8bea47510a5e425108e6866b232d80d400d47057b058582d428c083274243002daa1830627429790cb20bce0c53060c0637a30b82dac16a117740bb60b6b0f5b49d207a5829208ff547ea0d7a4970832ec9e4416a50bc4908a17748ff60bca16fa0e0087024703a1b201b2e0d9b0369036e81b346f320b528c5a44e309018481c0c0651630136928fa05c82f2d0a5e453f9a5b852f290180c02853e053f81504d7ec1c250e1886c806cd8363c1b6e06d5379923ee14bd0db7091505a84316231390c4c860c060b818600c346cae0b50866e466fa32d819760d77035723d5829f029fc0a821994112f040042d42226c0e2c073903a081d101d2c07524799040042d4225180e340738076d83b7c1dd40eef03be23cc87af03e18970c31390c4c860c030d05b5826525fa012ee16d6174e16d60dd865ea25c2866e466fa19c1196c0cbb065f033dc0d2a0cba0357070cc132c84ca51d0816d545a26b9e0c2213f214bc85a947ff02dd81cbc074e03f2a1fa10cb209db45db08ee4337019d80930120608a813fa190c313a37307e922f2e1c02147e68a20b509b3611cf88e840b6aa2d1096104004d8905a8820025fc112b46b9e11dc852e452f218b10ed4a30e028d01d5914ee84a2052383278125e05424637a12050c820916148d062c51c202cbd464c0c8704cf9fa48477214b90c588fff45970246c18de89a64527899f845d829790cb20c27058d82bf91bee86fc46fd237ed0d9006ca03660366c1bac06d8038701b840ddc08e74315225bc13f68a0e09e106ae0e199b36866b033dc0994a2b7132d127a0c810a5e42a1227e90a0c13c20e28a2c40e2b0666066b17a08477214b90c588ffe04ab014682d562326423c08cf90bbc1c3346ad23579196c0cbe068b03598465a868a02f8a1908b71c23b90c589b364d9fa8bdd19760cf7433e25ba51a0c0cb6032e01908135c8688068b8245cc9dc14b919ee0681068f826393f4889bb14ef08ee429728c7c38661b364d9fa32ed17cc23b90a5c8d5a4357232d819760d1f066f92ba8297218b114740c6f436026d7d197606ae386712b411cd197d460b052e4292012e814ee9b2e02652347d328c70ce0b5099760bf4a35690d5c8d5f465b032ec0cc00cd6066f832fcc99c337c25726cba11dc852e431626cd936be0cbb0637a337c0d220a4f36390a5e42d4a31690bd80bda031f031f80ec08601425118f082d4a3169181e060807d3a3b1942580b1b0c5505a946c7a36690d900d9b03848381c0b7c8bc705f38c068200216a119f60d2f0265226590ba8083a0ab908ee4239264cccf9c373d0dd086c803650363c1b6e0da6379905a8434aa34bd196c0cbe06ad035ec35b216d6393810020a5c8a5e42d4218b143ee8ca6032c829fc0a800541115122d9816ce0604063381d4016ae05ae07eba1441088423b90a5c85a8431623ffd44ac85b102d9017a00c6c072e03a603a6c0f700fba03f302d5818bc0fcf481221440177c071143640373c44ca07d15137a1a550d2c8d2e4697a1a61196c065c065d832f80cc0066e06b781a441aac0d7b033f02d3d169c8c4e44cb21658183c89e7361d0400455da2ae9152c1e1102a9081a8200266b438e817e41035040042bd049e81d7e99ad0e3a0678d132c84ca466d212a8197c19a8069787e14d66410010b50a215110d088f9150e0544039283a180e8807b007c303e1c1f1c0f9707bfa2ad92048857a0697a49e8197c0eb7466d19e0911d21d241dce1fc93a67040042d4288d11cde040405ad21428200223b90b509ec94403811e41d4e8bbe10e3087490d2a8d2f434c232d8197c066006ad035ec0cfc6b6e1f8e0ec747bf01cd40ea807e803f6127b8297214401f360ea7077d9ec98297288390a200fc607cd83a9c1df67c3a080085a85102a2a1c0a880f8607cda2ad9177c61724404874907739fbb8200287ec43fa8e6f020221428f872876c753c16a116b4183b07539f0e8200223b90a5ca194440b0205c1136044e023f038b80e80074a03a603a680ea0075110d281cd9406821d350f008775307687720a5c851010d50ea790ed8821c753c3ffd177c1b270c2e02d3d169c859510dd0e8f8e7d074682d422aed1574854c46932349d196c065c06ad019f00b6a85d4099505a847ffa86d519760d5605a7a86c8189c8d7b465f033ec1a5e71ae0b50862c47ffa6f8c166e6cae0b508cfa06971c6b82d4218b10b8a0c86055da2cbd0d2c865c1a9f052e450b8286c0e7ca1711cf5052e42d42287c08e48cd6466d232d8197c0d5a067d834bc38660996426522aed15748b8e3fd1040042d428611150e054407c301f181f2c0ab6434aa34b9196c0cbb0337035f81aac7abe0800852e42d4284bd1c6c0739076d03b9c0ee80776077703bd81dee040405ad0850942aa8a1f0eaa87558200a23bd14bc8b1b0613822ec26e40c57470da1c390e2086c803650366c1b6e06fa06ed81bf01b6c12b40473a11a811ac048a457b81055147c177715fd0fff4bd4a33dd19f48cfb465b032ec197c066e06bf0355819b41eed09d782d3d169c938703b8273e83aac14b91df6851005df05ea519ee867c467d219f9196c065c065d819800cdc0d7e0693835580d301eed3f032125460381f98f64c386d1c3c86c806cb8363c1b6e0da73799052e42d4218b1406c860403028181818ce0634073301d481ef407e107e702d5c0b5c062e1068883c1143e19ad421f20db41d3040050832842c4186206a08aa0472466b232d81a8e822a0800a0f1040d283f40fb2a0fe465b01a55029c82b8477423b9152c20f9465b20b187ffa33580d2a06a90238a2ad9169c85820fb320c40801052e43b1283b10a20837641bc20e910438fd7820022ef8189c9af606bba35ed196c0cbe032d034bc3e58206a41b60fd7458d9b78820022ef8189c9af60265235ed08520cbe06978aba82bd1cf78297229791ffe8655029b014e01fae89db0200282194112a0ab10612100841421f66080088ee505c02069196e8cba432e032ec0d480cdf415f0a961059232d80d2a0ab642a807d98477219b81a8e20470903066e06a388118240c3ffd0b2c20a41047a10e808aa1abd08e504004201209f822b207d9036a231cbaf48245196c206d0fb30a5e462d23ffd167e0454022b01e91184e0aff42cd21928db841aa437761f660800881a465ba19700d4820840fb31d550ec50d971c3d0b1b2ddd0fa642bd208287ffa1540c7ac811039d607625033881f03ecc6ed4239423b91ffea06d465b033581a4c0d4e0354811c908e2854c055b216080b48848c165f0400432d0351c103488c705538b0e847721f6540a68cb603370351c408e0481422a811c919ae865c06730815d08721c761e4f0fff448f216840aa016121ffe8cd60693035380d5204724238a64b008aa0ab64597816082d241f651ffe846236e306954697a32d8197c065a03370336840761cf70ec504004477211c508e49bd00fb31f0f0fdb1ec9829c2016829723ffd143e1fc90ffa08058169e8b4e49cc080913fce8cb6067b87fb53568669a08009ed9040d26699270e8cb6066ba33691ab4065c065f070cc1a4e0cfb3dcd052e4533014d8275e9b2e06bf21b01196c0cbb034a81ab8ff6c2368163659e61cbc074e0c7818f48e7583a38eaac35f81aac0b4f45a7223b90c588fff459b816709bec315d0afc870e436506fc82fb030192ec6699a0cb48cbf465b0198019ee069506af816a138661c6e026522ae90ba816d6080088ee4297218b11ffe866e06ad035f8386613af05a7a2d393faa048145970123818de8c9e3f9b04004477214b90c5884780497862a90c8a0a774d9701a453a5c265a080086a946ab232d81976065a06ad033e81a5c1c33055da7e24132c883a10351f0e4e91074cd0d5299463e0505a84316217a00bd205ea05eb02f5c0c6c072e074d81ee01f740b5605ad831780c621f8e4fd19e2284ab17fa820021008152c1e2807e7a7e5cf364541869b4100119ac069a0239210642b5410010a5c86aa46ab2197019760d360336079c02b547e103e8c17d808821aa30d470c068200233e81a5c04ca42148aba8fa304b40395e7dfe0a982aee361e2aea0800852e4fb6219b919bc8cdf465b0197019760cd6034f032e81034855202ba2109839ec0ebf450f84718200223b90a5c8fff4e7b03afd143e1f51040d21969196e99ad465b019700a6c0cd6034081a7808e484714faa012051676049427dd08ee448b81354f96c15483e908cd7466d21970197c0d2706978153055b411c5118e3eba14bc9f3e4355235590cb80cbb0341019b0f9c429793e4c866e465b033580d0209db0e57810010a5c9cf6075fa287c08e48837020c8135038ec3c9a0800852e428802ef81576883a132d0a5e4f8aa32d819ac0d4e04ed872bc3e3a1cf61d7f08ee429723ffd143e0472422a81205165e6eda1a760fff4f88a2cd87d742b990aa03eba3d1a7b263dd21c330f8107c210cdc9f053db31eed4f7c235f9152c0cb6034a8abb82d421aa51aac8cb6065d819681a5c1997055da15282dac10013dda8d7e4360232d819760cf7069301a5419741ee6103508ee431623ffd275e60820d5c982a465d97698200214b90b508abb455d21550085204ca4264214e0171c05b54c15054c8200216a10cdc8cdf465b032ec19ee0695065d01ab810349c33055da2ae90aa804293a3504004f4e874cc3d6e1ec10f57a19b93d7c337e08008d7e4360232d819760695065d01ab810349c3336191ea80f57a35f90d808cb6065d81a540d5c7ab61ffe93af27131c330f5522a5c55dc16a1386670d20b50866e466fa32d8197606950357070cc1576992a054b85b58200216a10d528d56465b032ec0cb40d5a0697070cc15768aba4c95015480b6a8a97103504004297216a10c5885e902f502f580c6c0e9b07dd02d5816b60c5e0318815e80fa29e22420102a583c500fcf4f3621aa91aac865c065d834d80cd81a0b420c875541d7e8a1f08e504004477214b91ffe9e40420d0106408741d55075fa287c08e48cd6466ba3369196c065c065f019b819ec0688068d034ec0d720d1706b7833ec1a5e0481460d82639156c8b3b02a802d3927dc861c0533014d8088a0494027c025fd09dc14121ffe9d24434d234d9196c065c0334019b81a760cd70f1981691340e74d211dc852e47ffa165809028b3b0eaa82d3927dc8ebf429c1a02829721440177c1d2b055da75c0e92410010a5c8fff4f0303f3d0caa051005df0784410348552055d26f890d2a884e065b034ec2ba423b91ffe865a465d232d8197606a9066f82d3d169c859627e304004477214b91ffe8c460ed7877a81034865a465ba32e9196c065c065d833580d3406a9034f0337c15ac85960240a2cec3aaa0b4e49f723afd0a7066360800852e42a9076ec3bb29dcb4337233793aaa0cb6032e03afd19ac069e050f811c5084c15d20800852e47ffa2b59169e869a469b214e0196c065c069d8335c0ae884263a6b08ee429723ffd0b2c0481459d8221c3aaa0b4e457323afd14cc0d3f423001261197c33be11dc8fff4354a1aa9196c065c0337034ec1a6c0574456b2221c9464100111dc9d5442a9076710d528d56465b032ec0cdc0d3b0336015d1110e04260240a245c3aaa08df1d7f08ee47ffa76283b208ace048d82ad909028695459d832d81a762b9a11dc8fff42d226eec16761d7a09030400429723ffd0cdc8cde465b0197019ac0695034f02ad90ae88ace021302d3d0a7074d611dc852e47ffa246c12340917043b82d3d14cc05383adf127c0d2d04004eaa83afd08e48cd6466ba3369196c065c065f01a201a340d3b035c819e41a2e0d6f067d815d10c380c1b0427010982f48850504ef09ee846d1bf98200223b91ffe881a432d232dd19748cb6032e032ec19ac06a9033481a7819be1d3f459d82cd80902891709c91d348477214b91ffe85a445a724fb9123605380240a125008e21bf91d7f08ee431623ffd163c0b1f0b49083a065d834b855dc10010834083604cb2649455dc6808340e4fba152c682e13dc12c211dc862c47ffa2c78163e0fb702d226b38e19c16d5171c132211dc852e452f218b10900051205130289c0a280722073f81d040ed80f5e03da83db81ede0f7703de023d811f406300e302158439cc8510050f81ef90eb4865902bd1cf882e88c3a8968072bc14bc84a2093d063c027708700438121b201b2e06d206dd1bcc858d9cbd832d232d81a9c06a934ff0a5e4e58a72dc0f7c865904ed9cdf857b058487ff070cd0bbc0d5a46afa32d80cc00cd6034083598197e05f102bd072e408008a5e4e5ea2c6c0eb48f674238a11c9118e0454040d220dc115c1abc43ce217d80a3c0c270603267c4ce146da0377006024dee13b887ffa16247b3c14b91ffe86550e26229dd2dc4356a38d21cad39430d9a482e1bc5829723ffd0caa0a77468fa1a45196c0cbb06ad033e81af41c4b2f710a5e43df219641ffe85783931047142392213c106e206a25a01bfb4e3e87241196c065a0e3a0722c265433581a4c06950239264b055dc16a138188cb6033281a641a760d5a055f816d50ba4097704bd01750088c15d238dc8cb6032d071d0132c84ac078d217d835466a5619f6867e465f0198019b4069833c505a8467b81a54132c8b8e15770a5e47ffa162038c2075a458b81ef90cb25bba0b183ffe0a5c8a5e47ffa1ec938908ca6032c81ef90a200a77468fa1a45196c0cbb06ad033e81af417b84e2602c5ce25c51dc2d4416a135cc85c6189d052e47ffa15e437f01c4042880287c37f61efa0a5c8fff4e1ba1954177c0a774d7321a453056612e0f7c9bfb4e190f678c9505b58ded85a882d426fb438141c0c465b03568383405b542a502aed0d2c8d2f434c21970197c066006670345c19b4067e0be1011c9132c84ae08b304004ccba2a981a5e86984df1232f80cc0097a066d019f810348472441b8996866b01a54cf1410010b5085dc02ef016d51ab48cb6066b01a5408e2847244638206908380550156d1bf90eb505c6132d0b1b2d210a5e47ffa1620162e058c03df257cc3ad41118575c6e782d442d39166c3d9e0b50865a465fa32d80cc0069506af86f8c0b6a85de33e505dc30f904ca4c928aba8ddc06da00c0490714bb0174882ef017702dac6c24379886d2436aa1b201b360700038881c309dc4231c08c46dda09148a5a0c8104014477a6670276a089a422626c2c2454363d1b2c86c806cb81c241c4c4ee225e89b6d099d04014ade05a987ffa2bbc166c16923760316a17d44a76167616922fbe27ba0b528602460322eb8bf341c010e0486c806cb81c241c360e2603012301918ae8c564647129d82d4a316918ae8c56461301844961c2e780ba0281e080084724238a22b8cc341a050d048cb6032e019680cdc0cd732670d8f46cd21b201b360e07261f043811350c5a47ffa2cfc36d00602460325d211c36870e436401b280e000711037e037f82770175002bf219202cd457d03b142e584b7c666040d43ad932663cea08c411c6277a10060b38161a0a8489fa429504f08200a16a512ce04b4274d135e091512af0a1824bb0cecc5bb87574100111dc8867021a84d58da9878182d4235f90d808cb6065d833dc0d5c1b364265226590e3c897727fd07200a03a6cd919761a461ffe8619059b016a10c588fff464303058d68411549dd418b118de8d7e465b035b81aee0c1e189d09964256010010b50899642652255c12ee097636610cba067d01ab8132c84ac365b08772f071aed0b6b05fc09cb16a40a5d05a84d7705b582daa31bd0d5c8cbb0d8105a84354a6b806ab423b90a5c86a94356232d80cc0066e034905020240c23b90a5c862c47ffa24bc0a5016ad0b4b095a0d7385b585c7012b80ab884291035048144978a7782a90aba843f0223820ac36dd25e20dba46dda365c1b36070207139af9871393b88477a36dc2122674a3328226a0af02d3a0a8486c81bcd1074277106e50374979282d4233dd19f68cb6065f035681af619f80b6b1aea08010d5f440d2198065fc26590994895704bd081a82d423db81eee1407468fa1a45196c0cbb06ad033e81af405b5426522e9c313423b90b50862c47ffa2c78163e0fb707df816950b6a99460d5319e40b530400440d2255c106e0f260793868803ca418b11afc0d8e064f8c6f865d8cba829721e15143e3aee28a8335e11dc862c428a8269c78d4295832045ebc32503c5e0ac02b6e20b61aba136c99fd180d0d5a4cd586ae8477218b11ffe8480047b018c0d43410050b528a8e054781f010bec68aa11de8c5a4220815e8180c8709438521b200d940db7037c866710b240b270add044102bd030190e188d9b036a889a8218081a844ba1c311b361b5620d298f006cb81c08838c15e07ffc501d0d208692432e019801a9e06ac05978b4f8d3106e882d4218b11ffe84310cd68678d19ae866c466d2336d0cb80cbb065f019801ade0d56069781af8169e8abb4627232180b8a307a0af404410add056e437ca1b281b4c226a0d900d970371036580e044f16136c902449658dcf8d0704fc8d0807118d070684011de8a5e462d236dc1bac07110cce01901099c8dc746cb81bd00a848a56052d013c00914845e13ef04014477a297918b4851e0258868bd0d9406e60374026dd09b2886e028c0134517ee04c205ffa4f00266416a51b8c070a0266217605ffc15e808825e4e0b3050320dc48dc6436401b280dca06e8026884d982d4211c919ac8cda466da32d8197c066006ad034bc0d7c05b545db02ae9174c189a0e0086c8037104ce86eda1b281b8c133a0b50862c42f482f582b5423b91ffe8b36059d866609c9423b908e48471422a81250240c4f1838541001335a19c408e30cb6302505a84316218100c0a1896316e3ffe091811660a942aee0e12870a470b21b200d940d9706eb0376c1c3c09fa4314a1884278432f866d467642df46780157499c815770fff434aa34b9196c0cbb033703558cd1c1c010e0486c806cb81c241c4c10240c030dde0a1505a847ffa16d51ab486ae465b032ec19be0578334d04004239211c508380428103519b91fff05a94384a1c290d9006ca03800376c0b7c84b6314b05790cd68665d0d2a8d2e4697a32d819760cbe03370355819b4668e0cb48cba465b032ec19be669a088205f6136f0fff466b01aa432322d3e08028d8f037281ba4082a84d02e0908ef452f224fc0942122a08aa120608008fff42bc984f852f21b490da886c8036601c441bd465aa092811c609d004e90f1905a945e7a16f92eca1c1a118c206a0dca06e92edb0ddf437821b281b2e06e60375176d8cbb197986eb0377813be14220a5c84e904ab176c867ba33ed196c0cbe032d019b819b464ce0a5c8fff451b016580874247a2048150a0d901b4a0b50862c47ffa15e432b419514318064bc0c4c8c4e45d303079157497f11adf05a84ca8a1d69325e0626462722e9c174c1943157508ee431623ffd328a1931458f02c7c0e9205a44354a62d5196c356a11dc88ff31490d2f434c232f80cc00cda033f011c913d4132613bc27ae1aee86be465b019800cb4066e066d811c92f7c11c61ffe857931db0d7b465f034bcc9541001083815321ffe8578317b052e428881440757419f90cc01a620d2a8d2f465b032f80cd00cda02340471852f228f808bc13fa270e2d3a1ffe8d774c5e0d7a823aa5148848c10050e008e0743640366c0da406e206cd022690898899b49db04ce830c83ffd166c05550b090daf06dd0389811cc90240320211a814ac048a451f183a83802381d0d900d9b29030b360b0905a9462d217b017b41802231c45560a5c98ea1fff052e47ffa63891a5c985c465d828781aac0b4f45a721654c65c10010a5c85a847ffa2ae915768aa602aa02e98152c0e8f0c1506169103498b5050f01969169e8cb602ca835b81aee0c1e0c49062c434aa1a591a5e8cb6032e032f81afc0d6f06bd831bd183c62fa0b2a4b52193418920aa22aea196c0cbb06ab02d3d169c859602ca98aa8200216a10d528d56465b032ec0cb40d2e30a5062c47ff019302fd423b90c588fff4337035f8971c185427f4100108100409020501ca130e6187b0c259849852f218b118b48626462721324186c0c2f030501d911dac8c6f43208305c0ed288bb028f012c409fc8dda46eda1b200d940db703888379c256810240320229582a1430bc2c3461787ffc2a9855d418b11ffe8d5a4357232d8197606a90360186b831623ffd0d2a8d2e465b032ec1afc0d5605a7a2d390b2a4a1a080085a847ffa2a1c0a8807c1455b234b919760d5605a7a4d745a7418b130163ffe080085a842aa02e9810348626432d232d86bbc612c0b6a8bb6055d22aed0aa80a961035054a05dd0abb82d423ffd0b6a8bb6055301864157486954697232d8197616b346ab016545a7c1528c08c29790e00870243640365c1bcc0dba095a0542855301864157492d20c4d052e43d3214443acc32ec697423b90c588fff46ad21ab9196c0cbb03548337c0d800b4f45a7216580b2a4b8e0b5086a946ab232d819760d5a06bd016d5176c061a0c4d06a928f5052e431623ffd0caa0bba055da1a551a5c8d2f465b032ec197c0d7e06ab035ec169e8b4e431321654995c1630162e3b1e15de3ffe2e1c206a2fba14ba11dc88ef47ffa16500b2c09260240a249c2454197034b416a11afc86c0465b032ec19ee06ae02daa1778be6c4a5862d417242df45d44336410a42654221c08c05c4a1ab48cb60d630cd7432e0d17828d09a7852f23ffd167e0c27062ba1c390d940ddb037e037f809fc92c2057fa28f82cd45e1c67bc256c4cb42cec575c23b90a5c862c47ffa15a10ad4891b02ca85d70240c16a112b604f642e009968200223b9115c0456040d21180240c16a12f0a265a1ffe94210fa9099f134f0fff4717a2c6839a4165432345e98297414a414ae048a4278011784fd410010b5084a42f390510050f8ec782d421329131c85c20961045908e5052e460b828dc323410010b50894704c70764881213b8836406f88320216f92b74389a2ec82b6e09a013960b7c8bf717ff0e2746cd8dbb86eb0377813be283e0d94377e26d416fa0d901b8a196c19ba0c982bae2ed80bbb0b6b052e42f8028e826ac3ffd1df68b1a0eab0fff47e322c683af43ffd1f368b1a1d6f040142108108827f410010a5c85a8425301da50ecc851a13d704d009c905a844cb217404c741b009d7c1339256094200dc906c80e010c06437ca1b2838544fbc6ab44b2c70dc1aa45a7432d819ac11c60a5031be1034865a465d232d8197606a9036004ebca3d41e2912ac1e92259e2d3e0b528c5a430901840835c23bd14bc891f02490542862d2315d18ac92bf4308019400e04864046cb8e26862ba4afd184e0612038021b201b7e06e2025c04ce8b97a386d1c3e86c803660363c0e005c4e0b528c5a462b24afd0ca00bae038021c050d9006ca037101c2020162fea11dc852e4316232e919760cdf03600120518de8a360293170e8477a31690b240b2615f506e4278b08ee4337019d828fe12060a5c865a465d232d819760d1f0360169e84c38188428442e5825c4100509cc885709cb04014b7c051611c36871043640366c1b1e0db62de3040143802381d0d900d9b06d78366808ea8476446b135f897905bad1cce56d22dc28e5e2c6f0cf7433e232d80cb80688068b8277827b432d868fc100511de95f24437021bc103c09070b6205b2c268c04754a2484b251c3c8d9706d396cf840d232d832d429792d9889da089516901c7507004380a1b200d940daf06d7011b023ac27f8b5fc315d18ac861003100640852f2276cb08c16a518ae8c564964a18480e2285be4364017640dc44bd20b5086a006ad02bd80b6a8aa625170c6f496986a98297212e80a48052e428d02558131c8cf7467d232d819760d7e034884ebc53bc3ff80fd4073007bb01f94287a16940af9258c895a4100514bc8c5a42a096858200a297918b48ffe0b3c81fa80e600f7603f2812882be486560657819010e228e264713a1b201b2e0d9b06d7836581b764f6e080288ef452f219642cce16374437021bc1cbc0e6702510276c089486d246d3a1b201b2e0700285904014477a14b914bc85a9462d23ffd0a2c0a2e0517814600f720f7b0242031dc283e04a204ed815091bcc86f443640365c0dac06e90380038680db20e1e0a2c011d518ac8f4f431121ed1117e046c430b017640b120856027202cd80aa007964587a12e80a484a1214bc95b40a1e83159094458b61b748dbb46cb8366c0e04508e14bc85a9462d257c90bd80bda02dc018e813b6160145ffa27f80e1286c8070d062283872387d0d9406cc037001bf00dc80afb4267222ec25c41c01261886c825f704014477a297910dc086f072f0399c1c7e84a2022521b491b4e86c806cb81c001c3c516214bc85a9462d256d02be885ec05ed01eb117fe84a2070b257351b2e1b6614bc84a2099093cc8af3857ad179c0f0e078381d94aecc3ff80ef407ca07df15e487ff039dd179c3a7e14bc85a947ff05765179c0bc602f301fa80e600f7603f295cf852f216a51ffc0e3a03c101e250f100f1605e381780094413210b7d08ef423aa11d911ac046a045b84d98245410050b528daf436d21b200d980d8f037204bd1099c898604c393b186cb87028477a31690a2c0a2f283312770e0105a9462d2303c1d8c943d18af0c2718af04004477214b90b50862c47ffa19680cc206680337019d819ec0685069d835680d6006b906bf036382a9e86aa4356219700cc00ce60341034d81ade0d8703490557c2ae80481428e024792af60c6f459d0293c0bf20c9f453ba2bad137e8ba60214827fc0b6a897e440d22f7ca92c16a10be009ae456ba191913d40b8e0c1d04004297216a10c588fff459d8293828fe95620637a28e80be009ae456ba20e8171c081a4214147382d4217e42aa4327e11dc85a8431623ffd0b2a05960a0584e0818de848142fc8327d28fe8aeb44dfa2c1ca41c23b90c588fff4a3d25501166c05a642ca8165828160c6f4240a17e4193e858028ff04004477214b90c588fff4a8d24f6516760b3a09c10120518de941102f8054941034897602c6021780aa414be421521970119c8690050b8149053bc100112ae09ae4683a1a11197c0660033a034e8123c841c15af08ee4297218b11ffe94ec45270297c0a480a4f0a058120518760c6f42d3217c029fa0ad7456b22b7c0ae454160cb8335e080085a842ac81528152c05b5440d225ec2eac10010b508d37434e234e919760cbe0330019e80ce806c50342024790c8c89ae42e3027a8a64c100111dc852e42d4218b11ffe948f0240a16580a3805a6459d031bd0be014b30a5f219700d200a774a64234dd0d388d3a465d832f80cc0067a033a01b140d08091e4323226b90b8c09e6041b895f8200216a115ae8ad642a502a580ae405b5440d225ec4dfc333819cc0682069b0361c123c89ae456ba1919107609ea08b1052e4a4e8247919cc8ce7433a219d50cb80cbb065f019800d2006b8068381a700d8c0a7744d722b5d0c8c850e05c7860e8297216a111bc0455022b029dd0d20865c033c81a081b0e09ae4323217184afc16a10c588fff459d851fd0b4c85950637a17e4193e89bf4575a14080ba8187a0dc40d9a27490fff459d8498852f22fac0a4226da1ffe8b4e459d947685dd941287ffa2d3d26e62d3a0c58946e1fff0d970de905a942db146c8a3004d3ca34c31690c700be6284505a847ffa5180275e05a64354a32d81a760d5a28b305a846bfa1b010cb80cbb034f01ab827b42bae0b528c564a1f8c578224844c832e0339848f4100508ec8475422d0235820ac4afc30143ffd0e52858a0e6b05a94388a1c490d9006ca070d836b818ac8c574236218480c4216fa08028e1b438821b201b360d8f06db836d825684f6e080288ef42288114823a41c251c2c86c806cb81c441c3c4b261ffe9426075da2c687db43ffd162c058a1d8f0e2725930bfa17ff0b1a1d7506cc1c3f052e450f8144014360eb647bf23ce9184e08bb062ba27e90e1c86ca1bb70bb70b6b08ee4297218b10a380a3a26ab0614192d052e45270293c9ad4147053bc23b90a5c862c45130289c53bc23b90a5c862c49fe8fff825605b589f52168016760b3a0240a31bd0a38091e42f8026b92100095708b10b3b09030599192d0cbb0cd905a84316217a817ac2baa11dc852e431623ffd0b4c859502cb031bd09028a4f02fc826fd0930908904bb08cf899312bb82fc05b58297216a10c588fff42d32165418de85f90527826fd21120c9f45d3861e89b804d180802934e2577069114ef0b970b7d06ca0dd112f449d504ce85c385f282f70305832344ee470b43ffd166c3e7a157c932a054d84158463881a86cb8dc78603246c8301420f89d9429790942044011350857082b05be425a84158297218b11ffe8ca7032a0c6f8200a16a512cc04b202df2131020ac100525e884ce44c30259c20ac16a11ffc0d2e035902ae9156c85c1177f06954697a32d8197c066e066d138782972237d08e4850c08d10cb6065d819b81afc0d5605a7a4e085a7423b908e48471424601258240c23b90c588fff459d82ce809028b2e18df0fff459d82ce82680135a169f0bc702f005be824a0466859d135a86cd241701b1e8d9643640365c1c360e26259307024990a365c1b744ad208028db746dd21b201b2e0daf06cb12bb845d041583640db787ffa1670166e08ee431623ffd0b2c05950240a31bd0ce286600d850b4e4940858582ca8c6f89a3011d5264c846906dba4a9c0d900e1b25930daf46db21b201b360711038812c98477218b11ffe86a94355232d80cb8066e06bf034d809028c6f45970568852f216a513b412f4426721809096a4bf2190c0c9a18df05a942af22af90aac4b2a11de8475423b211a4950432d86a3c100511de870043812381d0d900d9706cd836bc1b740d9a023aa11d9116e08ba0245211a420ac1924523416a50dc407092603040143802381d0d900d9b06d781b881b34047642672108020ac30190c0492f4426722e580bb016fa08028daf0371011d508584bd214bc89db24ed0a5e44ed099b82510a5e8364070987ffa2cd825ca9090169d0709470b21b201b2e070003888387895843ffd166c2b9a0902859e18df08ee429723ffd1274093b0903127d169d0662034a92ce831623ffd1a760d7e057322ce8637c32d86bf434bd197c35ee13b6297a1976355a156c855a45df043283640711854d05be82d4a316918ae8c56430801848251e190218b4861003240aff82d4a315d18ac8612252f1125082b0a77452704818245210551b748d971b2d08ef452f224f80940122a253e316a18b48709470b21b201b2e070003888387894b423bd0e228e2743640366c1b5e0dbb251d08b709150c56494d8194032042c5c7ffc16a518ae8c56460f82eb82df4315d25260c8e0c8105a9462ba31590b920c3f0b7d048a445b847682cb0481831623ffd1a8e0d7e02c222cdc637c28fc32041a990a0a86601a3d127d1a8f058542c2230d8233432d8354c197069b440910e22911548d721b206d7c100511de9261438021c091c0e86c806cb8366c0da40daf0384836e81b34044c444d230190c048bdb05f7842c8883c10051ffe91ac490b8445422aa107106032180917b60bef08d9042181efe8f2e4577849090da48da646d3a1b200d940d9706c7837581bb606d9020aa4894247c08ba11cd044c444d222180870429611de8a5e42d4a31690da48da6436a21b200d9406cc06db81bc41c1c0dea0245211a8093404f002a121924148c8bee44b7011700b9227ee122c045a023b2162024388cb6033101a54236a10ca11dc866e069d81205088a15d2080288ee4477a3ffd231c0c06430122f6c17de10b246cb81b380db20dc706eb81bc01bec11ae084303cb923640f7f4577847a110ac08d60234811310f5087c14369245f4166c06c803fb02b991b6e0feb034f212291fd4065c048b03f9c19bc0fdb42228481852f216a508ea88e642c4046f8089886d2436a21b200d980db706df01bc81c1e0dea08e62474914b40bfa45d78176042dc297918b48542449ba19240ca2190211de8a5e42d4a316909148491045b0150913be065205fd2296d175c05d80a13040144430215c0ae8899b069da3c19196c069502ad22ef816363e6e0b528c5a45f382fa8835c1005233223be080288ef47ed21fc91fcc87f447f523fad0fec915a48c7030190c048bdb05f7842c91b2e06d908c821c451c4e86c806cd81b481b76044c444d22158881443fc23101ea20802870c4860a366c10ac06d508990bef0843042c91e5c8d97036c8371c1bec117d023aa1620892410051ffe8b3f042b011a40858085a022621f0515ee099b07ef21b49166c07f0478321b2009740dee06ff81fb90ac00b3e07f723f7d0fe28fef43ff01fe11ff607f947fd01fe90ff80ff71fed111508aa830190c048bdb229304014477a1c251c2c870c43640365c1b360d8f06db81b640daa442611de8a5e42d4a31691ffe8bef084303cb922608d9703688369c0de8044c444d2221808928438049b015090c92064045fb016f917ce429e0db244aa11de86d106d3811310932112608028d96020aa44910b1008ba08ed08ee4297218b11ffe85780846a1a551a5c8cb6065d819b81a760d7e06ab043842ba4100511de871147132389d0d900d9706cd81b481b5e0d9606dd8113111348415420f021ec11cc84990915088e047321240245423b90a5c862c47ffa42390d2a8d2e465b032ec0cdc0d3b06a3835f81aac10d9446b04304180c860245ed8421817de10b247972365c0db2047542c4043390af004450573212051674093b0637a1950165c2d3e1ffe90a2030122fbc21988d9706d381131110c0576459b07c187ffa15e02ba410051ffe8d96036c81055211608ba0473222fc0f828b360b0b08ef4384a38590e1886c806cb8366c1b6e06d9036a823990898889a424802238245423bd1ffe8da706dd01131113488860447010e00914844007bfa2bbc0ad485744847869a8200a23bd0e128e16438621b201b2e0d9b06c7836dc0db206d5020aa2269083c087b0473211a824541aa5196c34ee21160fff42bc0ab687ffa16243e0c14b90a4804ba137f05a9462d22fdc0bf805be45f3064082972146812ac26ba0898889a4447810f820ac16a5180c860242fa02fdc2df416a50bc805e10b7d05a9462d230190c0485f405f5816f917ec190211de8a5e46d3836e80de80e16022622269180c887f04d781229126c150a1b36381e1976337e080285a944c30261c209204ce42f2816f90e0087024703a1b201b2e0d9b06e7837381b344106080286e246e321b200d940d8f037281ba0082a84d1021f04d88477a297918b486e246e32371d0d9006ca06cb836dc0dd2071103740369c0de8102008120150914ae052c02452190110fe0beb0225213884db4297918b48cae032c06408477a297918b485200290814f0091486404224017f04e7410050b5284c10261010550b7c843e0259017d0089484e109b5040142d4a1339133684b204b301304098405be420aa381d1b36366a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17584 21679 == pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17584 21679 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 2 (by decide))), (sz.lift (by decide) (m.bitC 23 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107)) (b8 : f 8 = false) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 79, 84, 136, 145, 184, 206, 213, 214] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106 b107
