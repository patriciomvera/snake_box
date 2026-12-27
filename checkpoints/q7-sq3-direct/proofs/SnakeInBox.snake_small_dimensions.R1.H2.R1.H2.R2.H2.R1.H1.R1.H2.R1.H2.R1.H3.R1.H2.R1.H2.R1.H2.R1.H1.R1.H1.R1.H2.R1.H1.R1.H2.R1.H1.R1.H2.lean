import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))))) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114908697043081)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945329673)))) (.fork (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979))) (.fork (leaf 1812094987) (.fork (leaf 6107127819) (leaf 6107389979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 127005338443943))) (.fork (leaf 127005875314855) (.fork (leaf 127005338427527) (leaf 127005875298439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 1466419) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530505150469) (leaf 97926681115943860034904130)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 136617030250594996665729156) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137220976660575446774595718)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 128106595147913) (leaf 128106595131529)))) (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271347279) (leaf 52232238784527)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 117112149942421)))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 134705007206549) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426915254295)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208785445) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205353373736))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4260111)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417)))) (.fork (.fork (leaf 4260185) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4260207) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff8a7ee544f4287039981d3e077aa7930ffe273ba313ca7d0d3ec2a2410dd9cad550cca8868726073583a1ea15539dd189e53e86a1c150f4971f50921ffece7769f422c1892c81dc69cee8c4f29f42e55910d61d52a22253f702f1039f80eb8078603e301fe0a1e63efea8488e6f47ffb39dda7d08b06472953f72a0f21cc81dec0f8707cbd31ea88894fdca82c8725039481cf81d0c50f31cdd53f72a07a3a581e0c0f0e078b9458e9f8c3ffd9ceed3e8458314fdca7ea540547f381dc9a2c74632a7ee540228b1d3fea88894fdc1fbc50f30fbd0fff673bb4fa1160c53f728c603b7e9f8c3ff89dc01fca1ffece7769f422c1a8a943ffd9ceed3e8458314636897539dd189e53e86522953a87ff14f710948072a03a501de00ef2078203c283c3d0f14533c1df50ffe29e8239ac1d4c077c07bb83de80fa40faa07d721f64a6783e6e1ffc53c44287039981d3e077a07c301f141f1e87ca2888943cc3df4295d1ffc4e7769d503fdc0e800ebb03f883fb8a6ee077069dba1430a23c295d1ffc5348429a042d919b68cde465b032ec19ec0d6e035613d4ca23d3b80a74285e2073f01d700f0c07c603fc14cf07dfd4e650c080e8703b003c581f2c07f9299e07e2a9c8a1cf00eb20f0607c383f781fce533c0fbd537729bd94e280ed20772074783b7e89754dfd0e640e9e03a803bd81f1c0f9702962275ca2224ff71efd5372474303afca2c7463611ec890e03a214dc8727c295d1ffece77449f8286a9a44100514ae852c47ffb39dd189e0cab29ab229980a184afd29b0a206c0870072603962275a6f5544447cd0535b439281cf89baa1ce2a222518d445303adca02a3a5ea690d3514394839580e93458e7c50534d445301c968b1d4d28a2c6873ea67b0eb7299e075487ff14104a6768438039281ca40e640e77039f01d011d0c0e6e6888d0d587ff14734a6668e56077b03c1c0f10d18da5e10ffe299601f85086c086b07ff14bd83b8431999dc05322463d039fca31a10aa076fb4bd909854bd6a62284c2298d14c75a3dc3dfaa31a52f60747d12e847b34444121c0e6f68f20295d1ffece774655d2f7847b2295d0a588fff673ba32aca22252fc44eb14c15121c52f81cdf51112980a1d409f0c3dfaa222518d297a83a3ca19c3b5ea2220f26439601e42973539f895201ce6a5dd478ea5e24f0203f0146a47dd410da97743ff81cad476e1ffc5111297283cb91e54072c03c801e580e99435614ae8ffe07ffb39dd1956486525ec148d00e82075e03e401fc81fde0f6747ed21610a4720fcf45470295d0a588ffe07ffb39dd19564bdf29542271c14ec04e807a3210a414ae8fff673ba32ac72a608ee4477a231c115e0c6668888216c086411c746c3a1b151b1c86c403630363c1bf407020388836d81bee071e1ca4018f90c93496e14ae852c47ff14444435c0429042d810c8238ec37a06c3a1b151b1c86ca436201b181b1e0d9606cf81b640dc80dfa038101c441b6c070606e3037dc0e1852814273013941e8c8f57451b0111408a4889b0eef26d8847b2295d0a5885a6463323ff81ffece7746559444472a608ee4477a231c115e3948031f21924a4b60f46451b0111439980452536c2226c0938099607abaf4c9395485d4055301708720a0aff42dc218943dd411e914ae85a6431923ff81ffece77465594444132e26a4465d8155819bc0d27035e018d90a300a6b451f812580900848a136c2427d1136089f07aba2aed84b40be743dd22d7c0c4c83aa14ae8fff673ba313c1957245614ae8fff673ba313c19564ee0248a8295d0a5885a6463323ffd9cee8cab2888947a40ad851ee0855147d10bcc0bce05e7817a01d7405b207e722a3808524344442d810c81b0e86c5436201b181bf4071406dd81ba01bbe0abb42ae264350c048445044f811100b2005d4053781e8909c426d8427306c181eac84941ca98e41497dc88ee43dca30bda034295d1ffece774627832ac9bc346b20a58d11103a803e3813af3eb611ecd1110487039fc0e72bf0f9cfd040147ff126e0a3ba881b28eb074187ff147611dec0f0728cf078887ff01f8514ae8fff673ba313c19560f7e23d701f80a2c83eea14ae85a6463323ff81ffece77465582db8181c0608031d031d818ee074403b081ff1a31a10aa03b9210a49b9c079865ec03f6d1f8c8a5747ffb39dd1956511102b613734911e1fa6a2220fba43ab50f3852ba3ffd9cee8c4f06559444499f0ce7e02b403c991d552e1e0802852c42d323ffd9cee894e04a7812a009520e96078703c5c0ec88b0604eb92f11086c3bee7cd03e2a23cb91fb8a3020a5747ffb39dd1956511123f8143cc7dd54444155c50f302962275c14aece7768b2a13080a183566052ba14b11ffece774627832aca2224de142c0016041f76d08644a38139409cc07a864b10f3ba888ccf5856bcde1852ba3ffd127e0a66029a042d919b68cde4338232d819760cbf067b035b80d580d7b28a8af8a8747d453d8fdc3b7e9bfe512b4261144b97cd04e776888943548f5c513365d2a2b5c40e2250a673ba313ca222174c5278810a41b0e8d8e535201b101b1e0f3b46fd01c42666c295d1ffece774655810a57ded44440ec850c21daf0a5747ffb39dd189e0cab288890958a23a076543b212d680ed8cbb123ef48e98a2294444a00e5113052ba3ffd9cee8cab288891fc07dd43c9996b48a5742d323ff81ffe8a7b05b7839a80ea40ef703de03e981f5607d607d7a1f681f6c50ff449fc80a82962275c0f9c8a5747ffb39dd189e0cab043583b59160c4a909ba3047a452ba18c91ffed0d5450f0287c0a20073103a701de01eee07c403e4823e8a1c4893f47ab50e0021b0f1f852ba14b113ae056c25aa8471d22d80429136d0907909cc3cde0b4a886b286722d6c1cf60eb6085550078296343251cec0eaf03c0d0c3829621695a18485ae03a103af813af3fde08008a5747ffb39dda14850b72852a10201d1c893f050d504182002295d1ffece774627820381c9c9618049f8295d0a588fff673ba32ac13ae056c25aa9374e5dac42aa7fbc100114ae852c42d2a3ffd9cee8c4f0252812980e50074802d4816b01d8e953a049f8286813ae056c26ef142259bbe842908b60cf5085784a4a098b4ff766f2a15a26ef414b19ceed045073703eed974ac7ae056b880f44be425f104a38e4f040e2250a42ea0295d1ffece774627832ac49e2174f0ba6210a408600d8746c721b210d880d8f036481bc01bf4071006d7837dc1bae4c8823b983ced1ebea6a4428a825581976098e466f033f80d040d27035e033d919eea081465b01970147e0d0f068b093f98700ce2504578e4187b7415b021544fd565aa87388200211e90a588ffe04530229c08a8047e039301d241d3c075203ac03adc1d768ebf280a83a5d13ae501703aa2295d1ffece7746559265d08ec866a466ba3369196c0cbb065f835581aec06a9035d0901496b285680c1a92d54755c3ffda02139de0a588fff673ba2758a01c8b0624cb8754852ba3ffd9cee8cab25e132d68306a3aae14ae85a5431923ffd9cee8cab27fba2d68178c0bc702f20179418d607c625a992d583f3410010b4acfd5429f029f814fe0f7a03e881f6014ae8fff67f4a24fc10d61daa14ae8fff673ba313c19564fdf4557015a89b5acdda2a690a5747ffb39dd189e0cab07cf221ac22d84bb10c1a915d823d2295d0c648fff673ba32ac9f5a858c058d03e1c1fcc4fb127d722c18143405a246a7a1aa5196c0cbb06ab019f00d700429052ba3ffd9cee8cab02b60471d22d80436136d01e511e7e84e65f7b0a5747ffa24fc10d63b6e14ae8fff67c323e5896ac07e867d2a24fe7ce4295d1ffece77465592bf4306a4bc30797b3e6c10d61dc614ae8fff673ba32ac160c1b4f46b721ae10d748cb6065d832fc0cb40cdb03548336825ae0a5747ffb39dd19566ca69e9e8a8e02b513e04847f2d5611ec8a57463323ffd9cee8c4f0655814309eae4b55428882898144e086b03b4ad47097b0486503e121eb90b08116c052ba16999cee842908e3a361d0d9486c406cb01b900dd80dee038612e681554879c42a7013980b7086163f990a5747ffa24fc84892d5614ae8fff673ba32ae283c15b09df84efe27a28295d1ffece77465592a40086c3c9e14aece7742610143010d60a5742d323ffd9cee8cab278101db10f80486525ec10de80f6087e442148471d22d8043202c2086b81b0e86c546c729b682d8a22aa080881b100d8c0d8f03cf240d4180e8c0663860366c1b3e06ec0388836ec1bbe07060392036bc0f52b33905f50e54c4d4888ef465d822bc19bc0686035481af0692a24d4481791c3983d409f642e32074852ba3ffd9cee8cab95214e774627ceed852ba3ffd9cee8c4f049f814d0216c8cdb466f232d819760cf606b701ab09dd8886b97630a5747ffb39dd19564507052ba3ffd9cee8c4f0655821ac915a1db211ec8a57463323ffd9cee8cab058b82c6c163c0b1f063d839dc1cf4075803ad01e081e0e0f8603e903e9c1fbe07f003fa03fa818de4eaa449f814c014cc10b643b72336d0cdc8cde4338232d80cb80cbb065f8357c1adc06be035101a800d580d7b056d03ef99d5007e5648bb2ab08fd047b78f954e8b2752876e82c482a380ad53a5e14ae8fff673ba313c19560fbe42c493a650ad0056a25cbb2aa83f2d3a45151c3e06273ba313c1bf40702038c341e852ba3ffd9cee8cab03f2b2ab25484295d1ffece7745830286821540fbe452ba3ffd9cee8cab273f12a403f2c295d1ffece774627832ac155c056a9a350a5747ff03ffd9c328472049f9299892d44a4f26ed9247c14ae8ffe271d2285c9cc007fc03af01e200f900faf07f7924947fd410050a5885a665ee93935129c094f0254012a40e920e96077b01df01e0c0786078703c5813ae46ff8dfb4dec25489259897c049632556929409290437103ee014b113ae0fc742b612d540fd48fff65eda1609da243ff89c6c4e2a65f0075e829623ff81dec0f0e03c423c5c1e34bf1a03ba22ef813ac3f2c893b0ffe26f6138801e5c84360fc3047a452ba18c90a4405214b93437125ee92a4492cc4aad248e01f726ee43ff89252852c4633337e49c108c7b07d381fc01fd4076e47df21fd90b12065902ef0ea09f8f52a490a58865926f8137809c00858802c50ed7a6fea3f1910d61dca9bdc0ed7473781f39f7343bd81e0e0f0e078b83c697e340efb43b2216266f7497c10ad81f820bbc10aa893b0ffe23810fef8395039ac1d0e0739456bcdd9839501d281dee4b991dcf0aae9b6742441efd4dae0efd0fff65aac2baa5ed07998394c4eda68e91c08200a10381cfe4d2b0e73052c65ce0e5787ffb2d56256c3dec1f3e8ad79b6704361f8d08f6452ba2a380b08437a08e3a361d1b1c86c406c78367c0e040daf02ba215d9165408af0244a23bd72a684e5027301eb11e8e889b02228452a6d6a1ca80e940ef703c112d5477d5369d14f60e6b075301f4896aa3e6e080285a66695a15000a820542054301cd81d4e0fa703e72295d9b2c8a1a028603b5910dc1e4a0a58cd674537832b80cb01011471d238ed1c7e86c40363036581bdc0dfa038301b600852086b076b3094597b007d066bf01610555423d914ae85d405fd02fec0aa8055c4e942754416540590044f83ce90912b34c0273012501e9eb95325f7223b9185e08c715fd042926aa1094514ae886b0ee703b591e74cbd82432813980fa08f5e5ca9823bd115e052c42c209acdd4dc295d0ba80bbf02aa01e4910d60ed65cd0121940fa08f5e669d03ce909cc269c1ca991aa0367ca04c467d219780d720c5a431621828185f23160a5885f10222828d815768dfa46fda37f90d8806c6036481c541c8c060252e233f2852bb34691434050c2690a511897364d220747cb5a8a224b5a839603ca81e4cc243436532da51b2d212611ec8c66667c22c6c163e0e7a03ad03ef9151c043602d323ca999f811c748b6021ac1b0e86ca43b721b101b2c4bd806f7037e80e04070c07eb22aa90ab8aafc2365058902c201db997b03f5a99e04cf1267983c991d552d6a086c074c96ab4b9b0e590401447b21308989285d42667221dc10f60e6f480f2176472be0a8e0384a1c290d8806c606cf837e80e0c0724055da17c44b568e5b43248fc940852055405530393d97b048652632873aa6414ccc86fbcc88852ba14b11d540429262003b5d7278255612d7880f4128e174c50388361d1b1c86c406c78367c1bf40710038a036bc1b8c0df7038f132201e7684e6134e09a9140d80cbb066f0349c0d7824d4665026b900a2a341404c7280c940908c172989047a447b2295d0a588632463323ffd1ebea65f031f219240c6c85180535a28fc14f48a370244a125009008b2602d122cbc89fa3eee0b4c85f125ac218090a940b9f0bc30401447b23199203c87094385238590d8806c606c781c080e0c071e08b6222a8115608ae0547021ac0aa80aa60747a2ba997b005940757218f915fc8c9e15f7047a452ba169509cc269c13522e54c8d50206c1059a32ec11de88ee45af2146019bc0d2704638813114d694ec1ca3033e9092c065e024021ae4091882a22b304c3f073783aa808524c40076ba5d3140e291de08e4fcbe080288f6452ba14b10b4ccbef65ec1219498248877021e021e810f6040a039d2397d4c280a8e02c210bd5472615ad4555210a409cc05ee02a70e54c0b7088ef447721c25115e08c7036212fed1b3e0db70376037e808a484b4055d214e40adc27da080288f642d322a386a5e88aa0455822b81d5c8e9a42c202aa90a9c4bfb02dc218580aec8702470321b100d8c0e3a038aa04d863321c250e148e16436201b181b1e0702038a01c180e3c39489131086b85990a574319218b18a26451446b729a2119760cb6052d0291c1afe263e62b30636a1b88ec682b402b5a5d54169916dd1c0288db25129786cb5a72df47b725e7a90151aac8d5b465b032fc0cd40cbe88cf4bcd096bb9a0832d232e9197c8cb6065d832fc1adc06bc06adc7e3a37e877482614b99826101001972c880f25de12908755c3ff8114c0e9e03ac03adc1d768ebf96b50400423d2101811fd2eae1ffe8b0602c0854d02c3e8ede95314a420e710ffe078781fc41fdc4a311f9f0fff42c083e6c0fbc0e6e03df03efc1df449471f7509d696b504361cdf05f139554b96421b0fbea51887e5820021695971a8a7e25282313c971c907f2a69042923114b8765c42313c086c354a3177437192310a5747ffb2da096f28ca7032a032ac14bc05310533829a88a028bbf02b62367a5bb810da280d2dd5086c3bea0b4a863265b622f18178e05e402f292d4c96b41f9a94624b5a021b0fba8b693f02852ba3ffd92c68cab252ca32ec19bc06a905a3a169196b84b5a0fd1047a52640fff9a03b40ba2558c5a82f881114f5e415a86a5eb95f8e1f0aae052ba3ffd969c893f96970fff65a522c1892923b7a14ae852c657fa13080a1809d707dfa45b0306a4b3f04358ede82b60934825ae4b0e07eba1610435c437a042d8471d086416c5080888aa81b0e86c546c729b6840729035036201b181b1e07a1638601ea91b360d9f06db81bb01bcc071106cf036ec1bbe07060392036bc4bb407b2599c8abc008a48448044f2cfe10a2841ea23f907b8820023ffd165e10ce45a3a15301a9e86a94204a32d819760668066d834ec19ae931e1e5684361f7f0a576564a11c814340509050b0285c92d44af3248c1feb87ff12b9c0ff8075e03c401f201f5e07f207f783cb91ffc49190fc3040142962169918ccc37144a70253c09520ef6078383c381e2e0eef477721dd113ac0bbe04c7a1b791b7c86c40363037781c740dda2565818f9149eaeee0a58851c4be70ffe2547b2ae10948072903a481de81dec077c078303c1c1e1c0788478b03c5c955810aa8dff0ffe2554a14380e640e9e03bc83de81f0e07c847cb12ab086e23e6a1ffe8c4f02c0c81987ff12a801d76075e03f881fc81fde49654627ca84852ba3ffd94e88c4f02860160494b8190f0a9b854e82c30395603b401dc64a3cfc0c77350dc43b1460d65214295d1ffc4a85478301fc592cc8edb428601e5110dc1f7a306b29e21ffc0ff703a001d040ebc0f0f03c403e3c0f900fae07d781fca485d299492d44a7162069140586e2086b1dcd0ffe03fe01d780f1007c807d781fc81fde0ffa43f0afb643b843ffa4b6c295d0a184a4b25299297094848f2f43f1221b83b8c3e6d0ed4886e0f2305a54319218140c0c0b4f05ab11b7878fa1ef910dc1da286e23ede1ffc04a40787b0dc43c652918763c3ff80ad811c765220bae84350ee784358efa99eb09b687754295d9462872903a4926e8323418cb19a98e640922e98ea46a7a32d819b64a32450d49a48a228764852bb2875087007260737b26e8323418cb19a98e640922e98ea43962353d196c0cdb250fa286a50f5269010dc393e937e84c224e50295d94148725075526468319633531cc81245d31d48d4f465b0336c94168a1a848349a4848349f9473501f39323418cb19a98e640922e98ea46a7a32d819b649fc24d249fa852ba286810dc3b5a14aec9e8473b83ef9323418cb19a98e640922e98ea46a7a32d819b649ea450d1907a4d2021b83b75275d0e640f7e4c8d0632c66a63990248ba63a91a9e8cb6066d927689349276214ae8a1a04370769852ba10d81cdc47f00c8d0632c66a63990248ba63a91dae8d4f450d49a68200211e914ae88a7022a01d5193828a1a04370e8e843710a7c747526e19372c99624dd23a7a4dbd1fb648bc1e424dbd14187934295d932c49a16275863a4935c8a1a028606424ccfd268c934433531cc8063a98fda0d4f43b2a32d819b639de71c947df62550e978200211e914aec9474453811501d2e850c1997811d810d63a3a0800847a452ba1014100c0807023e023ec1cae850c2273912a8480a042904358393989ce332f0477a23b992f02b2146bb235dd196c065c06b7096b50cd2260211af0d4f435421aa589688cb6032e032ec1aec0cce136fae63845dc1de81f1ec3710f99040147ff0206c8e021d0686e23fae925c3fea10d61f8a86e23fee2e98843002160361d0d8a8d8e436421b100d8c0d8f0364836a80db20db70372037980e400db606dd81ba01bbe0daf038f0375c202324d210d63efe86e21fea14ae8fff4655c917852ba3ffd7e060ee6449f83f1d2154056c249b90df80f48a2aa080f351d896bae5bc7688cd4e0a58c7314806a28d87bd8472d8e590ffe03fe01d041f5e492821bb0770852ba3ffd127e438f5302a1c791b1e0d8e08e3c501878381fc986e21fda0a58c37104eb0799a129438f821b0fc78627920641ffc483b247f81d780f1007c807d781fc87286c90a63f8396d852ba3ff81ffec905449fc80387ff010d81e5c8ffe23f8121983b8414b10b4c8c6644eb923a516d40b6b031e031e81d7448eb24782295d1ffe893f901b07e04435810d81dbec8660f2d0a57450d480d8200a295d0b4c8fff6459a15000a820a8603e832301127e0a66085b23b5919b68cde4338232d819760cbf06b701ab01af605862467a9014c84c18b118b4c8b94617913dc0e0487b64362011b80e0a2bfa11de88ee44578231c40f815da14aec35803c9214308a0cc86604358ed6831623169731c060a07af211802bb521210ad8086b244a922b5086c1dd208028a5747ffa10a4086c0432042d81d953fd60f2a03cc01e400e98093f08b6010410ad226da0c8d0cd4c67023c6e0c7c901108570c06852ba3ffd0a1848572447b221c747c295d1ffec88b64438772852ba3ffd910c876e449fc866852ba10a4238e916c06c3a36390d9486c406c7836580e28071e0386121bd0a6810b6466da3379196c0cbb067b035b80d58d06e1ffec867136d04044206a269b2433120703b341da590b2b98c496ba196919748cbe465b032ec197e0d6e035e0356c480b20f61ffe856973130401452ba16991ffe894e04a7812a009520e96077b03c1c1e2e0764449fc6fd8386101e877d83f181f7c0a5747ffb1ea908e4093f075503df80852e2ca0c58b98e18b50e6f452ba3ffd10d60e4f449f828680852043603962ef381ffe85690962277f0732033d419a9864681a9e86a84354a32d80cb80cbb033c835d8199c0cef0695834da25fc15a4258890a94d490fff42c002c180b4c8c66640622da816d6063c063d039fc1d7447f01dbf440d2404afc1476b43ff89004074103af01f200fe447f00ee147fc4435839bc1d540f7e07df47eb83b70d4701c9e0e8f0c5da49610ee410aa02b6045b1a8fc40bd8e07096a08e447eb443587e0852ba14323dfc295d8fce850c321347cc0b4b0fff63d791f850b031f820c58b9a618b547df04358fbb8c1ac7c0852ba16950a6010b6466da19b919bc8cb6032e032ec1abe0d6e035f01a880d4006ac056d11f29186c47c516bd0ffe031631f1832242eba73c816960c6486191cd3018d90bd50d6610d71ef68f6e10b68f73086a0793313d18f6e42da49f42405897d0cde4338232ec197e06ac136fb14511af6e69a8f3f1eae0a588ffe04eb87e184358295d8f40c506429a042d919b68cde465b032ec19ed1426320c3c9a0b000429238a8643d0984475b21beb1e5910d63f1a0a588fff443585d31128e203d12f8810c01b0e86c546c721b210d8806c606c781b241b5406d906db8377c1b5e071e06eb840448edc476a079da9a9119760cde085b015a48ee60f5f5ee8bdfd8296211802bb48536238a397582ea09015306a26996593052c63b1a277c08c00a361c8191cc43d443d7d7bd80f6e575f233d9196c0cdb085b3dd1852ba14b10b4c8ffe02730139410d6174c44a3880f40860042c07e301f851e7687a846c3a1b151b1c86c8436201b181b1e06c906d501b641b6e06e40390036d81b7606e806ef836bc0e3c0dd7080891cc5146c100d5ef6113e2396423d90a588c6661c30a7aa27c05a6847b214b118cca6da6390a114014760a3a031f2122511b4427e11ec852c4633229e90a520528031f2f811091285f015b4b0dd4907442aa1bec16997e3804b444ef02e3827cc45b1a12c3ffd0ad23dbe14ae856c10d705b1445541035134d83c6d09c81e3a46781a4a86e23fda86e21d1a86e21ffa1e34bf1a889346f8452ba3ffd194e0cab8d5f0a57429631ad914de053a1f8d240450a180e3a471da1b100d8c06ec06ef91af40b4abe6803b231b61185e05050777a1868186e46a2235411a4916bc8c161369a316931ae4b5e08f48fff625a1144c8a288cbb066f01a641a7c0d4e06bf893510ad2452945559152c0b448b2f059b012018acc8cb606b70315d0c140c17027c0eee852ba139809ca0eeb43bb29ac117ee9a8a14aec6b042860285c1e34c6ab0ec9468c078d23bed0bbc0588893b0efb42ef02c5a24ec35591ab68cb6065f832f825ae970e480a8baa06ab2355d1ab68cb6032e032fc0cd406b6065f04b5c733008ee461f211962d4d19118cf805a5631984b5c480b19fe0b4abe6803b223bed8b348c2f2313918cc480a46636338119f025ae3bce133809b4c5af43ffd0cb48cba465b032ec0d2406a506a7833780d7824d442b4a554a326a32d80cd406a506a7919a4085223be08f48fff42460e788164e8569168f063247ffb14348c88c64d465b019a81a9e05a2464b0e7890c6c8d77435e21970197606b6065d04b5c779c267013800c3e8319219681aec12d7031b2ef380c340eee62e98eefa31fa32d80cb426b7496ba6d3831923ffd19ec0d4f06b701689192c0636435e232ec197412d76837063247ffa35590d58b561465b032ec0ad206a506a781af08a367fa608f48a57431923ffd18ce45f8432003218164c0591136fa3bf919760cde0693812018c100c5a42ea0901579500d5646ada3bad196c0cbf0273019a8197c0a6b496bb2cb823d2295d1adc86ba465b032fc0cb40cda096b823b9335838dd024b03bb91ddec5d314d705a562e3232d80cb40cdb06ab035ac1aec12d712028ef386cbe0eee62f1031690d72b8dd032f03bbd187c8cfa22e9a532823d216951ffe860a060b113dc16bc8eef45cd9174c72a6206c22e4823b922a8168a14ae852c4273013941dd68776451b014987e56c39d364f39530d8ab16dc477c16951ffe866a06a7835b80b448b2f059b116a418b48c17060b116d016bc842940130a3f04579159c282c10010d588d5b465d832fc19bc0cbe096b895b032c6918911dd047a5202a2ea81aae86ac46ada197019760cbf035b03378197c0c3e424024b5d380411e914ae8fff625a1144c8a288cbb066f0349c0d320d3e06a7035fc49a88569077f22aac8a52c54b02d122cbc166c0480428c91599196c066a06b70315d0c58860a060b81750480a8eee5e540356d1dd68cbf0273032f814d692d7051f89c0011de88ee4777a22bc118e0504535c04fa8200216950cb4066806ab04b5c480a3bce0316235bd0d7286ba5c6e819700cbc0cbf0677833e819b408ef44772235d084204c54d1ca305816f69556080085a5431923ffd167e064003210315d1adc8d6f435ca1ae9196c065c032f032fc0cb40d56066701ab819f40cda096b890144ac088ef420a86d54082c05c10262a2d790b9805ce159f063247ffa18d90b3405a2628d890140c588d6e435d232d8197e065a066d451586ab2356d196c0cbf0335032f825ae9a2e0d5912be1aec86bc465b032ec1adc06ac895d063247ffa2cbc897081821adc06ac0214b41b852ba3ffd89fe8cab077d83ff889a01f861ffe856989eb052c5a9d8118072848a377e2d05d0098305a56261863287bf03ff80fc28fc607df01f801cde0eaa89c30ffe22560740831923ffd1adc98e10d710d564356232d819760d4f035e2b22852ba3bec1cdc075403e70632c323433532260b13410a18052c49622353d196c0d7604a3c4cfa1b88fc782d2a18c9895426dd5202818b166b80fbb5a9d83d7d7e3a0f6e461b81869cd143b5d25aefdb225aee5da323426dd4c75218b11a9e90af734d0fff430c816600b448d4f4354a32d819760d56035c09014316415a439c50dc43a2ce58c31643ffd165e18e905a3a90141a9e86a9465b032ec1aec06b8136fae6983164295d1ffe8c4f22239113888be4473224921ca41c9c893f86e30a5747ffb122886e2893f072783a3c1dacac0e08028a5742d323ffd0948094e04a7812a00e92077a03be03c180f0c0f1603b2310c4131e093f03c021dd11df6c46622378efe863321b791b7ec24b0dc10a57450b83ffd165e05691a020cd4c732012d771c90a57622f0263c0ee8bca80775a139a1bfc21ae22a436fd0dc08d8f03648f49118cc8716038f030194740301e1cde0efb0200b113d103ea7060f9cac0e88924444443581f38538310ca881ac4461fff4436887b058222180780852ba3ffd86e2893f0747902f0884f0a5a14ae8fff621b90dc5127e0e8f8209056c1df7056c077d83aa80f9ca6b20f9cf8ea0af00401452ba3ffd0b0a442121b8a24fc884e881f84af442551ca0e6fa21103b58837eb2f67e0aae3608028a5742d323ffd0948094e04a7812a009520729072b01d241d2c077a03be03c180f0c0f162206224fc7cd01d927d60052c484410e8813ae0a5744c781dd18746c3a70777214281df68a57429630cd01dfcc3d2428a014e40a6c0a3b21dc30f848782847221c60f2bd25ae865a4a65a15b0196c052002908301d0d7c07764a72a17a486c0435943050631852ba13940eec856c1dca2301d873e86c404d3038fd1b3e06e406f3036580db06aa614ae852c463330f0909ca077642b60301d180c85f002fd018f91c74a67d4362014a1dce50f0010d61d920a58847221db229b8364ea67d036b25a5da08451347a463bbe11ec852c42148f5bd8718144d0777a18c17e568a4e052781c65572a86c40443a60382962309c28848a364e1343a01dd706de61b206e08214c37e863330e4431f431990dac8dae436c21b100d8c0d96037201ba01c7e04d4504115719dca217e9a08c3ff886e20faf86f90a57452f014c414d414cb096baf0f8294814a00912863e444382cad34a50dd052bc10a617b50d5052bc3ffa1bb4e50d7ab883fe0a58843204a301285a97421ac3f0c8e542d350a500a2a0956335b04014296216990cb2435242a0015041ef60fa703eb03ed813ae3e4786af06c40364838e81c6ed0420e32871a471b21b100d8c0d8f036b33dd8b020fff821b07cea1aa90d4c3e7417783e74139a17b416221284169918ccc34342f302f381cfe0eba21a4a17783f04fc480c00871443620361c238e1f82853685de219ea39e80eb40fea845d05a6463330cc9181c0c0f03a201d84449e058818b7052c42749b61a16510cb9114c07268481432a4392815b00b10a7b6864e873c03acc240a192239981d3f0902080085a5618121294094c072a03a501de40f08078902d4816b01dfec303618a021ac763c295d0a588ffe07ffa1608142e09d702b60d4bc0efc856919ea10af00bac04c442730d474775410d8773c10a485fa4245043583a3e05e43ffd08e442ec42c00160824a2073a7dcb0997847d0401447b214b110ee087a039ca396d1cbe84e9472742e82172a39f80eb909020ec0056c02c429ec8200a23d90a58c2dc4455022b8090a048204ebc2a0a167810d885b0072c848110aa02b60a5e084808588052ba8edc1cb684e6807f052c47338275ddfa4393c1d1f06d6161c42c2473381d400ad8052c44eb88e3157b414b1853c89d7215ca1ca80e94fb961abea52f0d6305690efd42b6473583a99f72c100511ecc2a6421c021dc0878087a0393039980e780e7e0743810a40ad828db15d2426a8200a23d97dca88aa0457012080ad88c82665e11da853884360e9929f57dcb426942c0042a80ea80eaa85130fff59650ed7852ba18c90a2a425944ab1096813dc85220264818d918fe938e1efc0fc607df10a0c1cde2b271e4d04c207378295d1ffeab8d03f103e6c1df40fbf03df01f781cdc0ed742c10285c1f76c2710214af1f871d21c790d880d8f038c83858572cf57a847c396e1f7e07be07df03be81efc0e6f0755039b80ea80f9b07e301f780fc4042915c6bf3389d98a57852ba14292e2cfae0747c14b11ffc09d702750f2e90b72605821b0792863322aa91bdc86f8437ca1b101b1e06c9071d01c581c6e8de2162cf81e10d61da63fea919744370e8f82c43ee5821b0790829623ff809843f272115a399c0ea00ef607bd83e380f908f9707cd219641efc85de02b6014b113aed04e1ffc42105f8d108780ff8074103af03ebc0fe40fef07fd29815435c1f860a588c66432c832b80cb007dc03fb01d181fec0ec603ff018f90e3ca1ad1f8f0a5747ff03ffd83680f1a03ee01fd80e8c0ffa477323fd81d8c07fe0aff83f1d83d88654052f014c4233894cb06bb21af11af68cb6065d832fc0cd4209c43380e3900ba807ee4855015b06a5a8d9e2154116c83c308f64296231990a380a37031f2825d091285fa415541df42b6398b9ad2811e9684a07ea5cb78e640258888ee46a7a1aa10d548cb6032e032fc19b60cea0342034ec1ad60d760361019c80d0206b406bf01a50780a0f5a490584b800900892e7e0305de02d3215b0455416c51d45a86b8180e8c0645edbd8d9a97876c8200a23d914ae852c42d3231991ffc0fff60c022c6c163c0e7a03ad03c1c1f4e07f003f923fa80edc8a17208683ef90f6285de02c40309c2884a903438ca1c69115e0462036201b181b0e0705038483818082085744547015200fca85b8454f8f3541fac85820477ae6410ad009d755f30401447b2295d1ffc4165440f022a808ac08ae03af220581d1e8a17208683aa91d3485de02c40309c4e069442438d21b180db80e06025a215202bb4295d1ffc0fff5f9f900fd827c07fc03a081e201f5e0fef03b82285c0b0407e147ed2f4990ba80bbb1f6b282710e128e16470ba32ec0d880d8f036481af01b6e06ec038c81c781bae119c209f83d9d184f043a13bef62e14ae85a64633304d0821285e605e703b7d142e410d7fc90401447b2295d0b4c8c6647ffa16d816dc0c0e0607818200e880772462f2285c0b04410d038ca1c691f8c8fdb43da21b100d8c05de06c381b580e0a0e0620882118808c204104244a2a7811be2bfa0aec854950e33fb218bd0a5744ef8145480eaf49614aec04720551040d142e40bc1daf052c47ffb03e01dae87ce07378275c0b040fbb578fa542deaf414b118cc8fff605e2160881d687d044eb815b021100c075dc623239d4dc100511ec852c42d32d0747dca8877021e010280818090604838fc3c0e74856c168326d584218284b4603aa9ac54f40719438d211491cbe86c40363029b80a720c27037501c141c1e0e260afe01b701bb40e0607071030013bc22c309f105a647ffa1678188f02ea1c9e0ed67dcb40b102dc2d0140ba405f81a10a2aa916760adf15f505a645af81520255214904ce7a15f05554100514ae852c42d323ffd129c094f0254816c40ec88a1702c10275c1df6878042b604220180c8c07603a229780a62119c5040835d91aee86bc46bd232d80cb80cbb032f019a80d000d1a034401ab041388cff203a83bb9801289da0a21222bc7e1407194475251341dde86c404638377850742559f0f501a080e23d251ddd052c4613851090e3486c606ed01c4809f0851c0be90a5742d2a319979300bdf07772309c28848719438d21b100d8c0dde071d037680c7c84f84327019440bf40514028281dd91dde84b60290082044158b3d642560255c400a8b965d8b052c42ef0275c1df63f35076ba1f381cdee3e21ffc403403b821d901c9e0ed603b903b7c806a85de1daf3ee51daf0a5747ff0285c7fda8a5e0298846715340332610408532c1aec8d77435e235e9196c065c065d819780cd4068012e1a34680d1006ac067f823bd11dc85d404ed022bc118e3f0a1ffa100008012400d03f0a39bdf97c3ff88008074107d7a0ff8200a1699129c04a913818eee82b60a3647df2bf0f53d3052c42d323199181c0c0f03048a1691eec8c5f429b01c652a98141a0b4c8c6647ff02f381fde87e042b6285482d3231991ffc3d211fb58ff810bcc0bce07f7a3d990fc085de02b6290887ff0fea80ff8078807d783d9d0fc2a0ff42ea0fb59177607094385238591c2e86c403630363c0d920db7037601c640dd00daf06e301c781bae04ca047b214b11ffc0c27062f2fec81fb4bf73105602639098c8f574255025ac139c2b3b0cb30cff04dfc14b118cc8c470310027780c7c851c16caa65b82d3231997f4285b605b703038181e0fc651278c5e8200a295d0a5885a646332d6947ed885de146c8a7a5129c094f0254012a41ddca70344eb8309c288488af038ca1c691c6c88ef436201b181b1e0cd746ef038e81bb40716065d813e1180c8d27028a014d80a380a6b5dca018f90eec864e029001414777c33d919f48cb6032f0196819b6066c71c90efb7e5f040147ff0206c081c0e7f03a0a1d101cde8e5f42ef0fc3c0ad823a111cf24174180c8fff5581051090e7287194362057f052ee8569096226cd467a8399006a7a1aa10d5488ef465b01970197e08af06bb019c819de0681035a035f80d28d67a0b003f3c42c40e6f9f9b816201ffc07e147e33f3682c407e09f963f32852ba285c76bcfcbc76bcfcc10b10fcbe7c0e3b5e0a5887ce04ebb8b282c40efb8296229e90a0a954c1bcd04721f69bf0c8200a23d90a588877021e0fc3c128e114a7dda1ec608c0046e1c9e0479829623ff80f1086591e3504794216010c011b49b620a588ffe04eb8fef829623ff813ae1d067dc8be687e0d23fd10848801509928ec67e08886b0f9d3ef404358fc782b52477852ba18c914d6a069428c0225825b693e50c6d0a5747ffa195014bc053146cf052c432c8fbb10f628fbe42ef02c5808c0a40e7c503ee944358f7e843583f180fc00eaa571b056c53d30ffe03fe01d040ebc078803e403ebc0fe40fef07fd21f857cf423075f5d81699176c0bbb0b710a5742d323ff813be050a028a825587d4285d404c72820514bc3eb203fe01d040ebc078807d783fbc1ff487e145db02eec0b70870c46cb01b288e04100511ec852c4455022ac0ec2f8fa7d5e8f1a42ef0efb82962fa901f7c0fc603f003df80f9c0eaa07e3a39bc0cb2ae360bbc07dc03a33de5829623ff87d248e7a03ad03c1c1f4e07f003f923fa80fec865907df215b013aed04a11ec852c463323ff87d06851102890399c0ea00ef607bd81f211f34865904eba4fe87ff0f9dc0ff8074103af01e201f5e0fef1f3c8ffa8f14a605920025d3d302c14b10b4c8c665f3522da816d605e605e7039fc1d740ff6432c8275d83a4f99c7c8c886b1df704014296216990a80054107db01f710cb23e470296231990f9c8b160555237b90df086f943620363c0d920e3a038b038dc0c62be4907a7a273c180e8c06432215228a510f4cc3db415b03e74f8d97c723e4202b60fc78296219647c76856c1d550eae44a38e45c23cc15b01cdeae360a5885a65f190c6682962169918ccbe2b46070303c0e88076103ff219644a1a18ba7c52886b1d553e2744358e6f9f0fa42a810d6052c47ffa3f1d0cb224a759c7086b7c170a57452f0467141020d76435e235e935f0098e465b032ec0cbc2005434001a280d100cff0b1aa8db44edc14b11f8e86590ba7b2c982c40ee683620361c8e0431991b0e8d8e43620363c0e28071e2ae5047a452ba18c91ffe851504ab08271131c8cbb1040a531119bc06a9035e0305c0c6c859a2b07052c4633211b825a80479431f228edc89c17500bb805d902ef0f7710b120e8f03b903b7c8b64169918ccbdbe430203038181e0608030481d840ffcbdd00ee53daf1fff0fff48e022a9c154c0d874362a1b100d8c070206dd8377c0e0c0576423c02bf833380fdb5ec70f768200a23d918ccbdb14455022b81d74101e4384a1b100e0407180553957088b6221ac76fc15a45d7cb414467b233dd0cf88cfa465b019701976065e06ab035d80d840d7e035481ae40b4a863247ffaf65016bc860c1cf683159168c861a21bf063247ffae7d9186e059a0cc38c5682c0b41482dc21889d40c14b10b4a863247ff0f5bd0c080606078b03e580fb407f907fbaf5d87af20ffb432c81f890b10ea0a1ffe8b060cd41b4f87ffa17500fc485de07fda2c18335018b21ffc3bce1e9281ff00e82075e03c401f201f5e07f207f783fe90fc2bd5842c00f5707a68f49a213895ae682105a645db02eec455416e20800852c42d2a16991ffc258f0d758f4d50ba80bb605dd8e384131caebe0263216e11eae895b04ad01ee912d6070a470ba2d790a4c06c60364812e81bbe0dd70204a13b80cb48504465b38b3907fa86b9302c52e0633416991b0e8d8e43620363c1bdc0dfa06fb82aa90aac054e12de8abb887b11c788553d1f871b86308282a5fcc31846bac4686f29e0a58bd13473381d401dec0f7b07c703e5c1f34865907bf21779dfa414b10b4c8c665e8222da816d605e605e7039fc1d740ff6432c81f810bbc16c50c01052c42d32319979d885b605b703038181e0c7603a201d840ffc865907e3217780ad83a8042c006bac46863ca707a3ae324718e1fa611ec852c46332f35116360b1f073d01d681e0e0fa703fb219641f7c85de02b60f35835d623431e5381e8149cc38c70fcb058056070622248b052c5e65a19641e3407dc076301d181f8eb95f77a93cb85e62217781e3407dc076301d188b643ffd0f9c0e6f077d83f1d1d542b96470b2363c0e3c38b242c12f1f8200a169977b0bc6c44a70253c095004a9077daf27835d623431e5383bad718e0efe4222b417852ba16950a2a09560d7c09c6d790a098e5e04200587ffa16000b0407805e4c0f13077f415a879280eeb48441b61852ba31990a2a09561e4285134211006304603a1c6517be06c406ef038e8757c18fa08f48a575787abb780a420480422c8f1c0130e8cf6467ba19f119f48cb6032e032ec0cbc0d0f068b0349c0cd859aa13f409fe027a2598c4754100578cc840e0737a15b00b10a996080288f65e2b2207c115408ae024103aa978b292515e2d0f1303ab415a9a114f15d0ad48c82718e1d5a080285a65e10215000a820a86040b8f12c1f3eb8c75e030fff852ba3ffd155c07ce42b5077381e74851504ab0f0c50b000582055521f411bdc8def437c21b100d8c0d8f036a038180e2c14e94603218419f9416954b1e1aeb11a186bfc4e369b3e44c722dd86b7e8cfb467f232d81976066a065d08d495794efd87832bc1a1c5923ffd0b04d7ca0ad4d4be14ae85a55e01af01c4b1e1aeb11a18e31c0f3cbbfc428a8255835fe09f7138da263916bc8b7677ff058076a1056977e716c50b630c0787ffa3ee90ad23bf3718f2af25adfa32ec67f411e914ae85a547b7a1e7971a8bafa77c23bee42c43b5087ffaed2d0b22059202c83bd987ffaefa90ad238c91f752f6d471d21b100e280c0742f883ee9718e858076a30fff42b40d6950b00058202b603eed2ed2bdb6167cef321e3407dc076301d181f8e856c1cc58d4bc72de2a030fd50fff4583398c8200a16991ffeba441d0a82d1d0b0005821dc722538129e04a80254839581d2c0efb478d23bad0ad83ae01dd603bbd289a0630438ca1c690d8806c606ef038e80dca33320a0b0a57429623199769e8514052d0edfd092804651dc081dd977223b9c4362038e82c94ee5211ec8c66437201c50134e8c064443817e8b04c31991b9e0e3a56db061002f805634603ced1175c0ed96080285a642a001504150c07ce43e82ea6d0ad806101a0c8aaa825b022589754100108f485a542402539419b6866e466f2337d0ce08cb6032e032ec0cbc0cbf0330033d80cca0685069781a781b0c06ac067f835ec74a4bafa0802bb5c5daf0ed5d103e0eaa42b629c18200a1039d41c14b11f7687d0079f215b146d4ed450f9cba9b479d215b00be06d5e71f0856c56070a575787a14880a4243a21ffeb3fb42c002c180b043b3d078d01f701d8c18bb43a301fb90ad8116c6a5b040142962169975b23ae01d8d8eb3c75d410aa1d90a253c095205b4077da1e011dde944d02b6018c121100719460321b101bbc0e260282aeaf80a4c2fda75c6856c1d7c049440fa0073a47970400423d2295d0c648fff452d0145873c40b4646a7a1aa5196c0cbb032d0336c0cf20684069d835ac1aec06c2066b819f0090086364b4b0102508b4095a047525484130e8465024a84f944bd410050b4cbacf1d71a15b075d42a7a42a0015040f6c8aaa462381be5248218c208f48fff5d120bc3d168caede0b0aba7583e7039bc1d54e3e20a5885de03e7039bc1d540efb04ebb8f8852ba31f8145c10aa1d66a17780f9c0e6f075503bedc7c411e911eee9ae080285a646332ea99129e04a9077da1e010ad83ab54362037781c74063e43100295d18cc90880603217e80ca2077642828ea8c777c11e914ae8714038c8301d0bd20631431821828289a8c875787abb780a42161574ff3aa207dda1f41d4141481787c100511ecba9b1d46a22a81d54856c52c3040142d3215000a820a8603e7215b015548dee437c21b101b1e33f2038b0c069d418e3e10ad816c5060328aa8435c0c66431f21881d40c39bd0ad8a9ea2a06224f18b706be46bf235fd196c065c065d8196819ac0cf7068baee586a7a1aa10d528cb6032e032ec0cb40d16066b819f1772c100108f48a5747ffa2cd8168c8d4f435421aa50d548cb6032e032ec197e065a06878345819ae067c034a029ad092c163a0475259ed4c7ce7d809900b5e4bb1a8e9412b60b77025c01025112e0a9b022d015910ab010620800847a452ba18c91a9e86a9465b032ec0cb40cdb0675019e40d080d3b06b5835d80d840cd7033e012010c6c85240b4b0102508b4095a047525484130e8465024a84f884bd4295d0c648fff459b0166873c494e5031b211640a2c0d76465b019a819ec068a5dcb0a57428a8255874108cb6067b01a000d241ff344c3a29ad17ac12302fe5047a452ba18c90cb40cdb033c8343c1aac0d760240218d90a48149b504089c685df216960d7c097a852ba18c91ffe8b4642c8818d917d6061c02910c9b852ba18c91ffe8b3e02cd018d9145c0c1a02f50c87862ba2dd8316411e90c648fff459b11ab82d2a63a9681c8d4f4354232ec196c065c06638333c0d2c06a006a3035d80ce40d3606bf02b68736e39c603162315d16ec191216bd040042d2a18c91ffe8619061b0e6980c6c8b5e462d216440bd40b77055ba10499ad4295d0b4a863247ffae6ac4a188619061b018d916bc8591051711b182002116408ec9aca041f085782d2a18c90c320c36031b230585af4d97d1aac86ac46ada32d819760cbf033539929c75a90150d588d5b465d832fc19bc0cbe71c9066a59c30cd782d2a99803194963dc71449506a5a496249a435610c8d04b1167a812d706a7a1aa10d528cb6032e032ec0cf20d760667033bc1a560d36066b8e5a4477c14b118cc89f644f7a18543fd8277a1ffe85690fd50a5747ff01dc114343fea14ae85a5520289b756836b6f90c59063247ffa169121a22d1e0bb80bfe05fd02fec0bb2800e1ffc0fff43b822c187fd43ffd0ec48b061d1d066a4336233693e448cb6032f032fc1aac0cfa035d09015b5ec18540b282bbe18cc8652064f8aff87ff07e18ba7893c41ffc07e003f0ae4ed01fc80f06d5414b10b4c8c664ba6210b008600d874362a1b210d9486c4036301b241b2c0d9f06d5036dc0dd80d9e06eb81c3008f2acf9446d011b84db089de04f7a13e5170e3405430a8221c0c7c84524294889e86d52aed50d880709572d0401447b214b1117c08bf0244a293814f48de643620361c2aa884260821046e08f304b6130904c687ffa16000b02047947dda231c08dc0f6e425b013193fd033da1ffeb8b242c0016081f76af1f471d21c790d880d8f038c83858572c42726cbea6521c5f8355918b48cb6067b38c487ffa160998149015c5fc1695131c84c644ada5f6823d235b90d748cb6065f8196819b60cda1c6308ee828a86bfc12ac271b45af2261d0a4209fa176f02dd84a0812020be2044567d91835540704651380048082d2a2639098c8b7e134f355282d2a18c93350258f0316231690c180c1705af22e6c0c30195a0c6d066a3fed052c5c4aa130871520fc748c58196438c21b67664b0a5747ffa313c19560a1a0e3084044680e2b2407dd260d466a612c44354aa80419760f5f59d42335c3e4ad02a0802847a452ba14b10c648fff47932285c6fea37de46ab2355d0d588d5b52c7877f1196c065c065d832fc1ebe85680335033d80d4a0d4f06b7019a40cf40685034801ad819bc06bc065f023bd11dcb30204578231c1f76b7fc5c22214e820228e3a438f21b101b1e06ec06c7060d41f74b80842ea02ea85f6684e6132c09265092c0480424609c00122c05a2446ba32680ac20560020f0c57c0a4a8c3e04db2104167ac8c5744cd020d80c14d4ea0802847a42d3218c91ffe983507dd2e0210ba824771b8d0becd4cb02499451f812580900848c1380016891edc88d7459703268083c06364208231f8110c381306032301d0bdc381a02dc296ad0e1486260363036ec1bbe14b4141f05a6463323138174c05f80507a6d0831f4169918cc8714531121b100bdc0709071d0391c0b7091ae0c7d0400452ba16954b868c5a4316213940c1419cc45cd827fc084225ea0a588fc7432c8bae50b0a2b0359d7871e852ba3ffd194e0cab052f014c414d4119c59930a6801f8e94cb06bb23eed1ebeaeb942c28309c196c0e3a52e1a1b100ba8417a14ae852c5be1a15a06b4ab2da056b8139409cc0fba43d423ced6b6a12c447ddaa8041ebe8a361be203f1d0cb22eb959f4299f5572c8529668d24056e23052c5b26a313c480a365f07ddade190a74053c0657040451c748e3b438f238f90d8806c606c781b241c34071403740389c1b1c0e1606e38100514ae85a542d32de201f74b78d079da132809cc269c05af2172440989aff02dc26a844b56261207afa15280c2c05c84300a3db9106c0bf6599484108200a17c4088a19e9421226149b88a60d4d9ac295d0b4a86325bb32196919749b35465b032ec0cd40cf606b701af011de8c5a43162ceb509ca04e603d423ced306a0fba42f8811146e34a62c42fc86c150b720b5e4cc420099b7a8dc441f74a4771b8d0970d196c0668066d8347c6d880401423d2295d0a5885a543192319911de88ee4cd08bec0118e0f5f57d9a3db94d48a5ae065d82d7940fea06c03410349c1a9c05c9067d281214cea20e4032f0319c18fc0a6b435c818f9147e04960292a31690c4c0480446ba26b80c140640063f82458083c04d14ce7a1041095406c404430367c0dd807141a9d246790a72070a422921b181b3c20ea113d0401452ba13981e7685f1022289389180e84244c450a5742d2a60d4323433d4096229b750c588d4f435421aa554020cb6032e032ec0cf20d760667033bc1a560d36066b8d06d11de84e51b6c02d79173668e614ae85a55b6603ee9306a191a19ea04b114dba862c46a7a1aa10d52aa01065b019701976067906bb033381a560d36066b8d06d11de84e51b6c02d79328c65e2080085a5431922d38182c0b7a05bf018d92c6284c5430d010084bd42ab86d1c25c3465b019a019b60d1f1b5e219b119b49f22432f032fc19f406ba1aa904c6823d2295d0b4a86324477a23b95f6008c707b72da701e76a6a452d7032ec16bca07f50360349c1a9c05c9067d281214cea065e0633829ad0d72049603162235d185e041e33c905a542d3217c4088a36910d82a1724173e0b5e531609ab03d441699170e0b866ccd0a5742d2a169909ca04e603d423ced0be204451316217e80bf21b0542dc82e1c170c0b5e5b3c0d99919b6a66d065b20098296231990cd48cda465b032fc0d740c5a43162cd704ce08c3707afa31f81edc8a36031f2149933ec14b111de99a1045783d7d4b708a36338305a543192994818b4862c461b0186416bc8c16031b235d90d788d7b465b032ec197e066a065d3303829623f1d0cb23630432d232e9366a8cb6065d819a81a9e0cde0477ad8e408f48fff55cb060d41f74b6336be5047a47ffa38591b1e071e178fa8a8c0900848c40750fff5add83ee96bfa85d415cb217600e12870a470b295d80d8806c606c78365c1b3e0de606fd01ba01b5e0df7038f06c9c0aac2f1f45978d8144b868cb6066d8cc0919ae866c465d819780d520cfa02d1226390b203606104c0f3b82f89cc78200a295d09ca04e603d423ced35ea05f14ab10401452bad7cd09cc0f3b42228938968528424041b9b229af88cfcc7ddc15e05606b5e7079da11140be234294ff9015c00aac939a0800b5d70477a23b96604b2d311518233c0812845a020a81160104e277b17a089d60a94c295d0cd48cd6466ba19b1196c065c065d8197819f60d3f035081a040d4c0d270354833e815b426750535a82650b4ab5bf10808b5e82d2a16f04762b14b130f35b055cb238591b1e071e178fa3ffd306a2f4705978d011981460d425888d4f4354a32d819760cdb066b8ac0d0b0a33021f7705681ab08d59566a6191a19ea015b1ace426b84dcaa56a0a5887ce077d03bec6ac6847204eb84b111a9e86a95500832d819760f5f466d8335c660408ef47dda22bc6ae80fc7432c8cf650b0a0c2719e7828d86762af1f471d21c794cfa86c406c7829b80dd80de6038c837595b7414b1189e341b19ca23c9909600a361ab3a17504c628c5a4384a1828d9dc7205a05415a9ab2415b015ae3eea1dae8ad76abf0d56596c06ac877d03bec1f74b549126c0646867a8354f42ea05615131c84c657d8a169518b4afb70c5912c44354a32ec5f64b41b04350f2682962196420228fc747dd29360323433d4096221aa519760efa1a0d87184793416187ddcd4d513ec865c045783358477c19c80d02048e4268a22bc095427da6a28d09610b69b620a5885800a9d054dc2a6816181a160d44c6a38351f44e3829dc13ac35102c1135190afca9b688e3c3ffd1f348b060ed30a57421b0582109cc351050d7101187ffa1db9160c1fda08008a5747ffa13082bfe34340b0fad2301f3407f603b103b990ff40ffb03e6024fc2154042908e3a10c81b0e86c546c729b68407286c403630363c2bf285e90b630366c1b3e06d906db81bb00e22071406cf036bc0ad20f5a460326c9c17d434d0421f0aa2d10fe0452466da19b919bc8448065b0197019760cf60342832e80812896e04db213304c3cd32469288cb60340040982becb3396983119c46bb235ed196c0cbf0340019c0692aaa0e69288cb60333019c40d00068a068d81a481a54069a06a38353c1ace06be1a52219b90ce0865c065f81a140d6c0d8606bd8d29d08902af008a50fff4a41a2cf88f0411e911ec8a5747ffad2542906859002c9048c009008a6b424a014500912aaf065a1349108f5047a466d850c5089008960229212010914223e14ae852c47ffa32ac160c0e8e03b483b780ee2076e03b40275c1ffe85691a3b242d919bc8cbb02148471d4d4826da2bf334740214b473936d239f852ba18c91ffe95f95352232ec19bc0682069b81aa40d780d7f08e3a361d0d8a8d8e501ca1b100d8c0d8f02f485b181b3e0db70376037b80e22071406cf0389c1b5e0ece460326c9c551610260afb2cce4687e0aaa42a702fd90c92063642c881460168ca6d6491b218a41a56948b4159047a447b23ffd150e054815842d0140b240480424a06598244c3ffd2154342e458301da40edcd08e1f3407f668470fff4747a2c18763414b109d205f10ff91fa582962275c48ee471e2154927e2d9a2bb94613b3ee8af3055c86f7254488f3c295d0a18bef61bdea4e70ae905f104d526d40db0c984975f41621581c1629581c433c603431990b0a41b619bc06a9035e33278e40ab248296228d80960cb3e36ce98c6118e283e4cfc10061ffe8cdb4338232d8197e0d4f06bd846705a3c226c244c3ffd0b489b35540308f642962128414f4893708a50ad749bb0c664382838e82a4618fa0e34923d13ed0c075271298b91134988a0b0a1b56092704271364e0719438d238d90d8806c606c7838e81c8e0721037a2b5583df010a41df4cf4a14ae84e6130f0cf659c3067c876ba3e6c679c3cee177cac9a14ae8fff42b486cd425888d4f4354aa804196c0cbb066d8335c66040eaa077d81f381cde0f7e07dda3d7d0b0a33b14261013984138af1f42ea038e92d9a52ea29142b261e4d0d8f070b2b9682d2a263918b48b7e04f3a029852ba18c91ffeb394463501d081ff68771465582868369e8d6e435c21ae9196c0cbb065f8336c0d520cda36530a5747ffa3be81f360fc7476ba39b81f7e07de079da32ac14341b350c8d3381865b032ec19b60d760354a4dc8200218c91ffe92c446a7a1aa10d528cb6032e032ec0cd00cdb0697034ec1aec0cce0695834d80d680cd70cd0823bd660433560b18a100810fe04160daa86d70156e8591031b2ccdd0c30064a054d8ace83060305d35bc100108129631041f047685eb02f5c4d6eccde0cb48cba465b032ec1a9e0cde035e24dc871da38f90d8c06c903740371cd94431990e128e16470ba1b101b1e06c90376036bc0e3c0dd7031f2185559dc18580c2a17d20b4a862c462ba6d3c16ec307a0a588c66429b2ddb83352335d196c0cbb06bb01aa5591414b10a4c5d5a49e63ffe661c295e14ae8fff477d03e6c1dae8e6e03df01f881f7e07de03aa024fc564a858002c283eed56480fba4597815a449b004291980229780a620a6705350467129960d7646bda32d8197e066a0338023b95ee423be0b4c8fff57a382d1d65a60d4f47b7232d81a7e06a1056d0cb94319a885a06c3a1b150d8806c6038c81bd81c3c32e002a8816e1188c264e4a818ba782d3212f80b70b2e04db1871982d2a16e40c240b5e4317230bcc88c196919748cb6065d8353c19bc06bc49a90a574284811a047741184493c1699386e1b670db21b69824b08ee82c10fbb82962130813ae0a5747ffabea81daeb2c04655afb287ffabf850b002b8d07e3a16041f76b1de467b233dd0cf88cfa465b019701976065e032d0336c19d40cfb03420343c1a5c0d3b06ab035d80cc20cce0339033bc0d020d16068f034ac1a6c06ae035a035f81a4e06a9035c890146446314c4200211e914ae863247ffac95c1ebeb277459f016480b220480422e018d90a480a6b428d2c78117ac32780204a112425b6922a0211013240ac88558133f087f2d5f047a452ba14b10b4a85a64319231991ffe8b4658a501201627e0947031b231f80a32063e5040a46c4147e0b5e58ae817240a8c08ba158d012391e76843e051b06354207877aa08f48a5742d2a18c91ffeb24605a32c5280900b13f028b018d923620c1705af23159186e53120800847a452ba16950c648fff459f016480b220480431b21490645a84021913216950c648b4e03060151015360c5642e0a1928155e2b1e116e322743060315909ec861a13b705a545af29adc17d67fea0800847a452ba16950c648fff58a62c80912b4095b04ab0102516bc84c8025d0c82d0b2405910240218d94d6e0524062b22798535c18c918cc8fff45a32c4fc0c6c8c7e0af0ac59431f411e914ae852c4319231991ffeb1ec05a32c5280900b13f04a3818d918fc0519031f2820523620a3f18ae822e85f6c257e08f48a57431923ffd0b2405910240218d90a480a6b428d212b04d6e0c1e18ad0400423d2295d0c648fff589f0c658480a16214263212a812d6301c18d2810250cb48cb7465d232d80cb80cbb0333019c419dc0692069501a681a9e06b2035f01a4019bc06bc0b5c82d1962940480589f818d90a3231ac18d70c6c90958bece0b4a8b5e44afa12e50634256c182ec5260b4aab1a08d882d7912be84b904b7a0518296216950b4c84ba025c025b816bc8f6e43d4216e40958095b05bd811b80a4cc3420800847a452ba14b10c648c6647ffa35591aae86ac46ada32d80cb80cbb065f819c419dc06800349034a80d340d4f035f01a140d200cde067f01af0197c0b4658a501201627e0636463f014640c7c8a6b451f8c531128e315d0b5c81025563404c818af857ad2bc285e9183a22fa80bf407a8422509b6825c025b8292c10010a58887e0247248d8115e08b6020b03ced1ebe8ab7451b017a414f49de506f526cd8300494287dd426bc264c2cd87ffc295d0c648ffe189f818d90a320c8745ed2266c12ac9ac60b343ffe0800847a452ba18c91ffc0fff42c802cf8600630a542010c2fd61ca04c65202a2ea8175606290314035591aae86ac46ad232d80cb80cbb032f033b80d00068a034901a940d640ceb034f035981b0c0cfe034c81af00d1230fa05558c4190918091b048d02c9814d6863642f60291c0a4404c904ed81341285c11e914ae863247ff01201164e8c670643029ad4b2e092f05f78566823d2295d0a58863247ffa16480b220480431b21490128e0a6b464da145017dc044903d42126108d20f6e4293203e8200214b10b4a85a644b581080097004210423025b809740f6e43d4211b80a4c30c305af216e40958095b05bd83ced1ebe9e13451b02ab831aa05b842fc83138368286c4038a062f4300411e90c648ffe18598fff8200211e90c648ffe07ffa261d2a421621421001084108c096e06aba1ab10cb80cbb067581a781acc069902b222b3915568bef432601648a664100108f48a574319231991ffeb05446ab2355d0d588d5b465b0197019760cbf0330019980d00068e0349034a80d4a067a06c3033f80d780cbe0204ac170130e898e4a9082eac0c50307342c90164460dc8480431b295740c920a6b464da18f90a2a0bea079da17c049e2180208f48a574319215144ab695a208f48a57431923ffd0b2405910240211700c6c85240535a326d0a34887f020c21564133e84d80993047a452ba18c91ffe895a04ab83ced2ca8784e0800a4050b10a13190954096b180e010250cb48cb7465d232d80cb80cbb034701a481ace0d6e033d01af0606a85a5431923ffd169c04ac04ad83ced3c26859202c8a5318296216950c648c6645af212e412de0b9b07b721ea118ac846e0293018280c800c1e431b2277c12ac06490aaa23ced0c7c86c4051d9afb8296216950b4c84ae04ad0255c16bc8f5f479da17240972096f0230028d81edc87a84293063540b708bde030b0763d13ec9079487606ec82002336d0cdc8cde465b019701976069a06b3835b80d3c0d66065d01ab04d4824050b10a3ced098cafeb0204a105012b4154a3c27040042d2a1080108c096e025d02d7916fc0c564c798ace87ffabf4d19b68cde465b032ec19ec0d4f06b701ab0168eafbd07e3a2cbd78fcbf11196c0cf606a7835b85f900fc7526a21af1197606ac5f7b0c4f12548bc7d31d43eea1aac0d761295a32ec0cf806b817d8a1695480a1621536fa18b1098c8b7e4beb0a574220028bc2474784c79dc90007e3cae347e3c1001480a261204c721319082a5a2214ae863247ffa11c85eda0fc74c5d832ac366a2f70465b019a019b60d5606bb090145f168cd6466ba33690cb80cbb065f81a981a4e06a9035d0169149b8062c534d0c5a8200223b911deaf7217c101025082a2f7a530916218200211e91ffe8464021081201098c848c2a0b0400423d23ffd08040415046ba5885125c94c20800af5608f525c34d9627895202c100108f48a5747ffa313c5e3c2f1f42bc016085e5c2f54452f014c4233894cb06bb235ed196c0cbf0335019c011dc88ef5151882d02404100108f49b3517a3823b911dea2a304678102508b00415024029ded79b43ffd0cd48cd7465b032ec19b693f20800847a4477223bd454608cf0204a1160082a048053a78336d0cdc8cb6032e033d80cf409874a90897a82002a680366a2f25465b019a811dc88ef4467a98f87ffa336c1aec19a1466ba32ed27dcba8c7ddc3ffd5e200fbb42c1011a011dc866a466ba32d819760cdb06bb01aa4233893ce0af0bae608008a5755d3a820429962ef9465b019a80d1406921772a29ad08b4119c4204a35dd0970065c04c3a5d8d1a3404f147fb0400452ba1a301aec119c138da29ad1a4c8d27432e032ec1a2c0cd71772a116811cc0409425c0261d09e21402080088ea44670102512b40987427f04f482002169519b6866e466f232d80cb80cbb0335033d80d140d1a065d01a205d7c963a1002a7fcd172e0b9604ad01025119c08ea4278850282002295d29960a6b4204a1a49119c7a360b4a898e426328d2112b6ade214ae852c46332ba8d0a640a1702850142059fe8ed747afa3db90a6c0b0f06238293c4794863e55cb218440e12969718bd052c569b0b3fd147e053605370b750572c2cfa16ec0ba5d5bac1bd20b4cae6b45af8b9e40f50858503090aeb824bc10a8438ca1c690d8806c6037081ba81c4c06dc06ed026580a588c664952818f956d00a4f07afaad901edc94a21e7708f64296231990a5005290244a18f917b60c1f02c282cac215086484ac6071a82d3216e10b922dd9573203b5d4a1a937a08f48a5742d2a161421ec2bae092f042a10e32871a436201b180dc206ea037881c381c4c0e47036e037681c0c0721056b83ee95c18a00545bb016f05c3407a844cb0b8b0130e8cf6467ba19f141028cb6032e032ec0a620cdb0342035ac1aec06c2033901a040d680d7e069381aa45bd40f3b4517840ec909c100511ec852c4633225ac096c0f6e4527829380c7c8489430802cac0c9085fc082a215402eaa104208008a5742962149856aa2b4207b723ced1ebe85150a4da532c295484b8531f052c57032149856aa0f6e56d58f3b852ba1ea1132c2de4467b233dd0cf8a081465b0197019760531066d81a101ad60d760361019c80d0206b406bf0349c0d522dea079da14604b0c889624270c6655b22309c56d0063e42f82b1d829623199131c84c65056012a8096c0f3b47b721351149e55c60b0aac0e59f2871646c7838d968ac1c250e148e16470ba1c310d8806c606c781b241b2c0d9706cf8369c1b6e06e40376037981bd60702038a01c640e400db6037901c180e480daf06e30375c0d942d9342b40b6710ba80bb702c28ae182e980f6e56d58b5b479dc11e914aea09c5045aadb01976208147afa3378145e0c2715a10ada00900849414ad0c6647ffa301d180c8651031f22f7d671c13e108c412d22e981b56423d223d914ae8632463323ffd0ba80bb716b783ced41388cbb066f0349c0d5206bc08ce029ad0a2a0518051783d7d0c6c8480432481250166e063e4244a2d1d0c220580062f211852de4265c5ab0058515aa8ae180f508f6e425b0131919ec8cb6067d81a1025b284c8026d2112017d404524da4a9734358a04d235bb08f6452ba14b118cc8ad702ff03ee90b0a2b5515c301ea1132c0f6e425b026ad09a884c644438110819ec867c5040a122512d48cb6065d814c40a540c27066d835d81a4e06a9158b863e847b2295d0a588c66452f8139409cc07a8479dab3f8364e2d144294014a40912863e4443817c05a388709438521b100d8c0de6039001c915aacae585a2a8e3655caa363c09bc07160c01058521512d0506332b4201dae8b0f15d2842a10c6086314c6aa18800c8c18fa0b0a2c080960909c838ca38d90d880d8f072381bd1604cb3e11b5e8d8f070b0ae580b0a493a0ad0b39659c4ab964384a1c310d880d9606f301b2859d0042902c28b2450a589b27053d214516044295d1ffe893f59230fff48cf015a47dd4295d0a588585087b042202582109c5581aaed4575c0719438d238d90d8806c606c781b681b7406e106e781ba81bbc07050723837681c360712037a0b2001ebe84ee02850b2f44cec852c428a014e565cc295d1ffe893f15c68ed782002100511ec852c42d32319908522c9655a5028e8147607a844cb0b06c0912863e55ba282042996059c0310046b8194c85b842fe0540c0b7220054a90a12a812b405c844d521025083882321e7684ca1643ab2415878174c1daf05a650408526d57d49af804b58801509c085b9203f07a8560d8528829368f6e44b58311cc1dc309c58ee2c7b076ba41e5596c295d1ffe893f0214ac72852ba285c0a100ed752950f6e852ba14b158d28a5a1635214e4589a15da1daf26760a591b27047b214b10b4c8c66453d2ad0856708514051b828d80a3807a850408532c09128f3b431f282b10b38062002fc016e1566405b904ef080154126548611ec8a574296231995878ab42051b81470567087a84244a18f90a40059c0310017e056643dba1ebe84ee160da26b856940f3b44ab02b5c0b4c8c6647dd2b0b116be05f903002323c2fa416990b70abe442dc87fcd400a8cb60a90a33ec1aec0cf74264819700d0206b41271a2f5d2dac11e911ec8a5743d42aef90a400a4602e4818881edc983b4283225ac08e017634244a32d80914539a57da295e14ae85d405df052290bb02b96450b81c250e148e16470ba1b100d8c0d8f0364837980e320dbb06ef81c901b5e071e06eb8adfc1ebeabe415f52139409cc2ba80f512b74104081ea1131cab4a04ab0f3b852ba14b814bc047a452ba18c91ebe84ee15df226b856940f3b44ab08271131c8cbb067b233dd19f48cde067f01a081a4e06bc065b019700cbc04c90687834580cd824e34b35012010a4205240a62231fc31b4295d0f50ab80577506210a0b05201edd05a64318a18c1184c414e1b548dab4362036580e120e3a038e10a8837221b950d8806c6071d01c688544ad2879dc820429968d225710ae5a14ae852c4272813981cbc8e5b4ab68ae582138871955caa1b100a5205fa4c2710f90b4d0c66438ca1c690d8806c6071d01b9425a618fa0b4ca40045db817600b70870c4800174c829623199149e0c47031f2184062f4311d34c414b118cc8c27062f218800c7c851c4ced0cbe425c832fc1ab62d7a080094cb104082639098c895a475925bc18bd20820c7d0a57428a88205045c7140296423d90a58852a052795f3847b214b118cc853615ad018f90a54048944438abf8a4fc17c0255212d3426a211084b5423d90a588c6655a5214d80a520528031f212250c2005f0241d08f642962319914f48a3a051d812252ce018fa0a588c6646138acec14f4ab38428e1522847b214b10a6c57fa11ec852c4633229e9146e051c355b0401423802bfd339e884f213f052c46138576908c0252a029b152a85df2b2582c2843d8c66c2b5c36ce9a262338063247ffa169131f62d1e0a58863255850fff87ffa164417aeac2208f48a57431923ffd18fc063642cd02d190b2005920324212010a28593e18fc0a3b2b17047a47ffa2add168c8440241f2a7255f30c074603288112394421608028419361505a642e201714a6a4abd155ea28db48e38f7e88e38fbe95620a9cd576c1a201a2e52fa0b4c888f516199668200a23d9319a174c03c80a9e8474224a3108603c79180e8c0646138aa5429ea8410438ca1c691c6c8424036201b181b1e06d60375037780de2070003828383c1c4c0e3a036701b500db80dda070301b440de81b2708162a9a826105d30238e0fbe0200a23d91efc2a7a1251884301ebe8c0746032309c29ea975d038ca1c691c6c86c403630363c0dac06ea06ef01bc40e0007050707838981c7406ce036a01b701bb40e06036881bd0364e2a9502082109008a4888f554a011840924a37231041006080288f6420c8223d08208481113b22138084a53b20802847a421f0110008a4848042120125044f4295d14bc053108ce213451aeea0d7432e02618a68414b113be2a65473d01d6813ae23cb1f7d18cd1e550d87436521b101b2c0714038c81c3093c4367d0da286c406c781c241c6c427214aea8db087b0a70453fe2a05426101428080288f642962275c474224a310860301d180c85e90a7aa1c651c6c8e3743620363c0d920dba0375037781c7406d106cd013b82058269b151e221dc0878040a020601149128e21be480007e2076ba295d1ffe893f0214839b8498a0a5742d323ffd1f748f3b43d423e6c1df4075403ef03efc0a2a095614dd252880b040f6e47dda311c543025a7465b0343c1aac271a451f8a708bfb4100114ae85a5452f04671410214cb0a4da35d941ae9af804b7032d8400a8409433002ddc08b4087f08310e6f0c668f268962293481a9ea6820d530a5747ffaa56d127e0a1602148a7b053da29f414f4a10d83964130853d28a574733039f81cb684e653d7043853d30e8753d329e614f40a58829641c980e78a6fa080288f64296216991ffe858204eb88e84421823cb4603a301910ee043c039e0396d0e7494f5438ca38d90d880d8f06dd01ba81bbc0e3a0368813b82058045254bba29b829440730462386bf9174c9a62080288f6445529618214814b1532a09d711d088430180e8c0642f4853d50e3286c4071d040b01df407a854d583b5d1cde90021f360a574d7588d0c53400f3b428a8255849c6a71b44d78987852ba29780a62119c4a65835d91af68cb6065f819a80ce066860a58a95b42390a6410e54a58a2154a63a08b410264742210c0603a301929ea8719438d238d90d8806c606c781ba81bbc0700071d01b500da204ee08160a5dd52ec9aeb4735a0ff872f23cb8200a23d90a58a3cb4219021dc08780906072da1149118c09560a51029b8463e8987439822b6d12d60c470a0b09d747970401447b214b1115c048204eba31f91ca11c78200211e90a5885a542d3231991ffc0fff423909c205060a8d002402336d0cdc8cde466fa32d80cb80cbb032f019a819ec068003490353c0cd20685065d033fc11dca5c353c20231c516625ad420101044082a0827046baa1c4130e9ff342bc025ac0b7205ba05bb0a40c521e075e07d783fbc1ece87ba50758309c0c628719438d21b100d8c070003848381815b605b84575a31180b2024eb42d12293c206c979a0b4c8c6642b60a4110bcc0bce07b322ffd184e071652818631946ca8fd847b2319916360b1e03d8a309d2754295d0a58a8db1479214500a700a6b42688978d494612300f3d05a64633242a84742210c02dc23019180e85f80a7aa17440e32871a436201b180e000e3a07030540c0c7ca07b064702b6c575c14b109d28ede080285a642a0015041ebc8aaa461381be5248218c608008a5747ffa29185178845a0d7589c6d145c04f208df8261d12dc0409432d26cd5196c06a506a7881f42d143ff8516628ad03fe01d040ebc0faf03f903fbd07fc23d918cc8511051301eb9184e490208f48a57431923ffd513a8cb6033501a480d4a0d4f0477229ad125c05a245a3a321903ec100108f4865a066d833ec0d080d5606b5835d8506a8411020a8209c5090892e024a8119850e2288045f5015b050a8052c5431a39e80eb40fa704eb85b146034295d0b4a84dc44dbaa18412de04c84535a820416bc8d2644c7216e80cb8068109a3052c42d323199181c060902d801ed150b486315381a28d80e3484b4436306dc82962275d425c295d09b889b744b7813210c3c05183fff05a64633230380f689fd8491f063182d3231990bcc07ec43dca2ffd188e0716528186308603242200fa0843214ae8fff44772335919ae865c065d834780d4c0d270354829ad5074856949b9063247ffa99d40a348c8641010400445da1025199c84644a130a5753cea1250148c0400452ba14b11ffc07e007e303df81f7c0e6f075501f850f9c0f6e4a59043d85022845a0d7589c6d0a2a04f2079da261d09d223b744b7015a0ffec100511ec852c42d2a16994ef68f5f48440311c184e152e438ca1c691c6c86c403630363c0dac0dde037881c141c1e0709038701b701bb40e06038901c840de804894cb3228dc095427ac465b019680d080d3b06ab035ac1aec06c213e7023b919ac866c432e01978199c0cfa045da261d2a42041104b582d79082085b9023889edc0b7084b44507a154009d20a6e252304004200a11e90a588632463323ffd118e046404970125408128411020829edc1f7490aa0d93829e90ad213e50527840d831b414b10b4c8c66532f82ca80c7c8aef452782e3c49d6897f0b71047a429623ffd0cd40d4f12d6a7fcd11dc841102dc824b809688b474274815a080dc100108f48480466da19b919bc8cdf465b019701976065e0333019a819ec06690342832e819fe08ee52e1a9e104ef688bb42bc0100846bc10010b4a845a0204a25b8107e09874bb1a2559382c11e94e10274f13b7232d819b60cea024023ffd1f76846602cc8225824c4100114ae866a034701a481a9e25ad4477229ad0804276251518fbb823d23ffd0900866e432e019a411aea75942b498ea93a9a295d1ffe923b428c01661349c18c91ffe851a4643203a8200211e914ae852c42d2a18c91ffc0fff452d0291c148c259702402336d0cdc8cde4338232d80cb80cbb065f819a819ec068012d6a19a419740d7b047721008082a25c3431b2235d130e952104d782d791efc0e6f075501f851ebea3b105bb016e81e76a5e344eb828d80b2224351f75268614af0a5742d2a14542936a7115040825bc41588b7616bd0a574a51025580a2a09db0535a27a92cc4349a247c13e214ae84b6029026fd8264017284db4309c0c62923e09f504004477a6c044774100114aea6f0465b019980cd40cf60349023bd130e8a6b42790105445dc11e919b60d0f03460120108ca12d244ed26bac4cba84f0130f040049058116008b2040944b715eb835601ae136dc64683196240518b50d8e4b6899048200a41f847b4295d0a300bd7190f26c946b721ae50d748cb6032f032fc0cb40cfa066d25c182d2a31690c58860a05bf01830185e098e4f9103bb94c2408ef447723bbd115e08c70f9204fa8aa606ec82d2a18c91aac0d764c950bdf028e1bdd845d048e8296214e820229c7709a9040042d2a9534131c84c645bf012b812dc80060d5824054139052c4537840452b6413821aac8cb640530bab4b5d1b1714af06404aa925f40d5904014282a141908501302117c249e08f48fff5034812010b448cdb465b01a94593c11e94a0223be4756633608f4a64814af0a6b4a6581a491a4e8cb6065d8336c19ae6686106c12d20a588e3a471fa1b101b2c0de6036c06c9c53d4295d1ffe8518051782c9d00141695169c0618416705a543192336d19bc8670465b032ec197e0d6e0356035ec0c588c5a460ba64b829622f7d2e54295d0a4098d60a58851c030884f9852ba18c90a300a2f031b22c9d2d041ae94c9e8cbf19b522a34181052c432c82ef8317418300c6c861816bd0d6e5322232d8145e539a14ae8fff435c298f91976093e2389047a452ba35b90d708cb6065d8336c1a4e10b621030a6b4a658349d241a8d4a0b4c85da05dd05b892eca1131311414b14c2e889a1311018090a741011471d25d3c0d886c2608028714438aa1b100d8c0d87037d037ec08208556041b8abb930a0180942ae97364bf414b21b9e138a0c648cf6467d232d80cbc0d76035c831690c58861a061b818d9182c80ca0a58a5bf18cd06d6091305a54319231690c58860c060b81868186e81c214de053a029e06c78229425bc5af42e6c5af4404885b4184427c480f06dbc80f0376414b10b4c8ffe05b5039fc1d740fef47fb2196413ae95f208f4863252ee0fff823d218c91ffe8d4f035f01689190e059802cc90e391a1a4e3847b214b10e288715436201b180dac06e1037281225132c0a3a135705f10222875e030141470db4418d909008c7e02450a3e828a8a6b85f31b688335033d8098ca533131d0caf032b063e82f905b88296229e909f28a0713bd052c4222828d92d84295d0c648636460d81488a624259826b480f039049535063c19980cd4579e0b4c8c6642f702f7cad84295d19ec068003490261d49c689af14d7047a47ffa35590d588cb6065d8353c19bc24d50b45047a452ba35590d588cb6065d81a4819bc42061aac86ac46ada32d819760cbf033503378197c668608f48a5743192827141ae0cbb031b233781a4e0a4740c305a6463321798179c0edf5278860282d32361d0d9486c406cb01c500e1805b845db817b8603c11e91ffe866a06a7a564824022c9d4aba0c8614d705a24477a23b908b0455208f488ef4cd09b4b852ba148502fc11e90918091a0831045242121d24901e06e488d60a57823d2295d0c6486364593a325c123629ae08f48a57431923ffd19ec8cf7433e233e9196c065c065d819781aec06a6069381aa40d720c5a4316230580c6c8c96064b8168914d6891b164f243908010b9b098d20590c6d1504168f0cb6065d8336c1aec06a949a90401447b214b10b140c270230043d80c628719438d21c710d8806c606cb01b580e000dda0703036ac20f204794236011b811b60489456d81041146e15310aed203c0e33250708f509eb2bd70ad7494f065c066b08ee866d81a844a00120208b2940a1b1e38da471a23be09182c9e1ffe846644ef052c44a3a03e86bb01aa5279c3ffd1aac86ac465b032ec1a9e06bc02d2293c05a3c80f038a411e90c648fff42cc016648a7443b8da0c18c515d6871a43630e0682f88301d2a1c731e12ac5ee20be204450ee2075e0603c2c3c85441615251c11e90c648fff48ce18c183562632d1976546e166e12021ffe919c22b5047a47ffa196919748cb6065d8353c19bc05a445a3a1648907c6d5436b847ee08f48a574296218c911fe050e050f0287c0a200e6603a703a7c0ef00f7707c301f100f8a07c903e5023e80c68241e525321430142e07cc43b42196415ae10aa123b974c82962923d493290b6421823a1060328ecc8cf42c3849268e3a507221b100c4443b614ae8fff46558901514d694bd1aad0b0e11d0842a1289680ee14ae852c42d2a90cc488a07cc432c81ef90ad4245e123aa1969197c8cb6065f833d80d240d5b0263229ad16bc896f03d2a273d1b3c1b2920268eae14ae90aa122f82639098ca46e522d0d568200216950b4c8b5e503f8172409740f374204a17c436c2895a11d6a1c51151e5e3648aa295e14ae90aa122c21969196c069248a50a575228826390cf88cbb069388d9c535c10010a58895b0257012b01eb68409479ba28d8083c05f10fea1b61852ba3ffd19560a6b43492349d196c0cbb06ab019f00d7024042c4308ee4477a1084082a10260be21dc43c49243003df215a9215414b11ffe8b0603e621ef90cb283fe0a588768521281f310cb28eca14ae852c47ffa32ac41b00f3742749e36852ba14b11ffe8f7f44eb89005194e06590808a1f310a180a6b43492349d196c0cbb06ab019f00d701621520289011160c07be4f148768895b05a582d2a805916fc316a47fc1efa0b1410f62e99056c47f923540b4b23ec42c008fe00b101f3214ae8fff46558143014d68694465f81aa80ad20b474597816103e0c295d1ffea3cb03e6232ac0a180a6b4349234991a4e8cb6032e032ec0cb40d5606670345819ae067c0b10a8f59160c8f5647a8086b0ed1040042d2a23b911de84150204a22ed08421635256b238c238f08f642962311c08dc0b0f031821c651c6c871c43620363c1b2c06d6037a036ac20f20479453d21178ebfc8e8442180c06480da542ca7ac8c1c3b4416950958098e42dd099e8ff20f5b84b7040986c3a36390d880d8f038a01c788cf41695096c213d42e5176391bf8c6685ef904f874791c78603a1c510e2c90ca03620363c36920e3a071b237385c7096a84358e4f829626d850be20a36038aa46cc4d5c598c4f5c16991b0e86ca501ca1b101b2c0714038c81c30180c8631431821744b63c1c251c2c86c406c781c500e32071e06032301d0c6286304322104f82d3231990c6286304613018448464169512ac14a20ff9a13240b745ee21ffc236003a081d780f9007f2107f8ffa91ad239ac1d4c0f7a03e9083fc7dbc8d390a1c0e66074f83e1841fe1f32172c0b970a0304004477a23b908b46c0246768e7e03ae01f181fbe20ff0ff504004263226390970095a081306804340a32d80cb8065a066d83358cd0c32d83424100108f4a32a44530229c08a80726074f01d601d7c076248ce235d9196c066a023b08c1c747410a4080288f65186222a8115c04850243012081d8c8588063323ffd0b3c210c06032301d29ea8719438d21b100d8c0709071d038181c1c119e0a8182bad191c165a460c8e8707cb01fd041fe3fee23204702080288f64296216992338a0810a65835d91aee86bc46bd235ed196c065c065d81978197e066a0340034a80d340d4f034281a780d4406a00356033fc0ce00ada1161210e010ee043c04870243c0e54040a03a32162042180c064603a53d50e32871a471b21b100d8c0d8f0384838e80db80dda03688540c20360452421b021ac0a720e4f4477a6684115e0e5f44fb2171825a4100108f4a2ad421d021d80e640e770b6283199180c8c0745f5017a4136e20dc0397239690bf405f005ef05b6831f4898144b822a74386236580d94471e450c0f9a03c608a888e3c119847743ffd1b0e8d8e501ca64100d880d8f02f481e910e28071e0603210d8233c0bea081601e650fd48f5a504e22cd80ad2089602d0a13710acc898602ac04d182c408a0c44a0301a1ffe871650862363c1c6c0630493e84270185e0f6b43e1211a80b322bde080285a6463323ffd0b3c063e459d82fd9191c0bdb02e882e980ba417550208212d0084a1966057f813b815b60a0e4389047a4240212284486878203fb21620449c0c06512821c250e1886c406cb01c640d948922210a96c40e330714438b21b101b1e0d87071b018c5184e07b14cd0847003b7423d918cca17c10e1a1620440285110289028980ef2222d438a21c590d880d8f06c3838d80c628c2703d72668423801da60a588c064603a2fa80bd2221d4384a1b101bcc0719053d218c5184e07ae4cd08251c3b4c42150e328e37436201b241b0e0dde037c888100f80a21108cb879082d3285500f3884c805ef0408c0b7087a642e882e9809b48505025b0f6b82d322a380bdc7f0a11ec852c42d3231992320210c06032301d29ea8719438d238d91c6e86c403630363c0d9206d6037501bc40e0007050384838981c7406d4036e037681c0c06f4037c812252036102c0a81818f917ec92a90647832380ba20ba602e905424155485490b1b04700096821cc053d26d040934872211ec852c4527024e813bc0aff027c02b6c29b42bae18cc8f9a03c608664180e85e910d7a38590e188d8f06cb01c780d94063e45ef817c00fd487a450aa0465d080486ad0e3c8d8f06c711c782d2a169918cc8fff431f2406c40760bdb03d221fa90b7085690220043a00b920ab74268a2dfc5af423d918cc8714438aa38b90d8806c603648361c0dac06ea071d037681bd40489431f26c9c0a5891c007732668411de8f6a4457814700c2a0a7a427ca29384ef431990c720c6e10aca58d842e6871443620361c8cbc3019180e85f802f4885ad0e3c8d8f06c711978200216991ffea15c101d816e1203607ea42dc81e9121d00569022002add28ea13460e188d96036511978af80854d08041c510d8806d6364f212d1fff213c0264085380f489904238f08f642c408430180c8bea02fd053d50e3286c4036b01c241c740489480d883f80f348f36425b04da904e284a041fe11c747ffa361d0d94a0394362036580bd207140386080ec0fd490e80220015a4156e93942d73040042d2a169918cc8e3a438f21b101b1e0714038c83858180c8c0745f5019380bf405f802dc216e40b880b5e4ff9a18b8172e095707ad210250894137220ba125e48651b4982d2a12d82944098744ed016f00a028b9616bd0b963223079948c811c78310818c10e32871a471b21b100d8c0d8f06dd037780e0a0709072381c480e2c20aa08cf0301d24ee17d20b1052ca1b6c0dbb06ef8427d141e844c098105a6471d21c790d880d8f038a0385820a4301e0800847a421c821d82684832c78fc16951aec86bc465b032ec19ec06ac104e21319131c872e44b7921783988489941388cbb1a4f04ac131d209c5056032ec0d220d27035e205e8200211e91adc86ba465b032fc0cb40cdb066d0120111de88ee422c11a08319218d91aec8cb606b3835b8183c316a131c84ac4147059c023812cf87ffa16890c588b2e06178ca6820021695131c84c644ab825bc12dc820e1974067c035602639095881fe0b4c8c064301217082fa41001080284aa04ab813e908128462020f0410820021695131c84c644ab812b0097204b8100e8b5e82fd04e08a4b8a57859b05a282d2a80a85af415a4593c81d43814100511ec8456074d23a6d3e4681d228862bfa1b6e06ec025a09f68ba7901185af218d90d588cbb0d7905a546a7a8040354c11e914ae8d4f4355232d8197e0cdb034a048b4240452b02d1429184bd4295d0c648636429281460535c295d0b4a8b5e44ad8146814d68a470291097a852ba18c90c6c852529791011407705a54263280a9173663620c648cf6467d232d80cbc0d76035c818d90c3018b20a588a7a46f3256acba6440788cf42cbc2d14361d0d9486c406cb01c500e18101e180f05a5467b233e9196c065e06ab01ae4369e2d7a40341002080085a54335033d832c6a0090477223bd131c8b5e4210810541ab68409465f8cbe84c72131912ae04ba081305a543e201f24244c86924693a32d819760d56033e01ae016bca006098d05a546b70658d173618b20b4a8ffe2cdd1b4a0b4d18f00b4504094c6b8c5a823d27ff052bc6cd4204c336c2100063246bb01b08193618da118e23ba0ee8074c23930ffe2d0f06fa437e21b100d920714071f144f8527863e8aff8667c3ccc42c42d1432d81a1e068c04ed12d28200a14b10b4c84e9051b07f21129c04a8078383c381e2e1fb809a905a64633230380c1213e608028714438aa1b100d8c0d87037286d00208413e509f088af02551f2c82d3231993f8685e80e56990d82229fc082dc2174855547eed0eb40fa707f507920f8e47e8c3f4887613f6506e44372a1b100d8c0e3a038a9e3a8fd421b101bf40714055da6d8520228e3e42ab21b2437e41be81c74101102ab15ad8fbf1f9c8200a16990a840fb60e94256b52a2237ea08029f91026b212c808208d8746c721b101b1e0dfa06fb9ebc8200a169918cc86e44372a1b990d8806c606c78361c1c74071506ed8104136c28462025904045181c27da0802881a0fbb87dc13d0c101148531f1882d323199181c0c0f0304018240c707dba36c291c32b5b052c4fac86d8514de053c0fae21b100dc21f38027ca7d883eb426ae0dca8dce4363036581bde0dff3e7f06ec0fa084f98fa88996838aa1c590d8c0d8f06ed037ec0df01f3f09f3040147ffa16780c0289be0f9c013e508c21f3d4f9587d050d8806da070782ce8084a24ee1bdc0dfa0f8c215c855fc23d93e6404894f8c2542836b41bb11bb686c406c781be80dfc7af211ec846102b901225157e95b30dad1f2211df0584054f0237c3e308afe4a218dee845788ef837625530507419a90cd88cb6032f0355819f458860a589e5b0f8b214f0ee241005109c2aaa0802852c4f5902a383dc41b614c8201c510e2a8716471721b100d8c0d8f036481b580dc20700071d01b500db806e5070301be01bd40a7a48cb87bd5088c1ef1420822b6d0b08543218cc9b5f4ef50165031f423d90a588c66422302238118c04894295014a00c7c899602ca0135115dc861412d50401447b214b11ffe859e0537832b820228e3a471da1c791c7c8e3f436201b181b1e06c906cb01b901bdc0dfa038a036d80e100d8e070b01bf00db006014f5da16103d7884460447010410912842502121ccd82ab0abb8200a16991554884e02e9010410b70844604b384d68200a16993d180a8e0f50240451c748e3b436201b181bdc0714037b02aa90c02884e02e9057502a94100518cc9b614c8201c510e2a8716436201b181b1e0e3a039081be036d00aaa431f221383bd4844608210cb624f508f6429623199151c1e860efd1b618200a23d90a5885a64537840451c748e3b438f238f91c7e86c403630363c0d920d960376037e80e280ddf06c7037581c2c06fc036c018050aac055c455da2ca80ae2057202230122513ec84f942082259813bc85b8446f025fc0ba2283e11ec852c463322c6c163e0a8e02ae237e91bf68dff436201b181b2c06e1036801c541b9c1b61429e1cf7847b231993c7815bc0f1b22c6c163c0b1f03d8a2a3808c005893c7307b442c49e3588089b6182ae22ba92b501bfa3c5278aa0b4c8c664607018200c120a8e0230015d909f2870446cb06ee88089e26838f2363c1b1c47023208470220241ab208028445056b8301d0e2a87164717a1b181b1e0d96037281b301b4c1b304229212c8084821be080288f64296272a43aea1e060eeea21dc10f40739472fa17c4146c77fe11ec8c6642888289c0f8085f1022282b5c13569b50180f0d564d9986ac838a21c551c5c86c4036301b240dac0e3a0390837a836d00a7a431f214a83bd4888e091315a70ebf21b180dc406e5364705a64633275f90ca205f8036306354d9cc1184e66410050a5885a64ee707721129c04a8077f23bb90be20445056b828d8180e9b50134f040142d3215000a840f9f42f89be18edb275b41d540fba447b23199088a0ad70603a1c510e2a86c4036301b581bf61b27458d82c7c2af4100511ec852c47dd217c4088a0ad70603a1c510e2a8e2e4717a1b100d8c06c906cb0361c0dac06e10372837a81b4c0452421207651146c0a3a074d01ec41ecc048942082226c106c6b7a0a589cb504d5a29e91376265a13ec852c4376237691bb686c403630363c0dc20de7038a81b9814f48600426a213784cb42938244c14b118cc8de7038a829e90ca2180208a48e2f46cb0da68296229bc0a74053c032c032b8396a1d6c42f88fba847b231993a361d47424402898144e0ef607bd81eb90f809d19026a21b910dcc8dce43620363c1b2c06fa06ed837fc13de84f8457382b98088a5682080285a64633215000a840fa707db018f915ae04452b6b0fba4200a169918cc8ad70222874e5129c1d1947d383ed83a50863e48528dfa8200a71d836609b2e4372237390d880d9606c381be81c740dff0212074a03a488f07078b90118200a16990a80054215770401447b231992e981b22441b82afd15768b1b0aad08f644871c7f847b27451090a048603b09d008200a23d918cc9d03451381eb909640ad70222826ad0dc886e5436201b181b0e06d00e5b041087e3073c40f6210114d8f038e91c7c86c4036481b900e280dc7056b8111408a4860144d5a26f84cb410050b4c84b204b3073150d8806d90372037e839961011471da1c791c7c8e3f43630363c0d920d960374036381c2c0dc7036c010410b708445047b226ad132c85f904bf02719089c048942309599859d093b84471599847b2319916360b1f056b811142af4100511ec8c6646c3838e808209011458d82c7c15ae044502af237ed0d8c06d00212045282d3231990bcc0bce02f403f3915ae0601438aa1b180dca04451357052c42d323199389c1c5e429d01960195c1c9a45b5017980bd00e7f075d072287b3471a50be21c9147bd83e9c1f6c0f5e4258071ac808c23d918cc9c8745138399c0ea007ae42580135136c61b9238fe1c80425801ed01d3407b10e3090118e3b1c6a8200a23d910ee087a048781d1013569011485286e48200a23d911540456024301d841d34901144f7a38e90d881bb2371a38ea36c66e3218cc87c007cf81fa40e7207e503ab018f90e3c8d8f06c718cd82d32319938b485e638891c4442962169918cc8bce02f403d990c008a3602581bdf826a2137853d410050a5885a644a70253c09500efe47772263d0be26ffa0a5885a64e04a2d9816ce05b40e1381f000e72075603d8228d809601b62436201c500b4c86de03720263d12f60ba60c66a30191b1c845106c78269d1b8c265a0be21c21072f83a680f6207ae37410401447b214b118cc8a360258070390d8c06e203728135909a888770513826590bf2097b0300246bc4c7c16991b7c071504c7a2e98300410050a5885a647dd217c437f8894e04a7812a01ddc898f451b06f786df423d918cc9bed42888289c1cce075007bd83e5c0f5c84b0026a26e48371686c40dc91bc20df483d781d346eae0802852c42d3228d809601bda42a00150815ae04452b5b071548d984d482ca018542b5448c6080288f642d326ead1154045602420121813de86ec46ed2376d0d8806c606c781b840e120e3a038a81b980e4405b8426a256744cb414b10b4c8c664607018240e8807b4451b012c009f086ec46ed2376d0d8806c606c781b841b7c071503730263d09a89574132d05a64dbf06e89096205b84384a2b5c0d880714180f1b9e072f82b5c32086336080288f64296228d837241b8e443b813590dca86c6038a82b5c603c1699088c04620db784d68dc5a1b100dc86cc2080285a646c381c24082085b842a5018580b908e1b4363036f8084c263e11ec85a6463322c6c163e0ad70603a1c510e2a86c4036301c241bf605b842a5055c837221b990d880d8f03848376c31d616e20b2848c60e188d96036518cd837621b101b0e63360be2056a180f056a0547017c4a88411e91ffe8b2f059b06c7c8b0c4220603c1614960c11e911de88ee422c01254240446cc38ac16950c64860503030c57824608bb82dc21c251c2c86c406c781c500e3c10110c05154d1c770dde141f04b2022304d682d2a3eac0fb42d7a0d8806ec13ed0dda02dc22598c75c1b247174196919748cb6065d83378d96411140be2135a088a05f1337d0fff43350353c323616920994138a11ec852c425082518244c26584d5c10050820916310df04580901052c46cfa1b490d8806c9071d037a8d07c139409cc1e6a08f48a574263219f119f48cbb032f0349c0cd80a6b448b88ef841b09a78200a365c35f267a6332e10060b4c85e142dc2544838841160119c102635d66be20dd40dde0277050582f801c8032441064437c295d09cc09562a430401447b214b1083208870437a1225084c052808068a7a867b233e9196c065e032d0336c0cd8668609540956079da11140be21aa904cb09aa8200a23d90a588c66420c8227c110e086f454b01225118c0425084f818f91476108b053d213510a50265a14ae8fff428b0164810fc123a080288f6429623199184e0c5e43100311c0c7c89de028e013e514f484f84231011840968886f4244a17c0084a04240427024e8852412250c7c862002ce0ca6847b214b108a4889b0244a28e814f489bb134f0a5747ffa313c1956199f0c5d816951ffc19ba03df039b80fbc0754076ba3c990fc287e007e303df81f7c1a854cd4018b118b48b9b030c0305c32b4463e0800847a452ba16951ffe8f5f4d2d266591adc8d6f435c21ae50d748cb6032e032ec0cbc0cbf032d0336c1aac0d760361033bc0d520cfa066d023bd11dc9a3945cd8173009740409420a811602c4284804297024b80b448c9b02c8918f8200211e90b4a8fba456b868dd1adc8d6f435ca1ae9196c065c032f032fc0cb40cdb034c034ec19de0cfa066d02aac11de88ee4d1ca1730097405ce0204a11600900892e024a8acf82002657452bc295d0a5885a54319218b118b48c2f05cd830d8186e06180cad0658d1edc918f465b019000c820668066d8347c341c04c54263212a809ca04e603d423ced0a4c05f1051b0111409ac86e44372a1b100d8c0e3a06f38404453d411e911ec8a57429623ffd0cf88cfa465d819781a4e06a903360168911dc8b2e059b0231c11ae8480420f0122833c80a6b4272813980f508f3b4293017c4146c04450cf4a1b100dac06da0244a226c49dc10051b2e06e40437a20d826b410050b4c8a3f0292a26b8339e86c406cb837e80e20086f42f0a20dc083205c2055da15591bec86c606dd8377cce6c36e81bbc04c0141f0a57429621315098c84aa027303ced0be20a3602228135913ec86e646c78ddb826b211490dca86c60da1047a452ba3ffd093c093e049f81da01db60e4e0747066190900954b1add09db09e90400423d223bd114e0d6e435d232d8197e065a066d8336811de962711dd0a57450d014303b2c10050a588506450721498084c1302328c18350737018c91ffe998602d2265e11a9e9917065b018b118b48d76030c0305c31b4295d0b4a8fff449f829980a6807654747018b1216c8b9b066da1319196c33da08008a5742d2a3ffd1dae8f26449f828680b48862c435421aa51736065c065d833bc19ae067c32bd052c451b811844fb4100114ae866a0677033d811de84c64262a1054ca3c100114ae8d76435e235ed196c0cbb065f819a819dc0cf6065d019c011de88ee426321315082a16270273095f852ba16950c648fff42c8864bd0b400ed74793228680c588c5a45cd818600c6c8d76465b019a819ec0d670477a131513ce307a1cdc0a574c95228680a1855460c648fff4316218600c6c8d7646bda32d8197e066a06a7819c00ea80ed7485b045605a3c3ffd1adc98fa0d710a57450d01430321e19060ecb0c3607ffa2cbcc87421a8c8442a5c57b4169918cc85e605e706018c83021ac79343ca910d404361daf0d8746c721b290d880d8f06cb01c500e3c070c2037059121630cb6065d81aa40b488b4742c901644c78418c91ffc064a17df047a431923ffd19b60d762171061613ed18da1fff063247ffa35590d588cb6065d8353c0d786376196c0cbb06bb01aa40b488b4742c8903d82d2243ac5a3c18b10cb48cb61add052c4384a38590d880d8f06f3036bc20f229ea0802885a3125047a431923ffd1aac86ac465b032ec1a9e0cde035e01691168e859202c890b88ba8062e01ffe8fc745830ed782962313c0cb218ad46c3a36390d9486c406c7836580e285b4208028a5747ffa3ee90fc40f9b077d03efc0f7c0e6e03aa01f781dae893f02c103eed31220f264960842710e3286c403708373c1c74102c0b61010c42084100514ae8a170bae862041ebe92c1084e21c650d8806e106e7838e82d840410441b964e8200a295d0a588c664bb485edc306a17a64c1a2256c14d4052e052f813982f588f3b42f8018f90c9205290ba9010410822041a041b86199196c614a08008632432d0343c0d180d6b06bb0102518740636460d060f51afe8cbb068b827a913dc89db4473012e05034100108f4863247ffa1af8307a0636435e235ed19760cbf065d019c0081296a0422c812012d5c8590059f05a0cb4a43ffd0b225a862fec92c1084e213b90e3286c40dd505691fff04004200a11e914ae852c42d2a18c918cc8fff4bd32256c2fd08cb60332033d80d00068a034d05d8d131c896b05bb85fc81e7685f00bd6a18f90c440649029485d48082084110bff22968145c0516031b235dd0d788d7b432e032ec197e0ceb065d019c00812848042100108409308441059f0ab78200258d509d817f607b7212e013f414cb081305054960842712d2e377a080097b84813213250880087f067f25985197604b823d10a5742d2a18c918cc8cfb0687835d80992119c0be32197019ee0d2604c722dd82f9e06364324818f90be00f3b428a85ee114d697c80d050a5747ffa1644145c0c874535a35fd2c748cbb1a2f0a574319231991ffe868106bf05ee01e7685f0031f219240c6c8591051716a18b2a8a57852ba17242f5817ad079da145412ac1521467b2587467bc5ea02d34295d0b4c84e6079da2f78258216e20b4a8ffe05af235591aae86ac46ada32d80cb80cbb065f819900cd40cf6069501a681a9e0d5f035f033ac19bc06bc065f0175823385e322a2416e20800977e0bb1a263912ac095a02a301025084004210b0a023a9156e845908830a574296218c918cc8fff452f813981e7685f0031f219240a520620031b21644168c8c8748e9a18281c8e969718b70e3a438f21b101b1e0719070b109c87ff033d81abe098742632256c2eb416990bf816e1471d25b690d8805c420bd159f08030401420d020dc577c1005109c580e2e94871e46c7836380802842c20f504014296240440858086a02180251c08208d874362a36390d9086ca436201b181b1e06c906cb036a80dd80de606f581c080e280718038c81ba00e480daf06e30375c0e18102c0b760301908a00a574b87229980a680fc747ffa16040f7c0e6e03aa01f781e4c8fbb485b25bac2dfc0cdb47afa13281e768cb60270a255819ec483214ae8fff43f103efc0f7c07de07e3a3c990b02050c07dda5bac1ebe96fe026505bc479dc23d90a588c6645ef017c02abe8a96031f230b80c4805290a7f858ec6534139809c484e1451f825aca4dc4124633414b118cc84600aed214d80a4c052904ef018f90c8813e618cc85fa0816218f90e1286440362105e82d3238e90e3c86c406c781c501c2c101f180d0d8e4a769011838c81c780e1846520e128e1643620363c0e32071e2a5d05c40b7116b8438a21b101b0e471e0802852c4633210980848151a4270a14a42ae2132a2c9616960ad811c746c721b291b1e0d96038f01c30202240d20a88106208f4863247ffa353c0d7c0b4642cd02cd809008670465f835ec0c6c8c1a190f040042d2a19a819ec068a0475227b908420b76098b06c40e330449023214cf83192319908920464024c233ad0cb80d77031b219240c7c94ba1c7504b808130cf606af854840bac263a0e128e17436201b240e040701057524b0456dc11e90b4a8662066d8355809008b5e422481190153404ba108f059c02fd11cb85af217591aac8cb61abf0a57428b0116414d688ea427a227ec4edc33590cb8345a14ae8664034001a280882851504cf258d5099289db467f232ec344414544cf416480b220480431b214680a4829ae08028836020d16498b0305468294863e829623ffd0b3c0c270318a1c690d8c0dda07030383813ec908b0577a28dc2cb41670244c256c2c6a898744fd09db88c8119782d2a256c13d48b76131d047a42d2a3ffd11768592048b02add0a8c85be05bb8c5a8200211e908b404590204a1190240416952a78263a1ffe92460fd50cb6032e033ec0d0204c9133d0fff472722c183a2c1164240411e914ae863247ffa454c0b2405910240218d90a480464093115880c7d0fff4afd076585bf82ddc4c741644643c100518cc84260ac9951a8af68a578293014a0af9c1c241c7440b2160c1e661ffe87a44583076687ffa3b3d160c3daa091289de023084f9820021695094c577a0a180a171dcd05a542632261d0b78257e117623be0b4c857445752171008c030ba14ae8c1705170c87820021695094a09871dcf08f642962118014f48479451b90b08ae384044180e8714438aa1c590d8806c606c78361c0df40dfb037c15bd871d21c791c7c86c406c781b241bdc0dfa06c701bf00aac545e0b4c8c6645e701f810ad411c04ad60601871d22aed0d8837ea0dd086c61c77063e42dc2513838f4543c55dc1c510d88361e0e448aef46c78e078296217e80a520600453d238b90d9237aa0aac2afa084c0424137f0c6642f7018010bf4485a1654249e1bdc86c40384838e82022469a0dd086e943630363c1c760e1f2b05122c0e2b06c60e430636432421668923c12251c7e8d960db10f26421715808292107585d3a189031f410050b4c8e6f075501f381df607e007e303c990bb40bba043310038300226e826a418010be018fa0aec8aea43228c2e8296231990e12870a470b21b100d8c0d8f037201ba00e3c12d3031f217e8a5dc16991b0e8d8e436521b101b1e0d96038a01c780e18101124f306ea06ef013b828243ff80eca8ed745df877083630ddf83620dde865b0cdb8200216950c648fff4257020b816bc8baa026322e6c18ac8c1e463f8164455bc548417562d7a1ffe878c45830ec787ffa3fad160c3b6e1ffe8fb74583076a8200a20e8107627da18cc863143182184482ac277827cc336d19be8cb6032f01a0019fe54822a3a319a0bf418fa2a3e16960992133a131c8b97130f064e03280afa835e119c8200a1090084c271a08028aaa455da2a78083210420d881c26214a4046157e8c0746fda1b1838ac2a785554429438cc1b106f7423d90a588499049b0a7a82d2242a433e4169918cc861203081015847b214b129f20aef42480247853d423d90a58891f04930a7a8633218c50c6090854308019381c2c863e46c7871e8633219400c9c2bfe11ec8576492f8574866d8480823d2295d0c648cba465d833780d780480431b214580a44532e11ec852c4463212040920091e215708f6463322c6c163c15d20d0a137208f48cdb067504b6c2404295d0cb48cba465b032ec0d2406bc29230cf6467ba32d80cb80d0f068b0276c4f5432d8349428b8535c14a427141b100e3242720c62863043080188431f417e80bf013021c74871e43620363c0e320e1624fb063648578d4f852ba27b90d148d16465b019701aec0d2629230a57425b01480a4dc1699134e89ab42e3096a852ba145412ac0987467b219f1196c0cbb06bb0349c233829ae0b4c8fff42cf017b80b8a49aa0cb833de1ffc148607972177879343ff8177c05e00fc3040042d2a3ffd168c8b2f059b016682476147445eb8321d09a28ab742df020b82a34100108f48a5742d2a18c90c6c8d77435e235ed0cb80cbb065f833180d0a0cba034401ab00ce004804247250dd17ac0b5e42fb0514c14d684dc423a025dc12de09760204a22d850dc295d14b6052004ed944a88088c0786c78e168777a311c3c044acc71b4306c28828458160f086a1e5d086a0edd086a0ee9086a0e9906c40e0b0c270c6304004204a2a6812ee09b644cd027a8117488e60473884782002169509a28ab7441702dfc2a34100108f48a5742d2a18c91ffe865a0331019a019b60cea033c81a101a760d5606af035ac1aec06c209e921aa10d54865c065f819c80d020d36035a035f80d2813e209fb81201145e048e49ff018d90b340a4705f70326d14d68ace426e22e68108c04fc05af212f108128bd6272905a545eb81345156e8c8744f382dfc3074100114ae85a5431923ffd166c0a46096da4f940c6c851805eb81345156e882e05bf8102508444abe0b4a8bee09ea8c9b823d216950c648fff42c88164824601153031b2120117dc0c9b496da2b3909b8857a25d9047a431923ffd258893c3459782d190b2205920918018d909008bee064da15e496dc100108f4863247ffa4e2523c08b3602cd0454c09008636491d82f5c2728040944b713b1828401480535c4cad25ae13a1469b234dd0d388d3a432e032ec0cbc0cbf0693035a819ce06c0068392e682d2a2add156c935b02b10321d108e85be047301519091c8696465d8ce682002255c09a28d064683a1978197e0ce7069d01239082c2ade0800847a452ba18c91ffe933845230296814b605200523848c009008c3b031b22d1917ae1349055ba2ad90ac40ac60995a4da50804045804130235c091c88ea43392197066b410010b4a8ffe0204a4d4826b60c8742df02d790a8c8b9e4695a2ebd0cb81ac20b4a8d7f4360232ec0cbc069606830151916fe13460b4a89af04bb8134116bc8d0642df019780d80321e080085a5469ba1a711a748cbb032f032fc0cf00ce703600341c091c8c874268a2df813ce4ca208f48a57431923ffd25f0048042c9028bc168c859a031b22f5c26381327432e01a90583c10544af433380ce40681069b035f8091c84d1455ba321d105e09e711750a574983012390ce48ce64673a19d10cb80cbb032f032fc1a4c0d6a068301a700d820a6b4268a2add190e8a1602e0060e852ba169508e80458022c829ad1a4c865c067781a041afc04d14643a2df84af416950c648fff459b04b6d168c8591031b22fb8193684dc4567227fc0b9c187a14ae8fff459b02918934c295d1ffe85920905a28bc08e8123a08f48a5745230296c241612021ffe8b3609310cfb034212608200210a810ac102608dc4b2a259814b214ae84b602900500829621898149e4ab60be00a3b1357052c43130293c0a0c8a7a451b04ee87ffa2d1d166c4aca18cc8709470b241a90d880d8f038c81c780c6086314310104785d5923c85af22ea82634363c38b43ffd0b4890f7168f063249538fff88d702bfd141e8a9e098105a645af92a5894c8437c9514319918dc0bdb249105a547ffa4a6423380b4646a7a32d81a760d56252505a546bba1af10cb80cbb034f01ab023c22b3a0802852c463324a1c0c7c85f805d3a1801085010410be9052c463323ffd0b3c0c6e028f02cec14f48aff42388a5682d3218c124d018c60d18281a20781802210a301a1ffe859e02a4018480c628719438d21b100d8c070007030383815b605960ae9126609310612062305b88675a19d90cb8065e033f03438099013660922231a0e28871643620363c1c740e3621250fff492a03b69160c1fba1ffe858202c08ee687ffa3ab90b043a3e0dac86d84362036580e320e3f21510bf60c010590168d0b060ed908f6463321638163c2bea0d9238de0c6284f9438d21b186ed42ea85af411e914ae8632451781460871c18c90c6c922145eb8255c268c18543244295d148c0a4721d10a2f14d706c6039086488334033a80d080d7623ef047a452ba18c9143c0a1f14d70a57431923ffd167c059a031b2146017ae11b102a30ab782560b5e831f218500b28192208f48fff48f02482c166c1202165619221976335e12d6261e08800a5742d2a18c91ffe8a2f02c9029ad091c8a47022c818d917ae0c874268a2df8307416950c648bc702f20566823d2295d0c648fff45a3216440b24063642402291c17dc04dc424c240bc12dc235a197410261bdc86f9436201b241c740e37212505f616bd0a5742d2a18c91ffe8b4642c8818d917dc0a47026e240bc19368b9b0c3d0632463323ffd165c059a031b231f80c7c8620194d10301c6f119708e007658200a10c810b610421a4e29ae0aac8714436206fa88438401823d218c91ffe892e059b823b90c6c90af0cd50ffe035881ae0175c18aa0d8c1b960a9c16e20bd40c16190f119f0e2d062402fc0ca6828c8c878240219c10b340cbf06bd863686f721be10d880d8f071d01c588cf4233c204c363c6dfc301d2074301a14ae863247ffa1950195418da08028434042f84108633218c5218210480c01058821ed05a54319216a816ac18da1e4c8bbe1f8f042108130400452ba16951ffc0fff453d814f814fe0734073581d441d4c077c07bd01f480fa80faa07d721f600fb2040402d402d5c20fe076a449f844bc22d6457622d2100608028f9b480f21c311b2c0432042d81b282084361d0d88365e14ae88eb4477a142446bc14b113ae114c1f3705a448a98b47823d223bd11dc848c04970480823d218c91ffe8b3602cd01201164c18da08028fff42190216c0ad8041046c3a36390d9486c406c7836580e28071e038604044180e8c0642f482fa820740f9e489a040cc5a3c3ffd166c059a086f043a02d24100508f48a574296218c91ffc0fff46538195019540cab0533829a80c6c8fb746bb235dd196c065c0335033d81abe0669034f023b91f3685d602ef0275c0864085b02b6010d80820879146c3a36390d9484c643620363c1b2c0714038f01c30180e8c0645f5040b00aca90c307a721254096c235e176e05d80b71059a21d106ca48098361d1b1c86c406c781c640e3c424a0d8807190c6106c40dad0fff42cc8166008f4863247ffa16480b220480431b219c1197e35ee0b2218da08f4863247ffa353d0d508cb6032e0336c1aec0d360240218d9164c156a0c800c960c6d06c40e290fff45978430d20642d1e0e28871643620363c0e120e3a071b107487ffa2cbc563c361d1b1c86ca43620363c1b2c0719038f01c3083a41201166e18da08f48a5747ffa1278127c12020b3418da11b41226196c35da18cc864e0328057e852b0a7a84eb852c865d86a982d324260633437b90d8838ea0a58893b457da14d815bc19220a58852a02ce093b82d3218c50c60861220a706314318218800c44063e460f85b882d3231990c628630430801848208418fa18cc861006470aef88398c66842f0219c208416990c6286304309104a8535a2918240421ac7cdc122508208daf46c78d8e82180410847b214b1094004a20913103e168d105118cd0714438b21b101b1e0e3a071b018c50c60861020ab0c664384a38590d880d8f038a01c640e3c06004318a18c10c20413e0e3218c618cc8714438b21b101b1e0709071d038d8824c188031f418885d3c18882dc417b82dc418c1209c064e0c7d05a64318a18c1183e05d10b71063148230191031f416990c62863042e2030fc2dc428e815fe865214f50592090105980c6d0bde0b710896090105a64633217b817be405618fc18fa180e902c180d0ac746a7a32d869dc1b2437cc295d0a4004b609b905a64633217e40bf405b845ed863e852ba145412ac13460b4c8c07460322f780bf216e20b4c85dc02ec85b882d323199180e8c0645ef017c00b7085f80c7d0d960e190cbb19bd052c4633232b80cb018fa11ec852c4633228e8147605360244a18f9113605fa138d05b8420821c311b2c1b2a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17495 21590 == pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17495 21590 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 24 (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 84, 137, 145, 184, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106
