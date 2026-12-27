import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 4496384003))) (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 12645390409731)) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (leaf 40133315338247))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 110512261111943)) (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 96217938911367))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (leaf 120295719821861886777966726))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 122109329903209914249134212) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 26))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 3959660571)) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (leaf 14698127515))) (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (leaf 14698143899)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749201)) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 1335331) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (leaf 126945623585576177102004386)))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 100617059377319))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 92919941079177) (leaf 101716168319113)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 95119232770189) (leaf 103915460059277))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416605713)) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 33538661720085)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 134702591025317) (leaf 134702859460773)) (.fork (leaf 134702322458773) (leaf 131781917177864399489368212)))) (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 93696104730989123407855638) (leaf 135802102669463))) (.fork (.fork (leaf 135801968320663) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558553) (leaf 35737953542169))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288703145)) (.fork (leaf 136902151184553) (leaf 1531963))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (leaf 138001528610971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 106115691372719)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 192) (leaf 4362575921)))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362477601)) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1613893) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907840311429)) (.fork (leaf 136617030286623793684693124) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (leaf 137221566956385805480247430))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (leaf 99135164195684672269221896))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119310502125765) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 113813212455051) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (leaf 121509793849485))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (leaf 100948774286038799349235726)))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 122609439695047)) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523123217)) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191137255437123730) (leaf 103367511432038939215151174))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))) (.fork (.fork (.fork (.fork (leaf 135804250415255) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 136904298930377) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (leaf 138003542139035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 52232641437727) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212065) (leaf 123710025179297)))) (.fork (.fork (.fork (leaf 123709890961569) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (.fork (leaf 7181459523) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 131407277777123)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)))) (.fork (.fork (.fork (leaf 1925227) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 110016824881924623630630988) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 149916247450678124873580752))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 2007157)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641107641) (leaf 136904835801273)))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8255266907)) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (leaf 17114816747))) (.fork (.fork (leaf 16846315755) (leaf 16846250203)) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243728959)) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (.fork (leaf 141304358904001) (leaf 141304224686273)) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4292877) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4292907)))) (.fork (.fork (.fork (leaf 4292909) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4227397))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4211019))) (.fork (.fork (leaf 4211023) (leaf 4292945)) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4227433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4292973))) (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4465183))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4407687)) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4440477))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (leaf 4424109))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4555183))) (.fork (.fork (leaf 4407731) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (leaf 4424125))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4522433) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4407759))) (.fork (.fork (leaf 4456911) (leaf 4538831)) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (leaf 4473305))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4456937) (leaf 4473321))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4407803))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (.fork (leaf 1138707) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (leaf 1925259))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (.fork (leaf 11275493416) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (leaf 1794067))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (leaf 1925267))) (.fork (.fork (leaf 16107044883) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11544059948)) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 13087637548) (leaf 116559775957036)) (.fork (leaf 14698250284) (leaf 123156845821996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 16308863020) (leaf 100067638165556))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080537652)) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 116560447045686))))) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13423304776)))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (leaf 1990715))) (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362894422) (leaf 1794115))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (leaf 876611))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 16107044931) (leaf 1990723)))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (leaf 16309125196))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 14698528846) (leaf 123159127523406))))) (.fork (.fork (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 15034179680) (leaf 1925211)))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107921520) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (leaf 16643981419)))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16309420144)) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 113)) (.fork (leaf 97) (leaf 77)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85489dcc3a6c3b731bc904cd456e616b619b9866d846e617161eb9852585ae615b61ab9879d8672225731d51085c472e6106614b9866983c2a3173125105a2442e616fa1f39849d85ce617161b39847385dc2267308e10eb0474e6140215398438864e6168a113984d1878e6243216398ef4868e6167a123984fa870e615ea143985be860e612761039869d87f66167617d9879d86f66171613d987c587766189615d9852586766175611d9863587b661d3616d9856d86b66157612d987dd8736616f614d986658636610d610d9854d87d6613561759868d86d6617d61359866d87566362215598a14865662ee2115987808796619e2165989cc8696611c612598486871661d9a1459841286166124a10598ad087e6612b2179987f486e66162a1a1089ccc2d143b3309450accc256433330c9308ccc24643d3318990b4cc3b3435330925094cc568439330fe90a4cc2c542421189985a2842661f9a1f19846685c6638221b19847c84c66184a1d19876185466173a191984ea84466172a1e1987ca85866112a1a1986f483e6224330a010e0cc3f3428330ca50c0cc2a94203312310ff4c27542fd314290df4c366c27d3094b0735477a6140215e98438867a6168a11e984d187ba6219216e984f886ba6129212e988e4873a634a214e985c5863a61b1610e9849587da618361769874d86da615b6136987dd875a616f615698ec0865a616fa1169869d879a616761669879d869a61f1612698625871a61496146987ed861a61176106984d587ea61cb617a9866d86ea61d9a13a98486876a611c615a986a2866a6192611a9889487aa6172a16a98c5486aa61c8212a98428872a61faa14a985508212231530fcd0854c4ca43e530e6d0b94c230c36530e4306fa44ca6168a1d298694854a61fd2192989488387222530fcd0f14c2f542c5309d50d14c214424530b9d0e14c3ed413c9142985a2860a614a21029872283d623f930c6b0be4c29ac37930b8b09e4c3e2c3b93093b0ae4c3b6c33931d8105be4472614021ec985a285b261f9a1ac9866484b2614a21cc987228532616b218c98b28831aa21930a010fa4c3f342e931c490da4c3eec26930c7b0ea4c2e2c2a930c4b0ca4c24ec229309db0f24c2df42c931d810d24c332424930b270d584712614021449843886126168a104987e687e261346178984a886e2628e213898c78876261716158985d58662618d61189856d87a2616f616898bb886a263b0212898780872261d02148986788622616fa1089869d87c2616761709879d86c261f161309862587426149615098665864261536110987a58782613561609872d8682617d61209866d8702639e21409876686026121a1009847187fc6128a17f184ac86fc6192613f1848c877c625e215f1857c867c611c211f186fa87bc6103216f1846186bc614520e6c8978c6d8416891cf184a8853c611c215a08c78c326c21e3093b0fb8c58c416f91771843886dc6168a137187e5875c615b615718684865c63b02117186a4879c61a1a167185be869c61d9a1271879d871c614960cda8a38c21c430e30b450838c2c9c3f631a510bd8c2e2c37630fcb09d8c34243b630d490ad8c343433630ecd08d8c336c3d630a4b0b58c3cec1af91ab1843884ac6168a1cb187dd852c610f618b1873d842c617161f3187c585cc612961b3185ad84cc614d61d318515854c612b219318684844c6104a1c508f18c238417d116318d68868c63aa212318500870c610e2143185a2860c61f9a1031865287f46154a17d1843386f4613aa13d18ca8877461d3615d1868486746171611d186a487b461a1a16d185ad83b3235a30a010968c3f3439a30d4d0a68c35f431a3093b0868c2e2c3ea30adb0ba8c760436a308a509a8c2a9410a91d518f28876022aa3115104ea465462ca20fca88a8c2e3411c51e51856d8594617161a51849d835f224a30d490e28c34341d99145185008614610e21051842087e461fc21791860886e46150213918ec0876461db6159187c5866461436119184cd87a462e42169186ea86a461d1a09e48948c2be439230b450a48c33e41905189184388424613461f1187fc85c46140a09588d88c280426230b450e88c3f342a230f490c88c232422230cc90f08c3fa42c230bc504ac4684612321211854c83552382309a30a08c35343023090d0808c548411c51fe1874983e8a2fc30a010df0c3fa427c30c190ef0c2b042bc30d610720467861c460df488f0c2be41be91ee1862983aca2dc30d0d042a46b86140212e187e68738612a214e187a486386119210e1844087d861302176184708206236c31c21059244d86121a08e28eb0c2d142ac30fcd0cb0c268c22c309510f30c30642cc30a190d30c31a424c30e6d0e30c28a428c30a1d0c30c24a420c30a910fd0c35542f43090d0dd0c238c27430d850ed0c2514164915a185a2866861f9a11a184a887a86124a16a1846686a86183212a1850c8728618d214a1873686286145210a1850e87c8615220d548b90c2804364308710990c3f843a430c1105ea45486168a192184a284486164a1e2186498588638421a2187d48488618d20ec28e10c3fa4284309590c10c326412311021843887f061ffe17c184c386f0612ce0d0889e0c21c43b830ccf0ae0c2e1c33830b6706844470614fa08d68f60c29f41f6d16c18a6086b061b6e12c184cb873062a820bb68a60c3f3431830b3d0860c28f43e830d570ba0c22bc1cd91b418cc084d063c821d418ec083df22a830fcd0ca0c30f422830ddd07364790615b6164184ed869061716124186258710616b6144184158610618f614808820c3dc43f030d010bc0c28cc37030d5304a944e0610860d2c8ec0c3f342b030bdd08004660612761181879d87a0617161681852586a061f96128187dd8720619b614818438862061346108184e687c061b9a1701848686c061a1a1301847187406109a0d088a80c3f3432030d8b0880c392c3c030b8b0b00c252c3403093b0900c2f6c38030f7d0a00c35f430030c9d0800c28f41cd9) (ReplayFast.packedGroup 6 0x1a5d87748497615d21c5d86e485a7228bb04010c2ec30cc20bb0a330fcec42742f3b1e1d0dcec314c273b0d530ecec25742b3b0dc90ccec24cc233b09530f4ec2ba42d3b0ba9068046a76179a129d86998727613e6149d8faa8627632ca0d2c884ec2f343e3b0a330b8ec7874363b0d53098ec2f243a3b09f30696454761f62191d86248447614920f708f0ec30cc2c3b0a330d0ec314c243b0d530e0ec24cc283b09f30c0ec7d541dd1101d85c587fb61f7617ed863e8238a37db162d04d144fb610fa1ded8471857b61f7619ed8eda847b617161eed87c685bb616b609cc8d76c3284109112ed85a2873b61ff614ed8782847d231db08710876c2d143edb0b8d0bb6c251436db18b909b6c2d643adb0a510684455b6168a196d8aa6845b61db21dcc8f36c268c2cdb0b130d36c244c3589126d8625871b61b760ca28a36c280430db0fcd0836c24343f5b0f7d0bd6c24ec375b0d3b09d6c2e2c3b5b0f8b0ad6c2b6c335b0ccb08d6c2a6c3d5b0d7b0b56c42b4355b0e6d0956c39a4395b0e410a56c2704315b082106aa442b6168a1f2d87e685cb612a21b2d869484cb6183a1d2d850e854b61452192d87f1844b61aaa1e2d84c282a422c5b09cd0d16c3734245b0f8d0e16c2e34285b090d0c16c76d411c5102d862587f36105617cd846d86102379b090309e6c4a341cf91dcd8b8a85736189619cd86dd8473615461ecd87be85b3610e21acd84d184b361a761ccd879d853363e1a18cd87c58433614961f4d86f185d3613d61b4d866d84d361b0a1d4d8644837322a9b08710ca6c2d14229b09a30f26c27642c9b17150d26c312c249b0dbb0e26c2a8c289b0f7d0c26c24ec209b0f3b0fc6c7c342f1b0b8b0dc6c292c271b0a850ec6c378c2b1b0fcb0cc6c3eec231b0cdb0f46c34242d1b08e30d46c21341399128d87e68723613b6148d86dd862361cda108d84ce8328a3e1b0b450b86c268c361b093b0986c2cec3a1b0f3b0a86c2e2c321b0c4b0886c292c3c1b0fbb0b06c36ec341b0beb0906c336c381b0aa30a06c2c94301b09cd0806c37343feb08930bfac278c11c51bf58dba82d1227eb0b3b0efac66042beb0c4b0cfac36ec28e911f5850087bd610e216f585a286bd61bfe12f585f0873d6102214f586e3863d61ff610f584ec87dd61efa17758cea82e6236eb09d907be44dd610e21d7585a2855d61346197586ff845d61fea1e75855f859d617ee1a7586e6849d613b21c758f1a8336a28eb0fcd0c3ac268c20eb0efd0fdac2a8c13fd17b587e686ed6134613b5865e839f23b6b08710adac3eec336b0e7b08dac2e2c3d6b094b0b5ac2d6c356b0a2b0a1a44ad61a1a0d088e5ac21c4296b09a30c5ac2f8c216b0c890f9ac238c2e6b084d081046cd61f62133584e4874d6163215358d1a82262326b17e5089ac2fac3c6b0a4b0b1ac3cec1ef91a358f6a83862246b0fcb0e1ac336c286b0d090c1ac34341b99103587dd87f561716093a8beac3b2437ab09c909eac3fec3bab0d990aeac3df433ab086b08eac3e2c1a751ed5842285d122dab0e770d6ac337417dd12d587c583caa39ab0c4b0aca45356159e18d586af8655221ab0c4b068d47d56179a175584ae86d561eba0d2c89aac2f343aab0e5d0aaac2d741a5919558f3283a8a22ab0b8b07dd4795617161655856d839b234ab0401092ac2f3438ab0e5d0a2ac2d7430ab0fa1082ac31843f2b0d2d0bcac3404372b0bf309cac334c11a51d9586ce839b22b2b0b3b05be4665610fa08e288cac2cec3d2b0df50b4ac312c1cb51a95849d83df2252b0a010e4ac3f34292b0f490c4ac5394212b09ab0f8ac312c2e2b0b3b07be46c561efa13158b72821523a2b04010a8ac3ec4322b0c35088ac59943c2b0b510b0ac3d44342b0b91090ac3404382b0e1107b8450560802181587d88405615c21fe58770835422fcb08710df2c2d1427cb09a30ef2c2fe42bcb0ff9059246796121a11e587be87b961caa16e58d42834ea35cb0dbd064944b9616fa1ce586de8238a29cb0a010c72c2d1421cb0fcd0fb2c23242ecb09970db2c37641fd11365878183f8a3acb0b0b0ab2c3d4c14e5196585e483ba222cb0c2907204799615261fe08b32c30d434cb0d9105a84499608021c6585e68519612a6186586998419613e61fa5868085e961dd21ba58414834b2274b0c350ed2c39942b4b1ca50cd2c3644234b0b510f52c28542d4b09d30d52c354c18e512a58e128238a394b04010a52c3ec4314b0c350852c39943e4b0a150b92c21cc364b0c730992c314c3a4b0d530a92c214c324b0c330892c274c3c4b0d010b12c3dc4344b0e1107a8448961aa609d28e12c24341d991425872282d12304b09a30812c3eec3f8b0b7b0ca245f161f16086a8de2c268c278b0ef50ee2c27342b8b1ac50ce2c2d6c238b09430f62c2e2c2d8b0fbb047146b16139a12c586518731611b614c58625836ea318b0fb10862c274c3e8b0a330da245d161a220f708da2c3dc4268b0d1106a84751614a20fd48aa2c2cc42081194586498238a228b0fcd0f22c3e742c8b0ec30d22c2944248b08490e22c31d41fa91445876785a12308b0a010822c2df43f0b093b0bc2c2cec370b0b8b09c2c312c3b0b0d8b0ac2c26ac330b1af9060c4461618321e85856083fa22d0b1d790afc46a161f160a9a8942c2d14390b09a30a42c3f2c310b0a2b0842c2e2c3e0b094b0b82c2d6c360b097b0982c39ec3a0b0ecd0a82c238c320b0a250dfc4441610e21e05856d8581613b61a0585c58481618961c0585ad8501610561df88c02c2804200b0ea10ffcc22841fa917f985328355237f316f907e644fe61e620db08efcc62e41a1115f986ff82b7a33f30f1108fcc2a243df30fc106aa45be61bda0fe28d7cc43e425f30ac10720473e6140214f98788863e617820a88887cc28043ef309210bbcc3c841fa91b79850084de616c215e08ebcc4ee42af317210cbcc2d7c257111798500879e61f9a1679849d869e61a76127985c5871e61f16147986c5861e615b61079854d87ee61c8217b9873686ee618ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x182509f5c39043bd709830af5c250c33d708c108f5c39fc3dd70d990b75c316435d70cf50975c212439d70e310a75c36c431d70dd30875c20cc3ed70c530bb5c334c36d70ef309b5c222c3ad70f0b0ab5c4d542745196b8500845ae10e21e6b84d1859ae17fe1a6b87ef849ae1c921c6b873c851ae3b96186b84be841ae12761fab869d85eae16761bab85c584eae1f161dab8625856ae1b1619ab86e5846ae1f961eab849585aae1f761aab843584aae13561cab86dd852ae1a1218ab8471842ae1fd21f2b850c85cae16421b2b86d084cae36f21d2b8720854ae1fde192b8460844ae1eea1e2b86cc858ae1f521a2b862c848ae189e1c2b8658850ae1092182b8646840ae1a261fcb872685f2e19461bcb87cf84f2e20860e7e8ee5c268c2b97101d0ce5c2804239709510f65c2d2c2d970aab0d65c3eac2597093b0e65c3fa429970a190c65c3df421970b210fa5c2cd43365174b84f986d2e33c6134b86a98752e1466151c8aa5c28043297087108a5c3ffc3c97144b0b25c2f84349708110925c261c38970f350eea4512e34e6184b8e058412e31061f8b845a85e2e14021b8b84a884e2e29161d8b85c58562e1696198b85558462e1f561e8b849d85a2e1fd21a8b850c84a2e12fa1c8b8590866ca291709a30c45c3f2c21170fbb0f85c40842e1708e30d85c213426170c7d0e85c25f42a170d3b0c85c3cec22170f8b0f05c292c2c17095b0d05c336c2417088d05664702e1402140b87e68602e1346100b84a887fce1e6a17f3884a86fce37ea13f38b8a877ce368215f3850c867ce127611f3879d87bce189616f3878086bce1d0212f385c5873ce149614f387a5863ce1c3610f3868d87dce13b61773847086dce1f761373866d875ce1cda15738471865ce139a117387d2879ce171a167386f283c5234e709a30939c660c38e70f350a39c6fd430e7093b0839c3cec3f670b8b0bd9c292c37670fbb09d9c336c3b6708e30ad9c2634139919b38470846ce11821eb3852c836622d670b0907b846ace18d212b387de872ce2e6614b387f4862ce135610b3862587cce1676097c8b99c32643667097d0999c25643a67093b0a99c2e2c18d519338471844ce18fa097c8f19c2f342c670e490d19c2de424670cf50e19c4b4c286715630c19c494c20670e150fe9c2bb4218517d3843986f4e18e613d386298774e1aa615d384298674e186611d38a8e8564a3da70f750b69c399426851ad38625831ea25a70bcd0e69c392429a70cf50c69c678c21a70d2d0fa9c25942ea70a150da9c21cc26a71a4306394754e16ea155389118654e1cca11538a8e8794e142a1653887e830ca34a70da506804494e11161c5386458514e1516185386298414e1aa61f93866985e4e1da61b9384a984e4e1c661d148ec9c390c11c5159384e98664e14661d1488c9c3f343d270aab0b49c26ac35270dab0949c2e2c39270c4b0a49c292c31270adb0849c2cec3e270bbb0b89c39b436270ca30989c267412f91d1382008544e179a191384a98444e1a661e1386398584e15d21a1387748484e3fc61c1386968504e24ca181384f68404e1c4208148ff1c10042fc709650df1c2ea427c708150ef1c3d041a0115e38a8182f3233c70ef308f1c27cc3dc70bf30b71c314c35c70d530971c334c39c70ed30a71c28cc31c708d30e8a4438e13da0d2c8fb1c20a41a011763863986d8e142a136384b28758e1aca12648ab1c242c32c71a4306854458e1e160a228f31c3a8c2cc70dd30d31c20cc24c70c530e31c334c28c7088b0c31c3c2c20c719550ee147e8e171617a3849d87f0a37470b33057444e8e32aa0c228ed1c2f342b47090b0cd1c2c2c23470c530f51c3d4c2d470ef30d51c2ccc313912a385e68728e1d4614a384998628e166610a3862987c8e1ea61723877986c8e1116132385858748e1a5a15238caa8648e1f46112382018288a3c470d530b11c288c34470c8b0caa4488e186a17428e11c51f41cd9142387e68608e107a102384ee839b23f870a7d06be45f0e1f9a1bc3864e84f0e153a09d48ee1c3e8c2b870b8306114670e1f920d2c88e1c5f141eb51ec386e685b0e1fc61ac387ad84b0e1f160d7a8e61c2e2c15b514c387e58630e17161a948861c655414451f438672839022e870e650da1c2dd4268713a50ea1c2e442a870a8d0a414650e28ba11438e81875723c870dd30b21c2f4c34870c530921c354c388708530a21c30cc308709d30e8a4410e1e621f83852185e0e1cca1b8386d884e0e176a1d8386e98560e18a608f28cc1c3ffc123d1183850087a0e12a2168385ac86a0e12b2128384508394239070e9105ac4520e1ffe11028c41c2d14210709a30f81c7bf42e07093b0d81c3cec2607107d0f9e4740e244a1afc8a81c3574320708dd06964440e16a21e0387698580e18a61a0387398480e12e61c03874a83d5228070fcd0c01c2d6c200708db0ffec2e2c2ffb0c4b0dfec2b6c27fb0dbb0efec39b42bfb09030551467f618a6085288fec3b6416891efd85a285bf61db20f7c8d7ec3ec425fb0c350e7ec2d4429fb0f510c7ec2e442e8910fd8629821ca3efb04010bbec3bcc36fb09f309bec2fcc3afb0c530abec354c32fb0cd308bec374c3cfb08d30b3ec36c434fb0d01093ec308438fb09310c62451f6168a187d87de870f220fb08710fdec2d142f7b093b0ddec3cec277b0b8b0edec292c2b7b0fcb0cdec3eec237b0beb0f5ec336c2d7b09cd0d5ec3734257b1cb50e5ec2c34297b10210c5ec3e24247910bd8a6282cea3e7b0b8b0b9ec292c367b0fcb099ec3eec3a7b0beb0a9ec336c327b08e3089ec27343c7b0dcd0b1ec224c347b1cb5091ec3b6416491c3d876c82df2287b0b030736460f6168a103d87e687f76134617dd876c86f7633ca13dd8bae877761cda15dd87de8677616fa11dd849d87b761e7616dd85c586b76149612dd8635873761f7614dd866d8637616b210dd847187d76112609cc8baec3e9436bb0f7d09aec5b9414a91d5d82008557612a6195d86998457613e61e5d8d4e859763eaa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc188b37c238c34df103505be449be14521c6f8494851be1b0a186f87be841be23aa09ea8fd7c5abc330517af87e686ebe134613af8551876be194615af86f1866be183a11af847187abe1c860e6c8b57c3cd4355f19db0957c6cbc36811caf8513852be1b0e18af8503842be188e1f2f85bc85cbe19ea10428d97c3f34265f09a30e97c23f42a5f09fd0c97c37f4225f0bfd0f17c3f1c2c5f0b170d17c38dc245f0e2f0e17c3dbc285f0ebf0c17c2dfc205f1bcf0fe7c36842f9f19cf094346f3e3cee13cf897b8773e369e15cf850f8673e352a11cf85c587b3e1b1616cf884a86b3e183212cf8ba78733e140214cf864a8633e152a10cf875087d3e10ca0e408ba7c7c541a351b4f843884d3e201e1d4f8dfa8553e3bae194f85c58453e1b161e4f87e58593e17561a4f86358493e16361c4f88c78513e1832184f84d58413e1b561f8f862585e3e14961b8f846d84e3e17761d8f84e68563e1b9a198f8b7b851d2231f0a010f47c21c42d1f08690d47c3904251f09c10e47c2084291f0e290c47c643c211f0c890f87c37342e1f0f5b0d87c3e2c261f0a9b0e87c31542a1f10a706ca4643e10e2110f86c28783e1a12160f84f58683e1f16120f87ad8703e1376140f84e68603e3b0e14748807c21c43fef093b0bfbc3cec37ef13f509fbc2e2c3bef0a4b0afbc3f2c33ef0cdb08fbc27343def0dcd0b7bc322435ef1d87068444bde14021cf7866c853de141e18f78dfa843de18521f77849d85dde16761b7785c584dde18961d7786c5855de135619778720845de10d20c188f3bc28042cef09e90d3bc2b0424ef1ad70e3bc287c28ef0e490c3bc5adc20ef0cd90fdbc283c2f6f1bf50ddbc3264276f093b0edbc2e2c2b6f0d8b0cdbc31ac236f0e410f5bc24841cb116b7850086ade3bae12b785c5872de1b1614b78475862de1f3610b7872087cde1b721737869086cde1e4213378727874de12ea1537853c864de1c7e113787ba878de1e62163786d8868de1ba612378419870de18a614378669860de1de61037844587f5e1e1617d787be86f5e27ea13d78521855aa3baf093b0aebc2df433af0ebb08ebc51d43daf19870b6bc29f414bd1ad78dbc84b5e31860d8a8e6bc21c429af0fcd0c6bc268c21af0bff0fabc3ffc2eaf1c870dabc23f426af0efd0eabc2ff42aaf0fc70cabc309c22af0b170f2bc225c2caf0e370d2bc38bc24af0f6f0e2bc3afc28af0b7f0c2bc318c20af0a7f0fcbc3a7c2f2f0f350dcbc5a1c272f1d170ecbc287c2b2f1a870ccbc6de4232f0b610f4bc362c2d2f0b8b0d4bc3b2c252f0d6b0e4bc3bac292f0b5b0c4bc24ec212f0dcd0f8bc6fd42e2f0c890d8bc3614262f0a31079c4745e1402151784388645e12a2111785f28785e3e8e161788138685e1fd2121785908705e2dce141785c58605e1696101786b587f9e1dd617e785ad86f9e127613e786e68779e37ea15e786448679e1b0a11e7879c87b9e198208e08b73c280435cf08710973c2d1439cf0d8b0a73c3f2c31cf0bab0873c31ac3ecf0b1b0bb3c390436cf08c109b3c3b043acf13a70ab3c336432cf0a0f08b3c2a143ccf1bf50b33c342434cf0d3b0933c3cec38cf0f8b0a33c292c30cf0a9b0833c336c3f4f0a550bd3c2734374f0f8d06ca44e9e10e21da785a28569e2c4e19a7852f8469e214e1ea7854285a9e37ea1aa7868484a9e1e761ca787c68529e149618a7866d82732214f08710f93c24642e4f0a7d0d93c2df4264f0b590e93c3cec2a4f0a510c93c292c224f0d090f13c336c3a991627861a8689e2fa612278ba58709e300e14278a3a8609e3e2a0dba8813c28043f8f08710be3c3aac378f09ab09e3c3e2c3b8f0c4b0ae3c272c338f0b6b08e3c27ac3d8f08db0b63c2cec358f0dcd0963c6fd4398f0c890a63c3614318f0f390863c330414611f47843885d1e14321b47855584d1e13561d4786d58551e1716194786258451e14961e4787e58591e11b61a47859d8491e17761c4784e68511e1b9a18478dfa8411e28ea1f87864485e1e141e1b87868484e1e19b21d8787c68561e14be1987861a8461e2fa61e878ba58601a2d0f0da10d43c42541431128787308287a390f1edb0a43c75ec380d188787e68421e1f761f07863d85c1e17161b07862584c1e12761d0784ed8541e3b2a0b7c8c83c3f7c220f0c4f0f03c3dd42c0f0a7909fc4681e166a1207873083fba380f0bff07af4501e12260ca28c03c4d543c651007850087fee2a0217fb884a86fee1efa13fb87f4877ee143215fb849d867ee1a7611fb859087bee171616fb87c586bee1c8212fb858d873ee153614fb8460863ee1d8210fb86ca829523ef70b350bbdc540436f7109509bdc6de414311d7b8423879ea2af717d30cbdc30d422f70e6507f2479ee1402167b8438869ee12a2127b8cc1871ee1e6a147b884a861ee2e2a107b87f487eee143217bb862586eee368213bb8590876ee1e9615bb87b5866ee197611bb86dd87aee13a216bb85e886aee1e0212bb8678872ee11c214bb8ced862ee1efa10bb84d187cee12a2173b849d86cee1a76133b879d874ee1716153b87c5864ee1496113b858d878ee1f76163b8665868ee13d6123b866d870ee11c6143b8548860ee1b0a103b84e687f6e171a17db868986f6e1e7213db86ca8776e194615db8bae8220a33b7090d08edc71d41b991edb85a285b6e1e0a1adb874284b6e150a1cdb8d598636a29b708c30c124636e17fe10db87ff87d6e2a96175b87df86d6e18fe135b87a38756e1fce155b85eb8656e1f9e115b85378796e1a7e165b878f8696e111e125b8cb58716e1346145b87248616e1cf2105b88cd87e6e1432179b855586e6e1356139b85c58766e1896159b87dd8666e1676193288cdc268c3d370da10b4dc572c35370a01094dc21c4393709a30a4dc2ffc3137097d084dc24ec3e370d3b0b8dc2cec36370b8b098dc3e2c3a370c4b0a8dc362c32370fcb088dc24ac3c370fbb0b0dc21ac343709ab090dc6de438370d090a0dc238c30370fe9080dc3fbc3fd70a4d0bf5c2c8437d7) (ReplayFast.packedGroup 6 0x3e519df08b9461fde3651859a8994643023a5187248a9461f7a32519e088894611c63c5184098b1465a223451878289146150a385184478a1461a12305187448814665223f918faa8be461de6379184f989e461be63b9186298ae461aa6339187a988e461ba63d9185598b6461b6635918519896461916399186598a6461ee231918caa886461f463e9184188ba46138a3691850189a4615623a91851c8aa4619720fd89948c280445230fcd1e48cfc44592318251a48c2e7449230f9d1c48c3c5451230f591848c21944123092107204fc4610e22f1185ff8dc461712271185268ec461eb22b1187ef8cc461d522311847a8f44625460ae89688c2ffc6a230ff71288c246472231d5d1488c354c62230bb31088c322c7c230b591708c25646c2319551308c3a4474230d691508c2714642318c51108c2e14189d3c1184388b046168a341185ff890461d0a381184c28a0461fee3011848c880461a123fe18eae8bf861d1237e186a989f86390618c49df0c2f3457c30bff19f0c337447c331e11ef0c2ef45bc30f9f1af0c30d44bc3174b1cf0ced0453c32c2106964c78610e221e185a28fb86179a2ee184d18db8617fe26e19db08eb861fee2ae187828cb861d0a22e185428f386111e2ce184718d3861a1224e19fb08e3861f3e28e1861a8c3862e9620e18ce18ed027ec30fcd17b0c39346ec3182513b0c3e7428513b6185a28ad86179a3361875188d861bfe3d6185ff8b5861ffe35618eae8958628ba39618ed18a5861aa631618a8e885861e663e6184598b9861766366187058998619163a618ca18a98632aa326187cf88986138a3c6197d08b18619c634618642891861f46386184478a186182630618d9a8818617863fa18676826f25f4308711bd0c2d144f430ea31dd0c268c57430bff19d0c238c474308131ed0c3e8c5b4326a11ad0c60944b430c4d1cd0c393453430fdf18d0c342443430b751f50c22145d430a231b50c280c111d26a185ff8ea8613062aa184618ca86184622a185ba83f7a794309a31650c2a8c69430ca31250c378c3b2538a185e68a28617fe30a185308828640423f2187be8bc86106a3721849a89c861f3e3b218ba58ac861a5a33218af188c8658423d219da08b4861cfe35219b10894861fee392187248a48612f231218e89884861aa63e2184e98b88614661afc9b10c2d144c4309a31d10c3a145443097d1910c36f44443128d1e10c6b4c11c52c2185a28d08617fe242185e48e0861f92282187fb8c0861e0a088e9010c2ffc7f830fef17e0c2cd428f937c185ff89f061d923bc191408af0612ee33c1856c88f0614c23dc185ff8b706528235c187be89706106a39c1859a8a706126a31c187f7887061f3e3ec18ba58bb062bc636c19da089b061cfe3ac197a08ab0612fa32c185a288b061f9a3cc184d18b3061b7a34c184ce8930611c638c186518a3061d0a30c186428830613763f41896a83ca25e830c7b1ba0c312c4e83128d04be4ed061af22b418f0e8cd063a26234187748f5062a3a2d4186a98d506126625418cfe8564a7283151d0ca14a5061402314184d18850617fe3e41849d8b9061a763641859d8990617163a4187c58a9061896324186c58890615b63c4187dd8b1061e563441854d891061a36384186dd8a1062f5e3041873f881061af23f819f408be061582378184e089e0610423b8190c08ae061fde3381866e88e06330e3d81867a8b6061dd2358187cf8960625463981849a8a6061026318189ff8238a43030b3513404fa06168a2e8186548da061e0a08a89340c280475030a951540c3254650308650fa148a061f9a3c8185ff8b206397e34818f8f892063efe3881873f8a2064602308187f788206166a3f018a808bc06212a37018c4f89c0636f23b01860c8ac061a36330186ce8735246030be51e80c2ffc5a032e011a80ca4044a0309351f004e40615820c189480c2ffc62030b7d1080c2ef47c03198707cf4b80612763601869d8980616763a0185c58a8061f1632018625888061d363c01841d8b0061f7634018795890061e96380184d58a00617fe30018cc3880061f3e1fff849a85ffe177a1bff8634857fa27ff09a30effc2f8c1aa915ff8500867fe168a11ff84d187bfe12a216ff860c86bfe308a12ff8560873fe11c214ff8790863fe18ba10ff8689844fa3eff0fcd0bbfc2ffc36ff0e4909bfc517c3aff0b350abfc24d432ff0fef08bfc3e7c3cff1a3f0b3fc2cb434ff1193093fc72fc38ff1e430a3fc76fc30ff0ca3083fc3aec3f7f0dbb0bdfc2e2c377f0c4b09dfc2cec237d1dbf85ff856fe168619bf87a18641a237f0adb0f5fc3eec2d7f17af0d5fc42fc257f12d504dd472fe17fe14bf866c862fe35660ff6885fc28043e7f0b450b9fc268c367f0c69099fc30643a7f0ac10a9fc25f4327f0dbd089fc238c3c7f0e850b1fc321415511a3f8500848fe1f9a1c3f8c6f850fe1d76183f85dd840fe17161fdf852585f7e1b161bdf85d584f7e18d61ddf856d8577e1b5619df87368477e14521edf869485b7e12321adf872084b7e22ee1cdf85008537e13d21eb68c6fc3f3421bf09a30fafc2a8c2ebf0ca30dafc378c26bf0c1d0eafc39b42abf0adb0cafc276c22bf0b8b0f2fc312c2cbf093b0d2fc31ec24bf08e30e2fc244c12f9145f87e68617e353e105f8dcf87e7e1cda179f8c6182b6a373f0fcd09cfc268c3b3f18270acfc2a8c333f0ca308cfc378c3d3f099d0b4fc390c2cdd1a9f87e684a7e183a1c9f87be8527e217a0aa28c4fc6de4213f1ccf0bf047c7e1b42171f85ff86c7e340e131f85ff8747e2a02151f884a8647e1832111f87308787e259e0fee8b0fc2804343f0871090fc3f34383f0fff0a0fc239c303f1faf080fc2f843fdf0fe10bf7c204437df0c1109f7c261c3bdf0c270af7c2c0433df0a8108f7c2bc43ddf0f350b77c425435df19db0977c5c5439df126f0a77c312c31df0f4b0877c276c3edf136f073645dbe19b21b6f8d5983fea26df156f0eb7c60f4150d156f84a8865be17ca116f8470879be18d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeed0774496661402399987ff8a6664432319987a88866616a23e99857b8ba6616223699874889a6637ea3a9984a08aa6612763299872088a661f7a3c9985c58b26616d23499863583d6249330dd31c4cc3f4c51330c53184cc3d4c41330ef31f8cc29cc5fa12f1985e68dc661d462719861a8ec662e962b198be98cc661c2a23199c8c8f46619fa2d19857e8d46610462519970c8558a72330bcd148cc438c7681311985e688466186a29089f0cc3bd41bbd2e1987628d8662a3a261986118e86618662a1986298242a643325e91dd4488661a323c1984388b0661f9a341984d18906628fa381987de8a0661276301985c58806615963fe985d58bfa618d637e987dd89fa616f63be9848c8afa611c633e985ac88fa623063de984ac8b7a6171235e987ce8324a4bd3147d1cf4c268c53d3093b18f4c34ec43d30b8b1f74c3e2c5dd30acb1b74c3f2c4dd30bab1d74c31ac55d30b1b1974c3eec45d30b7b1e74c27ac59d30a9b1a74c365449d308e31c74c36f451d320e91874cd1a464d120e984388fda6168a2f6987e68dda6150a276986848eda6109a2b6986498cda61f3a216891b4c374c7ad3083316b4c314c6ad30cd312b4c3bcc72d3088b14b4c3c2c62d31f5509d1485a614023e6984ac8b9a61eb2366987c8899a61d323a6987208a9a610ca0a549934c21c444d309191e34c361458d308f108c14d1a610e2246985a28e1a61f9a286984428c1a61e0a206986848fea612322fa984268dea6192627a987ce82562775309a315d4ce6a46753147d11d4c24ec7b530b8b16d4c3eec6b5308e312d4c36f47ae139a98a3e8a6a6134631a9849d886a61a763ea9859d8baa6171636a987c589aa618963aa987e58aaa61f7632a9845d88aa61cb63ca984718b2a61b7a20f09a54c280449530b451c54c268c515309511854c3a1441530be31f94c26145e530f7d1b94c24ec4e530d3b1d94c3cec56530b8b1994c3e2c46530a4b1e94c3f2c5a530b1b1a94c332c4a530a9b1c94c336c52533a711894c3654425319e51f14c21545c530dc105484d8a61402262987e68e8a63ef62a298bf08c8a636f2222987348f0a61b3a2c29842e8d0a61c82242985be8e0a610422829859d8c0a621aa08949014cd7247f932971055b4bf26179a37c9876989f2613a63bc986298af261aa633c9877988f2618e63dc986968b7266c120fe49ae4c28044b932c091ce4c2d5453930c3518e4cfa24439315011f64ceb245d9310071b64c51b44d9339011a044eb2614022ac984388cb26168a22c987e68f32613462cc984a88d326611224c986de8e326133a28c986ce8c32611c620c987f48fd2618322f4987dd8dd2610f62749853d8ed261cf62b4985608cd261716234987c58f52614962d4984a58d5261c82254984658e52616562949864d8c5261276214986958f92619d62e49844d8d9261456264984908e9261a422a498dfa8c9261b2a2249843c8f12615522c4984428d1261a72244985488e1261a12284984518c1261092204986468fe261a9a2f8986c68de2618aa278984d28ee2653122b8992c48ce26192e238986738f626194e2d8987248d62616f2104292c4c55ec73130a3f18c44a6261c921cae98c4c55ec43131987049f4fa26179a2e8987bb8da261e4e268984fd8ea262e962a898be98ca261a5a228992448f22618ee2c89877a8d226300e0cf69244c2f3471130e651444cd8242af5308984d18822616fa3f09849d8bc261a763709859d89c2617163b0987c58ac261896330987e588c261f763d0985bd8b42611763509872d8942611c639099eb8898225213174b1884c5f4c4213157b1f04c39945c130d2d1b04c3db41429260984388e826168a2a0986fa8c8261c86220984518f02656e20c929604c3ef47fe1340985a2890261d0a380986428a0261efa300985548802625aa0d3a9ff8c28045fe30b451bf8c25444fe30b7d1df8c24ec57e30d3b19f8c2cec47e30f3b1ef8c2e2c5be30f8b1af8c312c4be30a4b1cf8c3f2c53e30b1b18f8c3eec43e30ccb1f78c22ec5de30e5b1b78c336c4de338f11d78c3a1455e309851978ce9c445e30d951e78c3edc59e319e51a78c401c49e309c105484e3c6134628f184718c3c67ae220f184388fdc6168a2f7186fa8ddc61c86277184518edc6304a2b7187418cdc6109a23718442834227ae3098d0a6d4b5c648e2357185c6895c6304a39718461837d252e3147d18b8c3ef442e30c691f38c24ec5ce31fc91b38c70844ce30b8b05d54e9c610e22a7185a28c9c61346227185f18f1c6130a2c7187668d1c61f1a0d089238c268c70e308e31438c2e3460e30e430c12481c61ffe3fb195e88bec6676237b19ad889ec6158e3bb1850b8aec67fa2089e99d8c3ffc476309471ed8c279c5b633fd1068f4d6c6140225b184388e6c6179a29b187ff8c6c64c6221b186708fac617c22eb187f08dac6102226b186088eac611f62ab1857d8cac6120e22b187838f2c6130e2cb184138d2c61e6a24b18dcf8e2c633b628b18b8a8c2c6746220b187138fcc618962f3185c38dcc613b6273190988ecc615b22b3185308ccc63ade2331861a8f4c619ba2d318ba58d4c67682253186968e4c62faa293185e48c4c625da04069098c37ec7c63161f0e6b4b8c61e6a36318cc083df24c6308e710184e8c613462a3185de8c8c616fa2231849d8f0c61e762c3185c58d0c61496243187dd8e0c619b6283184718c0c6171a09cc9018c660c7fa30fbd13e84bf462bc60a149be8c7ebc39ad27d1879a8ef4633020b7c95e8c2ffc67a30fff11e8c3efc7ba30c7f16e8c2d1c6ba30f4712e8c2f9c73a30fe714e8c2f5c63a30fcf10e8c29bc7da30d3f1768c3c7c6da337c11368c735c75a30bff1568c25dc65a30ad91168ce28479a3093b1668c2cec69a30b8b1268c312c71a30d8b1468c3f2c61a30bab1068c31ac7ea30fbb17a8c346c6ea30dbb13a8cf28476a30e7f15a8c35e466a3355111a8c36847aa3096116a8c86041fdd355187d88954610e2395185a28a5461d46315184d18854617fe) (ReplayFast.packedGroup 6 0x391585f08a456182219e4988ac2804422b08711f0ac2d145c2b0fcd1b0ac37ec4c2b08b71d0ac265c542b34a9190ac2c94442b0fe31e0ac3914582b0d091a0ac3244482b0a891c0ac3e64502b0d55180ac3f04402b0c1d1ff2c2ce419512fe58f2a824ea6fcb086908b249f96298622649df2cf69457cb36290fcf4cf96140223e587e68f79673ca2de599728d7961e9225e585308625273cb0a0114f2c3f3463cb08a510f2c32947dcb0f7d1772c2cec6dcb0c4b1372c346c75cb089514424ab96121a1b149972c425445cb0e6112724f39615b62ce5854d8d396678a0e6c9272cf29471cb26651472c2a1c61cb14c31072c89947ecb2bc517b2c54046ecb0c1913b2c286476cb146d15b2c3df466cb0b4511b2c268c7acb093b16b2c3cec6acb0b8b12b2c292c72cb0fbb14b2c2fac62cb08e310b2c2c947ccb0d451732c3c4c6ccb08930bb84999648ca3ec49d32c215454cb0ecd1932c33541b29226584388f196168a2c6584a48d1961a920d089232c2d1470cb0fcd1432c540460cb0c191032c28647f4b084717d2c51b46f4b362913d2cf694774b0e6d15d2ce694674b094911d2c3d3422093da597628b6961f4a35a5941483df24b4b10d5059d4e696168a29a587e68c696134621a58c438fa961cda2ea584718da9615b626a585c58ea961bd62aa5849d8ca96164a22a5878982df2794b0a011652c21c4694b0b451252c3f34714b09a31452c3814614b0a251052c37147e4b24b91792c84946e4b0be11392c3044764b0a871592c6794664b175d1192c39b47a4b0adb1692c276c6a4b0b8b1292c312c724b093b1492c31ec624b17ed05be4849669522e249f12c3b7410452e25911283df26c4b0a011312c2bd4744b08951512c3794644b0aa10d76488961f9a3c25849d8b0961a763425859d890961716382587c58a0961896302586c58809615b63fc5854d8bf161a3637c5873689f16538a3bc599e28af1614c20bb699e2c21c4478b0fcd1ee2c28645b8b126f1ae2c28744b8b0c891ce2c22241aa929c587d28c716112a21c597628fb1614c208769762c28046d8b17e11362c7dec758b0d291562c3a841c8132c584d188b1624de3cc585f1842b2598b0a011a62c21c4498b0fcd1c62c268c518b0fff1862cfc14418b21851fa2c31045e8b0a411ba2c37444e8b0bd11da2c259c568b0e1719a2c225c468b0e811ea2c33c45a8b09f11aa2c3cd44a8b19db1ca2c5c54528b0c4b18a2c2bac428b0e1b1f22c346c5c8b09db1b22c36ec4c8b0e6d1d22c3924548b0f7d1922c24ec448b0f3b1e22c2e2c588b0a4b1a22c3f2c488b0fbb1c22c336c508b08e31822c2734408b0d131fc2c2e345f0b098d1bc2c32344f0b0bb91dc2c328c570b13c119c2c3794470b0ae71ec2c2a9c5b0b0a971ac2c23d44b0b0a791cc2ce3e4530b0a6718c2c39842085218585008fa16550a2e8587c08da161082268587638ea16610a21309542c3f34650b09a31142ce214790b0c6d1642c29b4690b09631242cc2147d713885987c8e5e2510b0e6104574c21615b2208585308cc127e0b0fff1782c22f46e0b0ac71382c285c760b0b7f1582cb8c4113d330587ff88c167c0a3d05877d8b416164e350587ab89416186e3905869b8b8c2520b0c351882c5d2c420b15e31c904f81614022e0584388d8161f9a260584d18e8161ffe2a05947c8c8161482220584d38f01612ce2c0584f38d0161c2e2405878b8e016112e280587408c01619e2200584f88ffe61e6a2ff98ced8dfe62e2a27f986258efe61c362bf9868d8cfe613b623f986dd8f7e61cda2df987be8d7e6127625f9879d8e7e6171629f985258c7e61f9621f987dd8fbe619b62ef984718dbe6139a26f986898ebe6171a2af984c68cbe6194622f986f28f3e627822cf9854b8d3e6330e24f985338e3e61f4a0f14947cc211c4cf130f9879a8660a41f309a31fbcc27345ef30b5b1bbcc2e2c4ef30fbb1dbcc238c56f31e6d19bcc244c46f30eef1ebcc29d45af313551abcc754c175d257989f68268a72f3087114bcc3f3462f309a310bccb9e47cf33fb91b184b9e61ffe3679864f8620a4cf319831d3cc3cd454f3287910dc4c9e61af222798a2e8e50278f30d53163cc688c18453479861a891e62fa6387984b28285250f30871183cc3f3440f309a31fdcc32f45f730ebd1bdcc5ed44f73093b1ddcc3cec57730b8b19dcc292c47730fcb1edcc31ac5b730cdb1adcc37344b7309cd1cdcc322453730d0918dcc2e2416b121b984ef8d8c27d7337d1047b4bae610e236b984d189ae617fe3ab987ff8aae61fea32b9820688ae6167e3cb9858f8b2e61e6a34b98e3a83b32497308711c5cc3f34517309a3185cc2ffc41730fff1f9cc2ab45e730ead1b9cc26b44e730dad1d9cc247456730b2d199ccf8e446730ff51e9cc10345a730b3f1a9cc2c7c4a730f351c9cc3b3452730cdb189cc292c42730f3b0a3e4f8e640e22e399d1c8701a6c730b8b131cc24ec28f93a39842389f6254730ad9191cc5dbc1bf52239988c8f0e6148e2c39877a8d0e6330e0e26921cc268c70730bbd141cc2df46073093b101cc2e2c7fb30e9b17ecc3eec6fb311510b9049f6611ce29d89decc100457b30ef319ecc2fcc47b30c531eecc334c5bb30dd31aecc234c4bb30db11cecc2cc41a0129d98cc18c7661e6a21d98c138fb6669522ed9966c8db66134626d986c58eb6610962ad985c58cb66189622d9849d8f36618f612e4966cc21c469b309a3126ccc86471b30bbd146cc2df461b3093b106cc3cec7eb30b8b17acc292c6eb30fcb13acc31ac76b30fbb15acc336c66b308e311acc2e347ab318b916accfd841a1135598530826da4ab304011cacc340452b3085318acc254c42b308d31f2cc314c5cb30d531b2cc334c4cb30db31d2cc242c54b30a33192cc322c44b30bf31e2cc547458b30bcd1a2cc3a8c48b31f551c2cc655450b30d2d182cc288c40b30c231fccc27145f3304031bccc304c1f45279986bc8ee6619ba2b998bb18ce661aa6239985698f66613a62d998724896626b33)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37ed84a389fb6104e3bed86fd8afb61c4e33ed88fa88fb6150e3ded872a8b7b615b235ed993c897b6169a39ed89e08a7b610fa172098f6c268c43db0b3b14924fbb63e2a2eed85008dbb61f9a26ed84d18ebb612a22aed870d8cbb61a3622ed84ed8f3b629862ced87368d3b61f4a24ed9c7c8e3b61efa28ed854a8c3b61e4220ed849d8fdb61e762f6d85c58ddb61496276d87dd8edb619b62b6d84718cdb672da236d87b08f5b616022d6d8780889926adb08e912b6c239c48d9396d96368a5b6139a316d84c68379242db09a31f36ca9b45cdb0dbd1b36c390c4cdb0b7d1d36c42f419452a6d84718c9b631860fba9136c21f478db0b8d0ebc4b1b61346346d911883df248db0b451c36cc1b450db09251ee64c1b61402206d87e68feb6252a2fad99e68deb61e4a27ad84528eeb6194a2bad85528ceb61d4a23ad84438f6b6129e2dad84378d6b611de25ad86408e6b61b0229ad84568c6b655ca21ad884a8fab62e9e2ead878a8dab6115e26ad85a28eab613462aad84a88cab6645a22ad91328f2b62e2a2cad93e88d2b6330224ad86258e2b64af228ad8dfa8c2b61e9620ad84558fcb618b62f2d86dd8dcb61d5e272d84fb8ecb611c22b2d861a8ccb619b2232d850c8f4b62e962d2d8cc38d4b61552252d907c8e4b61dde292d85898c4b61546212d84718f8b61a722e2d87dd8d8b63b6a262d85c58e8b6284a2a2d86f582c92645b09a31116c3f2c785b0a2b1616c2e2c685b094b1216c24ec705b0e7b1416c2df4605b1bf51016c238c7f9b087d17e6c27dc6f9b2b0d13e6c3abc779b0cd915e6c661c1ddd33cd884a88f365b9a3dcd84238d8c25b9b0a011ae6c21c44b9b0b451ce6c3f34539b09a318e6c2094439b0a251f66c9f945d9b11f51b66c2f844d9b0fe11d66c2044559b0c111966c241c459b0f071e66c251c599b08271a66c2c04499b0a811c66c3364519b19e51866cbe34419b3d4d1fa6c2a1c5e9b175d1ba6c8c944e9b0c691da6c51f4569b093b19a6c2e2c469b0c6b072c4f5361f9a2d4d84a88d53617ca254d84708e5361432294d860c8c536449a214d921c8f9361b3a2e4d87ce8d936170e264d85be8e936330e2a4d859d8c93624da0e269126c3f34789b0f7d1626c24ec689b0d3b1226c2e2c709b0f8b1426c2b6c609b0a9b1026c39b47f1b0a1d052a4be363e2a0f4a9bc6c36844f1b09af15c64ee3677ca0fcc95c6c239c4b19338d87e688e3610ba3d8d86ce8b636192a358d92d282df24b1b23f51cc6c3984531b218d18c6c29844919218d85008fa361f9a2e8d84528da36110e268d84578ea36152a2a8d848d8ca361a36228d85c58f23618962c8d87e58d23644ca1fcc9246cc234711b0dfb1446c9f946c61308d85a2882365a1a3f0d84a48bc361a92370d843889c36108e3b0d8a6183422561b09a31986c24ec461b0ebb1e86c501c16f92d0d85008d43610e2250d85a28e4361f9a290d8b8a8c436212a210d86258f83611562e0d868d8d83613b6260d93fa8e8366c622a0d85f08c8361822220d85808f036150e2c0d8bae8d036192a240d87368e03610ba280d860c8c0361032200d86128ffd619f22ff588fa8dfd61a320aa893fac280477eb0fcd15fac3d2467eb08c9040c48fd6168a3df586ba8b7d667ca35f5863c897d6124a39f585e28a7d67d8a31f58474887d619f23ef5857c8bbd611f236f586af89bd61cc23af585678abd659ea32f5847788bd61b1e3cf59e3a8243a59eb04011a7ac3a8c49eb32751c7ac343c51eb0c8f187ac2e5c41eb0e0f1fbac2a3c5eeb0af51bbac21844eeb0ba11dbacff5456eb0f0f19bac340446eb0ce31ebac290c5aeb0f311abac294c4aeb09531cbac2d4c52eb0e5318bac354c42eb0f531f3ac26cc5ceb0c8b1b3ac32cc4ceb0fa31d3ac2f6454eb0f85055c4c9d61dbe227587c78f1d608022c7585e68d1d61d46247584d18e1d61bfe287587ff8c1d61c92207584308fed617422fb586808ded610a627b585298eed612a62bb585a98ced611a623b586298f6d61ca62db586a98d6d61ea625b586698e6d6156629b586d98c6d615e621b587f98fad614162eb584858dad61d1626b586798ead613162ab586458cad61ee622b585f98f2d61bbe2cb58caa8d2d6426a24b587018e2d6140628b584de8c2d61a5a20b587d18fcd655aa2f3586218dcd61026273587c28ecd637ea2b3586118ccd612762335879d8f4d61a3a2d3585c58d4d61496253587098e4d61f762935866d8c4d6191a12a4909ac2f347c6b0ea3171ac37fc6c6b0bff131ac3ffc746b0fc3151ac288c646b0b1d111ac3e0c786b0edd161ac3e8c686b0d6d121ac23b4706b0d05141ac3b8c606b0e39101ac20c41c193fd582008bf56179a37d5875189f561bfe3bd584308af56174233d5868088f5610a63dd584a98b75618a635d586a9897561fe639d584858a756191631d586ef8875675aa3ed5867e8bb5615fa36d5861689b561c5a3e249d6ac630c50a92ad58caa8cb5670aa22d59a6a8f35671aa2cd5866c837da69ab0b0f126ac24141bed38d587d88a356179a30d58751883561bfe3f5585ff8bd561ffe375584e289d56196a3b5585878ad567caa335587e188d5614463d5586098b556163a355587d1895561dba395587718a55611da31558706885561e120e389f2ac2f345cab0ea31b2ac380c4cab0a031d2ac34b454ab0fa3192ac360c44ab0f851e2ac284c58ab0c231a2ac213c48ab0f1d075a4e15615ea09ee942ac2f3460ab0fcd102ac3a8c7f2b09a317cac37fc6f2b0adb13cac3eec772b0b7b15cac238c672b081311cac3e8c7b2b3c9516cac2e3c6b2b0d0f12cac387c732b0a0314cac6554632b0fc310cac288c7d2b0983174ac2c746d2b0a43134ac3b74752b0def154ac25b4652b098d114ac6b941cd93c95857a8b2561bbe34958caa8925612be389587c78a256161e309585218825614060fc29f8ac2984156d2f1585c58dc561f962264938ac2d14762b0fcd158ac24ec662b0d3b118accd947a2b0b8b168ac3e2c6a2b0dc5128ac92e479c9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38e3866d8a38e11c630e39bd18838e19b23f63856c8bd8e6c863763873689d8e7cc63b639eb18ad8e1fc23363840888d8e128a0b589eb1c89945ac70d951ab1c21dc4ac70fcd1cb1ccd9452c7100718b1ccb1442c70a1d0b704f98e168a2e6385aa8d98e171a26639de18e98e31722a6391218c98e44ca226386a28f18e1d9a2c6385928d18e1926246387118e18e2252286385ca8c18e1c3a206399628fe8e116e2fa3864c863b26f470bcd13d1c3f347747372315d1c3b5c67470a4711d1c39b47b47226516d1c25b46b4722a312d1c365473470d9f14d1c30d46347174b10d1c5f4c7d470d2d1751c25946d4734791351c3f94754715e31551c269465473b23063b48a8e168a3ca385c68b28e1d9a34a391218928e1a8a38a386498a28e164a30a387118828e22523f2385ca8bc8e4e460e1c9b91c39247a4527238c10863b2764708551591ccd94664710071191c343465893d2384388b48e168a352387e68948e15ae392387368a48e12da312391618848e4f863e238b038b88e4a86362385aa8988e2af63a2384d28a88e6a3a322391328888e1b2a3c23842a8b08e1a1a342386a68908e1a12382386a28a08e1926302385928808e1c463fc386a18bf0e1c3a37c39962832da4f871e4312e14ef0e14022bc384388cf0e1fc223c386088f70e15022dc385c38d70e13ca0dd492e1c2d147387084714e1c267c6387087710e1c89947d8709451761c2e346d8718ed1361c4bc4758718051561c3164658709e507ea48b0e08023cc385e68b30e748634c384bc8930e4a8638c386e98a30e1fa630c386298830e1ea63f4384298bd0e1de63743859989d0e14e63b438af18ad0e1a5a3343877488d0e15d23d4385b28b50e175235438ef1830524a870b451ca1c581c52870f8f18a1c267c42870a451f21c350c5c870b8d06494d90e15b212949321c910c13453a438ba58a90e623232438af18d1e2448708711e21c530c58870d091a21c71d431712443993685fb2708723690b034a10e168a304384128810e1e9a3f8385be8be0e3faa18249bc1c3f344f07090d1dc1ccaf45707109519c1c3df44707093b1ec1c34ec5b070b3b1ac1c3cec4b070b8b1cc1c3e2c53070c4b18c1c292c43070d8b1f41c3f2c5d070c6b1b41c2c6c4d070adb1d41c20ec55070fbb1941c332c45070e2b1e41c3cac5907086b1a41c27ac4907081b1c41c2a6c51070d7b1841c3d2c41070e5b1f81c2fac5e070cdb1b81cf5f44e07397d1d81c36b45607091d1981c2cb446073dbd1e81c21c45a070b451a81c3b344a0722031c81c309452070fe31881c2c8c42073a031f01cc80c5c072b7d1b01c34244c070d8d06fa4e80e14022a0387808c80e14ca2bbc9101c2804780708711601c2d1468072afd1201c3c0470070e811401c33c460072ffd1001c38147ffb0dc51f1c4bff6168a37fd84a889ff61fc63bfd85928aff614ca33fd957288ff61aaa3dfd9d328b7f61b2a35fd856a897f6152239fd87468a7f675fa31fd86fa887f61c463efd86818bbf618ba36fd865489bf610b209989d7ec254426712afd85008cbf610e222fd85a28f3f669522cfd87f18d3f6164a24fd87c48e3f61a1228fd95be8c3f61c8220fd85328fdf655ca2f7d86ca8ddf615aa277d87468edf633c2337c95bec67e41401337d857288df616d20c5c9ebec28045afb0fcd1abec22944afb0aa515724e5f61402297d87e68c5f648fa217d84648f9f619922e7d85938d9f61102267d86568e9f644ca2a7d87668c9f614ca227d95728f1f61b2a2c7d876a8d1f615aa0d58923ec3f3470fb0e6d143ecf6f460fb0ecd103ec3f347f7b08e717decd2a46f7b0fe313dec2074777b090315decab94677b0df511dec3a341b293dbd8473889925b7b08711adec2d144b7b356d1cdecf2f4537b19db18dec3df4437b09491f5ec35245d7b093b1b5ec2e2c4d7b0fcb1d5eccaf4557b08e706844caf6140222bd9c8a821c2797b0b45165ec90f4697b0925125ec3094717b1715145ec312c617b0f4b105ec346c7e7b09db179ecc4f46e7b353d139ec3f34767b233d159ec36b4667b3f5d109e48cf67dda3d3d877d8b4f6164e36309a9ec28044a7b0fcd1c9ec2294527b0ca5078a4c4f67c7a213d84738d8c27c7b0907171ec3c1c6c7b0947131ec209c747b0dfb151ec2a1c647b11f5111ec2b64787b2c6d161eca414170d343d8af18744a487b0a011c1ec3f34507b26dd181ec3c94407b08a51feec32945fbb08871beec219c4fbb094f1deec21bc57bb08ef19eec36dc47bb174f1eeec2b645bbb0f151aeec22bc4bbb29dd1ceecc8b444c929dd93e88c776330221dd92bc8fb7637ea2edd87578db76520a09f6936eccb7475bb0efb156ec2c9c511932dd97c688b76633a3cdd90b68b3766cba34dd84738937666ba38dd8b8a8a376189630dd84ed883766c623f5d85008bd7610e2375d85f089d761fc23b5d84088ad761822183c99aec280446bb08711eaec2d145abb09511aaec20944abb27e51caec3f8452bb081118aec2c0442bb0a811f2ec3d845cbb338d1da64d9761346265d992e8e97611c62a5d9b1c83eea64bb0b45112ec36f478bb0b7d162ec24ec68bb0b8b122ec3f2c70bb08e7142eca67460bb0949102ec35247f3b0a2517cec9f946f3b11f513cec241c773b0f0715cec251c673b082711cec37ec7b3b0e2716cec90e46b3b0a8712cec3364733b327909e04a676108e198098cec3f34433b09a31f4ecfbb45d3b31ed1b4ec312c4d3b09db1d4ec36ec553b14c3194ec39b4453b0f7d1e4ec24ec593b0d3b1a4ec3cec493b0b8b1c4ec3e2c513b0a4b184ec3a6c413b0fbb1f8ec2a6c5e3b0beb1b8ec336c4e3b08e31d8ecc474563b321d198ec2a8c463b081d1e8ecd4745a3b08e713f24d4761402251d84388e47617c2291d860882952623b0b45108ec268c7c3b09cd170ec224c6c3b0b25130ecb314743b0f07150ec3e9c3301321d85008887610e23c1d85a28b0761292341d86a489076144a381d84738a0764fca301d85f08807618223fed84838bfb61e0e) (ReplayFast.packedGroup 6 0x9a09935c268c44d708631e35c36f458d7246b1a35c36547f55246b84388e1ae171a286b87b28c1ae3172206b8eb683f527f57087717d5c2d146f57362913d5c6de477570bc515d5c2804675709a311d5cf0647b570c6916d5ce8ac6b570f5912d5c206473570d1314d5c30a46357177110d5c3e441c813eab87e68baae6f0636ab847389aae7d663aab84d68aaae1b5a32ab848e88aae165a3cab9b6c8b2ae212a34ab84d7892ae48e638ab9a158a2ae150e30ab84d1882ae74ba3f2b86de8bcae16fa372b849d89cae1a763b2b859d8acae1e76332b85c588cae1f163d2b86258b4ae1496352b87e5894ae1636392b854d8a4ae1cb6312b866d884ae74e63e2b86ca8b8ae5856362b870f898ae1c863a2b84388a8ae168a322b84a2888ae78323c2b91198fe0a58570dc306fa4d0ae1f62242b84388e0ae168a282b84d18c0ae4b16202b85b88ff2e120e2fcb85178df2e18e227cb84678ef2e4fca2bcb861a8cf2e449623cb9ea58f72e156e2dcb8a3e8d72e127625cb869d8e72e1e7629cb85c58c72e1f1621cb85258fb2e1f962ecb858d8db2e1f7626cb854d8eb2e19b62acb86ca8cb2e11c622cb86de8f32e74e62ccb84e78d32e1cca24cb97e48e32e7e9628cb86978c32e4f3220cb84498f1ca7e970b4517a5c390c6e970e4913a5c3d4476970a1115a5c251466973f8311a5c35341ca93d4b84d18b52e74ba354b85a28952e1b7a394b85be8a52e2b72314b849d8852e16763e4b85c58b92e1896364b87e58992e1cb63a4b86dd8a92e74e6324b88f08d3ca449709a31e25c336458970ad91a25c51f448970ab71c25c24ec50970d3b1825c2cec40970fbd1fc5c2e2c5f170f8b1bc5c312c4f1715b91dc5c7f2457170fcb19c5c3eec471708bb1ec5c396c5b170dbb1ac5cec2c11c5258b84d18e62e43e6298b866c8c62e15b2218b8a3e8fa2e12762e8b869d8da2e1676268b879d8ea2e17162a8b87c58ca2e1896228b85258f22e1f962c8b86358d22e1f76248b845d8e22e1cb6288b86dd8c22e17d6208b866d8fc2e11c62f0b86de8dc2e7616270b9e058c42a76170b451585cd02c66170af91185c390c7a1708a31685ca10c6a170e831285c4bb4721733651485c371453b1310b85a28842e1bf63e0b867b8b82e14ee360b93f28982e74e63a0b87218a82e128a320b91798882e77520b249e05c370c58173ff31a05c2804481708711c05c95cc50170fe11805c204440170c6906ac4ffce13462ff386fd8dfce28fa27f387de8efce12762bf3859d8cfce1e7623f385c58f7ce18962df385258d7ce1f9625f387dd8e7ce1cb629f3866d8c7ce4ae608e290f9c9bcc7de709471779c209c6de7223905c349bce1abe3af3876f8abce61e632f3877a8b1ca45e70b451e79c2f1459e70af915894d3ce168a24f384748e3ce66ca28f386e2880a261e709a31079ce9747ee70dbd17b9c2df46ee7093b13b9c2cec76e70f3b15b9c2e2c66e70c4b11b9c292c7ae70fcb16b9c396c6ae70cdb12b9ce9cc1be9397385218a5ce2c0e31738798885ce1ba63e7386298b9ce16e636738479899ce196a09b49d39c21c454e70b451939cf5c444e7098d1e39c35143bf12c7384cf8d1ce6232095e9239c21c470e70b451439c268c60e724391039c2ef47f670b7d17d9c24ec6f670b3b13d9c3cec77670b8b15d9c312c67670a4b11d9c3f2c7b670fbb16d9c396c6b670cdb12d9c238c73670b8d14d9c62e463670d0910d9c35145ae13eb384d789aca5d670df51b59c3ed43a8926b386d78eace159e22b29559c374c65671ee1055c48ace13463cb39a498b2ce49662a6c9a59c2d54238124b384388e2ce168a28b395198c2ce10fa20b385c68fcce16fa2f33849d8dcce16762733879d8ecce17162b3386258ccce1496233387e58f4ce12562d33874d8d4ce1cb62533866d8e4ce2e4229338c5c8c4ce44ca213386848f8ce1a8a2e3392898d8ce1bea2633843a8e8ce14a208489519c357c6467243304cf488ce1a9a3c3384268b0ce1caa34338648834224867303304f74e0ce3aba283386a98631260670a011019c3f347fa729d317e9c23246fa70cc913e9c24dc77a70f3715e9c661c67a70b4511e9c33647ba7364316e9c365c6ba70bc512e9c31f473a713330dfa4a74e140231d384388874e168a3ed398698bb4e1fc236d3840889b4e104e3ad387138ab4e49a632d3856c88b4e1bf63cd384a28b34e18fa34d38fe482d6249a7174b1c69c88e451a713551a3c4c34e4fca20d397298fd4e1dbe2f538cc38377a6ea70bcd13a9cb54c76a70e2d15a9c3bfc66a70f7711a9c35e47aa70cdd178c4b54e52a63553867b8954e748639539f0c824fa52a7135518a9cd1e442a70e151f29ce4647d112e53866c8d94e15b226539229821da74a7090b1529c2c2c64a70c531129c3d4c78a70ef31629c29cc68a71355050a4914e168a385397098a14e178a305386128814e2a023f93863e8be4e1f9a379385be89e4e12763b93869d8ae4e1676339385c588e4e1f163d9386258b64e12563593856d8964e10d63993872d8a64e1cda319386fa8864e14023e9384c68ba4e448636939fc189a4e10ea3a9384248aa4e1bee329387c888a4e14523c9387208b24e11220f989a49c3bd449270d5f14494e24e1a8a22429449c27bc61270b451049c268c7e2729131789c2f146e270af91389c348c76272a6d1589c944c662708771189c2b647a27095f1689c267c6a270edf1d214944e10fa391385c68fe0a52270edf18094c44e15ba211387f98f84e3486040a9709c3f346c270f7d1309c24ec74270d3b1509c2e2c64270f8b1109c2c6c78270adb1609c332c68270a9b1209c35ec70270d951409c958c1cd9301385008804e10e23fe385a28bf8e1f9a37e384d189f8e4c863be385be8af8e127633e3869d88f8e16763de3879d8b78e171635e387c58978e189639e385258a78e1f9631e385d58878e18d63ee3860d8bb8e163636e3874d89b8e15b63ae387dd8ab8e16f632e3866588b8e15363ce387ed8b38e1af634e384d58938e17d6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31a784ea8869e1d9a3ea788bc8ba9e104a36a7842e825624d4f0a011d53c6fd4554f093b1953c34ec454f0b8b1e53c3e2c594f0d8b1a53c3a6c494f0a9b1c53c3954514f08911853c3904414f0a7d1f93c314417a92f2791938dc9e17de2727860f8ec9e1e9e2b27983d8cc9e1aea2dbc9193c357c7a4f0a011693c3f346a4f37471293c3364724f0ad91493c3314624f0f451093c23147c4f20271713c3eb46c4f086d1313c5ed4744f0b771513c303c644f093b1113c2cec784f0b8b1613c312c684f0d8b1213c26ac704f1b791413c5f84604f37e5050c4809e1b5e3fc784388bf1e134637c79b6389f1e17f23bc785028af1e18ae33c786a788f1e1dee3dc7875b8b71e37ea35c7869d8971e468e39c787c58a71e1aea31c7857a8871e10d63ec798038bb1e145209989b63c21c44d8f09a31d63cd90c558f3f471963c3fd4458f0a0d1e63c3ebc598f0e771a63c2fdc498f35fb1c63c6fd4518f23471863c35d4418f0af518034fd1e5b7a2f47857a8b96a6e8f0b7913a3c2b5c768f0e4915a3c36bc668f2d4710a348d1e12763d4792fd82cea5a8f0cdf1aa3c42544a8f1f7b1ca3c5404528f17e118a3c27a4771921479c038f91e135e2e478c9a8d91e5d722647866f8e91e5b7a2a4786ba8c91e15ea2247843b8f11e1efa2c4785008d11e1f9a244784d18e11e12a22847849d8c11e1a762047859d8fe1e1e762f8785c58de1e1f16278786258ee1e14962b8786c58ce1e1756238786358f61e12d62d8784758d61e16362587856d8e61e1576298787dd8c61e1536218787ed8fa1e11762e8786bd8da1e1e962687868d8ea1e17d62a87866d8ca1e5af6228785968f21e1f4a2c8784af8d21e720e2487957d8e21e11c6288785618c21e121a208799bd8fc1e1d9a2f079d328dc1e1aaa2707841c8ec1e191a2b07844a8cc1e118223079cb98f41e1ec22d0785908d41e1a42250787dc83e3a720f0b451483c268c620f0b251083cd2a47c0f08e31703cdbec6c0f22431303c3a24740f22071503c37dc640f0f051e7d4881e1a323c079c198b01e1232340787488901e18fa0b589c03c2d7c500f0ecf13f24c01e1f9a2007849d8ffee16762ffb85c58dfee189627fb86c58efee15b62bfb84d58cfee1cda23fb8bf08f7ee123a2dfb85348e76a6bf70fa50d8a497ee171639fb86258a7ee1b1631fb84d5887ee1a36189e9f7dc34944fc92efb848e888ea6df70d4d137dc2e3475f70d95042a4abee168a32fb84d188bee112638929e7dc280459f70b451a7dc268c49f708e31c7dc320c51f70945187dc31f441f70e1d1fbdc2c945ef70b291bbdc5ccc4ef70c991dbdc390456f708a105ac4cdee168a237b86428f5ee121a136496bdc3f346af70e6d12bdc24745775397b87d2839b252f70b4518bdcb9ec42f70d751f3dc3b647d552e7b85a28d9ee1db22dbc933dc2f3474f70853153dc3bcc64f7207b0696489ee1db23c7b96de8b1ee2a82347b84ed891ee3c82387b86258a1ee10562264983dcfaac5b79207b9bdd810027f770bcd17ddc2db46b3137bb857489eee1dd23bbb84d487d8a57770edf19ddc26bc477739db1eddc2d145b77095f1addcdaec4b770f791cddc2d145377147d18ddc311443773e3b1f5dc3cec5d770e05151d4daee1f6226bb9a5d8eaee1b622abb85d88caee10ee22bb85878f2ee16622cbb8698894ea69770bcd125dc3a8c71770dd3145dc20cc61770c53105dc334c7e770ef3179dc222c6e770f0b139dc34b476771955159dcd36c66770b83119dc3e8c7a770403169dc288c6a770f5d043b494ee1862393b84188a4ee4ab2313b87b8884ee18721e1c9f1dc2d145c77147d1b1dc31144c770f3b1d1dc92e454770a4b191dc2fac1649223b87d88f0ee168a2c3b87518d0ee2a02243b9b148e0ee18f2283b847c8c0ee1c92203b86af8ff6e135e2fdb9aed8df6e13f227db86fc8ef6e139e2bdb87478cf6e1a5e23db8b038f76e1e622ddb85218aaca6bb70edf12edc377c73b7095f14edc2f3463b728db10edc374c7db70833176dc314c6db70cd3136dc3bcc75b7088b156dc3c2c65b70d2d116dc655479b734db166dc290c1f1d34db85e68936e184638db85b683f0a51b7160707c74c36e19b220db856c8fd6e1e8a2f5b86d78dd6e76b6275b84738b96a76b70a0115adc21c466b70b4511adc3f347ab70be116adc30446ab70ffb12adc47d472b7175d14adc6fd462b70c2510adc37147cb72a3917f24b96e4836365b84388996e168a3a5b87e68a96e1346325b884a8896e4fca3c5b99368b16e7136345b84718916e1efa385b849d8a16e1a76305b859d8816e1e763f9b85c58be6e1f16379b862589e6e14963b9b86c58ae6e1f96339b849588e6e18363d9b858d8b66e15b6359b855d8966e1536399b868d8a66e19b6319b87368866e1f4a3e9b843b8ba6e36f2369b938a89a6e112a3a9b85e28aa6e11f2329b9d3288a6e1d863c9b86868b26e1a9a349b92898926e6c4a0d089c4dc21c451370fcd184dc243441370f7d1f8dc24ec5e370d3b1b8dc2cec4e370f3b1d8dc2e2c56370f8b198dc312c46370a4b1e8dc362c5a370fcb1a8dc2c6c4a370adb1c8dc2a6c52370d1b188dc336c42370e6d1f0dc3b345c370fa51b0dc35544c3708551d0dce99454370d95190dc225444370f8d1e0dc6de458370d091a0dc3244116d241b84388e06e168a281b87e68c06e1346201b84d68ffae165a2feb8a3e8dfae212a27eb93f28efae12762beb869d8cfae1e7623eb85c58f7ae1f162deb85258d7ae1b1625eb86a58e7ae1f9629eb86358c7ae163621eb874d8fbae1ab62eeb87dd8dbae1c5626eb87958ebae10d62aeb854d8cbae117622eb86bd8f3ae17d62ceb866d8d3ae64d624eb84718e3ae121a28eb9a548c3ae1d9a20eb87f18fdae15062f6b9ab58ddae1f1a276b86848edae66d62b6b867c8d8a266d708b711b5cc4547ad70c9116b5c24e41f31356b8500895ae10e2396b86ca8a5ae129a316b9572885ae17123e6b84c48b9ae162a366b8432899ae122a3a6b87208a9ae16d2) (ReplayFast.packedGroup 6 0xb451f17ca23c5c5f30cf1b17cd9ec4c5f0b451d17c3f34545f27cf1917c36b4445f09971e17c5b04585f0dd91a17c35f4485f34b318174e0be1696282f8555878c2605f3bd7046b480be13463fcf84868bf3e11c637cf855a8e9da4f9f0b451de7c5504579f1d8119e7c2edc479f0ed91ee7c3f345b9f09a31ae7c35f44b9f0c9d1ce7c39b4539f0bed18e7ccb3c439f087d1f67c238c5d9f090d1b67c21544d9f0ad51d67c4a14559f226511674cb3e77ae0fb69167c3734799f08551667c2d6c699f0b8b1267c2c6c719f0d951467c2d543d8130cf87e68833e11b23f4f866c8bd3e158a374f846289d3e5b7a3b4f852e8ad3e1afa334f9ea788d3e193a16c09ea7c2d145a9f0fcd1aa7c268c4a9f0d7d1ca7c3274529f2f8f18a7cc93c429f0d971f27c31f45c9f08e31b27c24344c9f0e851d27c3734549f11c319474c93e168a224f87e68f13e13462c4f8ec08d13e1cda244f845b8e13e1bda284f863e8c13e11c6204f84868fe3e1d0a1ec297c7c2d146f1f09a313c7c2894771f226515c7c3f2c671f0c2b11c7c2e2c7b1f0a4b16c7c3eac6b1f097b12c7c226c731f328f14c7c7604631f1ec110c7c29f47d1f0c7d1747c30d46d1f0cf51347c3654751f08e31547c2434786d328f850088a3e1f9a3c8f87a48b23e1992348f84cc8365a491f093b1c47cbc543301288f864d8c23e1536208f85c58fc3e1f162f0f87e58dc3e1eb6270f913285202761f0daf1587ca03c661f0cd91187c2b647a1f0f451687c903c6a1f09a31287cac9c721f0bb71487c7604621f0a3d1087c2b6c7c1f09db1707c2e2c6c1f0c4b1307c3fac741f0c9b1507c24ec641f0f1b1107c35f4781f0d951607c31f4681f1361133b4903e7e8e380f859e821da501f0b451807c91dc401f38771ffbc27bc5fef0e491bfbcf1ec4fef0af51dfbcdbdc57ef087719fbc257c47ef0b3d1efbcd51c5bef0cf91afbc23e44bef0b0f1cfbca36c53ef083318fbc798c43ef0cd31f7bc3a4c5def0a0308b14dbde11d226f795bb8ebde5e4e2af782008cbde1f6222f785a28f3de12be2cf79df38d3de1f1e24f787bc8e3de161e28f79b5d8c3de108620f791b48fdde17622f7786d88ddde60ae277784188edde1a62154495bbc268c66ef154111bbc34547aef0adb16bbc276c6aef0b8b12bbc312c72ef0c9b14bbc3c6c62ef0d9510bbc21547cef090d0bf64b9de18a6367786a98c0da4cef2cb705004e9de14022a7784d18c9de131a227784898f1de14ea2c77873a8d1de15420ee4923bcfedc70ef0d75143bcb6f460ef347b103bc550413dd3fb786be8bede127637b7869d89ede16763bb7879d8aede171633b787c588ede18963db785258b6de1b1635b787e5896de125639b7860d8a6de163631b7856d886de15763eb785bd8bade153636b784d589ade1a363ab7866d8aade44ca32b786ca88ade29023cb79c5b827ba596f08551a5bc3954496f0dc105324e2de168a28b784d18c2de2a8220b7857a8fcde5e4e2f3785e28dcde1c922737919b8ecde1f4a2b379a9b8ccde55ca08e2919bc3f347a6f0e6d169bcbbec5af535378500894de1f9a393785968a4de1f4a31378bae884de6df63e3791218b8de192636379b12898de1d863a3784608a8de1d7232378720888de124208489e1bc2154586f0fe31a1bc2694486f0ffd1c1bc3854506f1d6505114c0de12161622901bc3ec47faf3bd917ebc34c450ad37d787d189f5e08060d2c9debc3984330d2bd785008cf5e10e223d785a28f75e1f9a2dd784d18d75e165a25d787de8e75e18d229d79f2b8c75e127621d7869d8fb5e16762ed785c58db5e1f1626d786258eb5e1b162ad787e58cb5e18d622d7858d8f35e1f762cd7840d8d35e153624d784d58e35e1b2a28d7860c8c35e1fd220d7908b8fd5e1c822f5784908dd5e1ab2275787ac8ed5e15322b5784a28cd5e1c8a235784718f55e1a122d5787868d55e14ca095492abc3b643f85395782008a55e142a3157870a8855e1aca1a529f2bc2d145caf0ed91b2bc3ef412f92657849d8e95e200e2a5785c58e15a64af0fd3112bccc5c78af0f53162bc357468af0da90dd14915e5b920bcc9c2bc2b6c35e1285787e883dc260af0c3105d84815e13720f689fcbc2d145f2f389704d14de5e168a279785428ee5e19220f9895cbc5d2c672f0c3511cbc578c7b2f21210bb14b65e3ca214229acbc10044b2f0bcd1ccbc3ffc532f0bc918cbc3724432f0d2d1f4bc3bcc5d2f0bf31b4bc314c4d2f0cd31d4bc24cc552f0fb3194bc21cc452f08d31e4bc2ba4592f0d011a4bc3884492f0ba5060a4e25e1b26289784c98238a612f0a01104bc21c47e2f1429178bc35646e2f0d09138bc3144762f2e1707204ac5e2bc60ae8998bc374c462f0fd31e8bc314c5a2f0f531a8bc3bcc4a2f0b331c8bc578c4cf529178530827ea622f0a6106bb4845e230a0a009f0bcff9415112e1787868adf26c2f0a01130bc2794742f0f21150bc3a841831321785678885e1dbe3c1797938b05e17ca3417866f89f9a482f0f8d1c0bc2754502f0bd5180bc214413c9201784388ff9e31722fe785ea8df9e1b120d0893f3c3b3c47cd3be785218e10a57cf0a4319f3c63ac2c0d23e784388f79e13462de795938d79e1fea25e782068e79e141a29e786eb8c79e18de21e787788fb9e6dce2ee78e3a833326dcf0a011373c2d1475cf26671573c336465cf0ad91173c2fdc79cf0e771673c6fd469cf15011273c24ec71cf0d3b1473c2cec61cf0f3b1073c2e2c7ecf0f8b17b3c312c6ecf0a4b13b3c31ac76cf0adb15b3c332c66cf0a9b11b3c26ac7acf0cdb16b3c39546acf0ecd12b3c224472cf082514b3c390462cf15a110b3c21a47ccf09211733c3fa46ccf0a99072c4999e10e23a6784d18a99e19ea3267983d8899e17ea3c6787fa8b19e081a346785068919e1bae386787d78a19e330e306785cf8819e4d4e3fa785a28be9e1f9a37a7853e89e9e16fa3ba7849d8ae9e1e7633a785c588e9e14963da785d58b69e18d635a7874d8969e19b639a7848c8a69e414e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfcb39c0c38aca703086b31c0c206c87030a9b3ec0c3424bb03379736c0c32449b030a853ac0c3fb4ab031cf90bfc5960613464581b3409e60611c6598187dd9a6061cf6498185c59c60612965181852d9860616b6418185159fa0644ca5e8186fa86fb2dd031da32740cf1e4353976818ed195a063c461a9cb340c21c48d030fcd3d40c2434b5030d7d3540c24ec95030d3b3940c3ceca503248f3140c2e2c85030f8b3e40c292cb9030f4d3640c362c99030fcb3a40c2eaca9030c6b3240c2b6c89030e2b3c40c206cb1030a9b3440c35ec91030cdb3840c3424a1033a713040cb85c81031bf93f80c39b4be0317f93780c3a749e030c913b80c2464612d5701850099c0610e2470184d19ec0619c25b0187f09ac0618224b01847d9cc0692025301ae8098c061f164301854d9f40610f63d1eae80c3f34da030a1b2680c266cea033bc32a80c2a741ba96501b8809140619c27901847d964069202690185ee8defa9203378d183d5c4061cc251019edf98406ec0241018ec09f80615b65e019a3d9b80617164e01864d86b42ec030b7d2b00c2ceccc031e9512475180614027a01843896806168a6a0184d1928065afe720185be9480612766201869d9080616767c01879d9700617166c0187c593006189674018525950061b16640187e59100612567801860d960061d366801856d920061576700187dd9400616f6600187ed9000611763fff87a58bffe135637ff872d89ffe19b63bff8b908affe317233ff9adf88ffe491e3dff9a2f8b7fe44ca35ff8684897fe11c639ff86a28a7fe192631ff84c1887fe22523eff85ca8bbfe69fe36ff8d7089bfe1bea3aff87da8abfe198632ff87ea88bfe10a23cff87208b3fe228a18a89a7fc100449ff0fb11c7fccdfc51ff3b7f187fc35e441ff23691fbfc3e1c5eff307b1bbfc33444eff0ad104d84edfe1e4e2b7f84fd8ac9a66ff096111bfca45c7aff0f271bc64b5fe777e357f84ca895fe6b7e397f8b288a5fe1346317f874d885fe1f763e7f85bd8b9fe11c6367f85a2899fe1afa3a7f859d8a9fe491e327f9a2f889fe18963c7f9fcf8b1fe1cb6347f86a2891fe5d660c929c3fc3f3450ff0cad183fc36b41e79207f871d8fefe18962fbf859d835f26f7f0a0113dfc3e0428a13bbf9cdf8aefe2e4233bf8b2883a6a477f1e5107364f6fe19f62dbf84938aafa6b7f090d12dfcd17c1af939bf84d18a6fe4d7e31bf86be886fe12763ebf9a2f8bafe171636bf848685b124d7f09a31d5fc218c457d2abf84748cafe57be36ae915fcb2fc797f248f06be4b2fe1afa34bf849d892fe1e7638bf9a2f8a2fe171630bf8525882fe1a1a3f3f87e58bcfe1d36373f866d89cfe467e3b3f84ea8acfe402e333f87da86092467f08711e9fc3f2c5a7f0c1b1a9fc3a6c4a7f0d091c9fc5f0c482d293f85008c4fe1f9a213f84528f8fe154a2e3f84568d8fe135a263f86db8e8fe1e7a2a3f856c8c8fe1876223f851d8f0fe1c762c3f95e68d0fe1716243f87c58e0fe1896283f87578c0fe1f76203f854d8ff7e16762fdf84d18df7e10aa27df86be8ef7e121a199495efc2d1467bf0dd911efcb87c7bbf0b5516efc36bc6bbf087112efc2d1473bf09a314efc937c63bf0ff510efc10347dbf0a0d176fc351c6dbf0de7136fc375c75bf34df156fc249465bf2eb9116fc3b3479bf1d81166fc730c16b534df940f8c85a49bf0a011c6fc2d1451bf0fcd186fcb27c41bf3b9f1fafc3d245ebf08c91bafc2b244ebf0b271dafc315c56bf088119afc260446bf0dad1eafcb47c5abf0f8d1aafc3a344abf0b8d1cafc3b5c52bf0e4918afc2de442bf2be71f2fc3e5c5cbf08f91b2fcc97c4cbf0b8b1d2fc372c54bf08b1112f4c97e12a2382e912fc23ac78bf0abb162fc2b0c1f71345f849d8917e1e76385f85c58a17e1496305f87e58817e19b6279e9fcfc21c45f3f0d0d1bcfc65441a11279f913283b32773f087115cfcca7c673f0da711cfc2fc47b3f3e1f16cfc3d346b3f0e8d12cfc373c733f2e9f14cfcc85c633f17e510cfc76047d3f1cc306f54ba7e168a369f863c89a7e11f23a9f84c78aa7e1c922be6994fcfaac453f1d811e4fc7e8c15b52c9f85008d27e10e2249f84d18e27e1f02289f87048c27e1be2209f9f558fc7e44da2f1f8ec08dc7e15b6271f84ed8ec7e17162b1f86258cc7e1936231f863d8f47e26c234ee968fc28046a3f0fcd128fc2324723f11c10e9c4a47e10e2311f86eb8847e1fe23e1f853e851125c3f08711b0fc268c4c3f0ecf1d0fc8fbc543f0ff5190fc1034443f0a0d1e0fc351c583f0de71a0fc375c483f0c6f1c0fc9fbc503f0a3d180fc7604403f0adb1ff7c2e2c5fdf0feb1bf7c326c4ced27ef85a28efbe782e2bef87be8cfbe124a1a7091f7cfaac7bdf0a3d16f7c36bc6bdf0ad712f7c760473df0adb14f7c276c63df0b8b10f7c312c7ddf0feb1777c326c6ddf093b1377c3c6c75df0c7b1577cb3bc65df0a011177c2c0479df0a651a8e4b3be1b2a30ee9a77c280449df08711c77c2f8451df0c11072a4c3be134620ef9607835f27edf0bcd17b7c3a8c6edf0e6513b7c285476df3a5315b7c21cc66df0c2311b7c288c7adf0c5316b7c210c6adf0b8312b7c3bcc72df088b1beb4a5be08060fa298b7c2d1442df0dd91f37c76045cdf09db1b37c312c4cdf0c7b1d37c2de4761d2a6f85a28c9be10ee226f86ec8f1be2a022c6f884a8d1be2e9e246f93f28e1be782e286f983d8c1be18f2206f85e28febe15ea2faf8dbc8debe1c9227af986d8eebe5df62baf8c618cebe10e223af87e58f6be12562daf860d8d6be163625af856d8e6be1b2a29af919b8c6be6bf621af87d28fabe1a1a2eaf86a68926a6d5f08711357cd1ec755f248f1557c84bc655f0fbb1157c21ec795f0e7b1657c2e2c695f0f8b1257c252c715f0b5b1457c29ac615f0a2b1057c89947e5f1db51797c27346e5f0f891397c2e24765f0a011597c2d14665f0fcd1197ce4bc7a5f08c91697c33246a5f09971297c37641cb1392f85a28a4be1db2312f8da0821da425f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d113148c3ffc8523091f3e48c2d14b92315f93648c3e4c9923380f3a48c337ca92309df3248c2d14892370913c48c39dcb1230eb73448c27ec91230ed915c65c246168a509186ec982461d9e409185af9a042fe23731107e657c461f9a6f118aa09cc429e230e3d3b88c3f741cd9571187e699c4613464711865e835f2f6230b452d88c37fcd6230b932588c3e4c15fd7311854a94c464d02397ab188c346c86230d2508165f4461bfe5d1187ff9b446116a4d11869a82a7aea230bcd2a88d63042701651188fe978428a230e7b04715e4461b625911901b82ec2d22304012488c3ec4e22308532888c30ccc223285706805044618ee7e11877a833dabc230a7d3708d20449c235c113b08ca45cac2331173308cfc548c237c113d08d4844b42377e13508dac8494230a773af05c8461cc22bc4a908d0844c4236fa11bc65084614c20f26be08c29841d2d5c11b2089b046a8224c11b8089d0461cc20956aa08c3984103d6411859e9104619ae781187b39604611be681187c38de3290230cd735f05c0460802501187d898046efc24011bfb09ff861c025fe184b89bf861ae24fe185e39dd82efc304012bf0c3ec4cfc3090123f0c29c4f7c30e712df0c345caec16be1afb092f8611be73e187c394f861ece63e1bfd090f86dbc27de1853b97786156e79e0b6f0dfd849bc30af52f705d786920255e1bfb099786fd8245e184db94782f3c309af2cf0d0784d3c3490124f0dfd84e3c37ec128f0c3ddcc3c36ac105db5078615ea7ee1843b97b86168a6ee187e693b86134676e18adc95b86167a66e19aa391b8616fa7ae193f296b862e9e6ae1884a92b862a0272e185e294b8611f262e1849d90b861a767ce1977d9738636f26ce185c5933861f1674e1993695386163664e1856d91386157678e1854d963861cda68e18761923861f4a70e1844a9438674ca60e18486903864a2608e2bfb0c754492015f6184749bd861ece4f6187c399d82eec34521064355d868a420c66b3b0c237c8ec37fa13db0d3e84b6c30a0135b0c21c496c30b4539b0c3f34a6c309a331b0db18486c31e513eb0c5504bac30b7d36b0c9f949ac3174f3ab0c530caac3093b32b0c34ec8ac30f3b3cb0c2e2cb2c30f8b34b0c292c92c30d8b38b0c2eaca2c30c6b30b0c3eec82c341a13f30c38acbcc30a9b3730c336c9cc309193b30c3b34acc318ed3330c3e348cc308e33d30c3424b4c309853530cb85c94c330973930c3904a4c30b693130c239484c30b213e30c39b4b8c30fa5044a5b18684424c6185a29d186134654618746991866b7e44618d289e1861716586187e59a1861f76486191329c18611c65061a0d098186128a40619eb897282ff4309f52fd0cb65c92016fa18f28855029f430d7d3bd0c24ecaf430d3b33d0c2e2c8f430f8b3dd0c3f2cb7430fbb35d0c38ac97430f2b39d0c21aca7430d7b31d0c8994874341a13ed0c21c4bb430b4536d0c3f349b4309a33ad0cd17cab430f8d32d0c2e348b430d093cd0c238cb343379734d0c2a1493430c9138d0c3f8ca3430c1d30d0c73e47c2d41a185a29fa86121a5ea186a69ba867f3e4ea185289da861c8a56a1850099a861f9a46a184959ea8619565aa186359aa861d364aa18c129ca86109252a18a1498a861faa42a185509f2861f3a2056ae50c35f4d943345f2650c2e34e9430f4d2a50c3f34c94309a32250c35f4f143093b2c50c34ecd1430b3b2450c3cece1430b8b2850c3e2cc1430c4b2050c292cfe430fcb2f90c2c6cde430adb2790c3eecee430d7b2b90c396cce430cdb2390c39b4f64308e32d90d2c8440f96b2184b08af1296433a710dfc5cc8618f65321993698c861896432184ed8508afa430a012e90c268cda430f812690c3384ea4308fb2a90d2404ca43371f0a115148614027921843896486d5826921bd10924861f0271218670944861fc2612186089048611f67e2187139788692026e218a11938861db6762187c59588613366621ae80918861d1a1720bd10deb04b44345c13510c3cdc944318c93910cf2fca44340213110d70848443119506be5f08664ae1e06ae10c3a34d84335bf2610d8084e84309192a10c5944c84309a32210c3f2cf0430fbb2c10c238cd0430d7d2410c3cece0430a4b2810c336c31d960218b2882eaa804308713fe0c2d14bf8309a337e0c35f49f83093b3be0c2cecaf830f3b33e0c2e2c8f830c4b3de0c292cb7830fcb35e0c3a6c97830fbb39e0c396ca7830cdb31e0d9704878335bf3ee0c62e4bb8308e336e0c34249b830df53ae0c3514ab8336b30c12597061f1a7f80a2e0c7944f3830ad70a115670619c269c1847d927061c4e71c186fd947061a7a4900b0e0c289c83830c9724805fb069d825ec1867b9bb06132e2d96a760c3f34ed830d3d2b60c2f74cd830a3d2360c3cdc477d7ac187c396b061ece4900b560c370c958346013960c3e34a5830e8d3160c2e34858365013e60d5c04b983207f3660de30499830a5d3a60c3374a9833b7f3260c3c9c898309fb0d2a5e3061cc250c0ac60c3a8cd1830c232460c288ce1830b8314b75430610e260c185a2903061f9a7f4184d197d061ece6f41b92093d0613f67741862395d0615b2674186bc91d069c827b41b12096d0617f66b41bfc092d061afa734193f294d064fa26341849d90d061a767d4186a69750617166d4187c5935061f96754187dd955061c56654184359150610367941854d965061af6694186849250611c671419bcb945061922614185429050639f27e418bfc979061aaa6e41840e83f8a9c8308433b20d9904ac830e490a0a599061da6464184e99e90618a65a4186a99a90611164a41868584e8ae48349012920ce1fccb0162418200909061f627c41875197106dd026c418d4e93106ed02744185c1951061aa66441895191106116678418645961061dd2684187d1921066b2e704185829410615c6604185709010613c20f18bfc0c21c4bf030b4537c0c3f349f030d7d3bc0c24ecaf030d3b33c0c923c8f030b8b3dc0c3e2cb7030f4d35c0c35349703) (ReplayFast.packedGroup 6 0x6d0985ff934261ffe75098670954261ef66509867d914261c0e79098583964261d0e6909872392426168e7109866394426138e610987e3904261f267e09879a9782668f66e0992479382619ea76098643958262a8216fcb304c3e1cb41146099a3d9e8263b02288cad04de0c4d4137bb12504c701ce4130b452904d7cc4c4136c090afc50826fa227c099a3d97026f6625730b604c660c98130b453a04c3cd4a81349713204d93c4881308e93c04c3764b0130cdf3404c277c901308e73804c2d14a01309a33004dafc480130f633ff8c351cbfe30c6f37f8d6fc49fe30bef3bf8dd344afe3683133f8cb87c8fe348d13df8c249484e15bf1859e969c2d7e35df125f8c2cf4e7e30ecf29f8cb6f4c7e30ad721f8c211cfbe30daf1537577c6ebe26df1b418937c6158a59f0baf8c2a1cabe30f4f32f8c355c8be308af3cf8cc5bc920159f1970f9a7c61d9e49f185009c7c66ada51f185ee987c6a9e241f187c09fbc610825ef185c39bbc63b024ef1861a9dbc67ede56f1856d99bc61db646f184ed9ebc61bb65af1a9189abc6148e4af185c59cbc61f1652f1862598bc6149642f1864d9f3c614365cf1842d9b3c618f64cf185cd9d3c6405e34eeaa78c36bc557d64f1b478913c617ca78f1b418963c615b20876b478c277c91e30cdf3878c239ca1e30e493078c21dc81e30ad93fb8d7744bee3757137b8c314c9ee30ef33bb8c222caee309ef33b8c211c8ee30ecf3db8d8dc4b6e30b5f35b8c36bc96e30b4539b8db5c46cf55371913d82d12c6e30af521b8d1ec4fae35a912eb8c72e49ea16d719a3d935c615ae1540bab8c1004aae30dd332b8c24cc8ae30db13cb8c2ec4b2e30ee934b8d634415d14971852e9c5c613be517185a2985c6f8e2417184749f9c61bb25e71866f9b9c6b4e24e7187679d9c66ada567186d7999c6108e467184739e9c615ae2a6ead38c21c4d4e309a32538c3fd4e4e3040d2938c351cc4e30de713f7509c619b21374be38de1c4b8e316d53638d91c498e308773a38c3374a8e30f4f14bd591c6183e4471866e82ddaf0e30cdf2c38c2d7cd0e30ecf2438c21dce0e30b452838c7d54c0e30ef32038c27ccff630c532fd8c354cdf630dd327d8c28ccef63151d2bd8de444cf63367b23d8c2bd412bd7bb185aa96ec6108e6bb18cc192ec6d16273b1847394ec61b5e63b1856b90ec6380e7db18afc976c610e26db185a2936c6134675b187c9956c6c96265b187fa916c6081a79b18506966c61ec669b1865f926c61b7e71b1aa58946c617ca61b1b658906c6d5627eb185fb97ac6ad626eb1873b93ac61bb276b1859e8fe9aad630b453358d6cc48d635dd13d58c2974b5630ed91fd35aac64d4e4ab18aa09cac615b652b185c598ac6193642b185ad9f2c610aa5cb1868a83332d96308d92658c2b64e963291f073b552c6ffa20beeb258c3b3c896309df3c58d82c4b1630cdf32885a2c61bfe48b185ff9c2c61c6a50b1849a821fac1630b452058dbcc4fe631c072f98c3e4c2bf16f318e0393cc692627731a218857e2ae6374313398c312c8e63082b1a465ecc69e220fccad98c1004d6630fb12598c37fce6630bff2998c3ffcc6631d5d2198c5174fa630d532e98c5474da6309d32698c35ccea630a352a98c2d44ca630f512298c2444f2630d112c98c3404d263099107b8524c610e27131849d944c61e766131b318904c617167e318525978c61f1a6e3187e5938c619b676318684958c644ca1834b318c24ec8c630f3b3d18c2e2cb4630a4b3518c3f2c94630cdb3918c899413995231856d988c613b6423185c59f0c618965c31849d9b0c618f64c319fcb835f2e863084b2a18c346cc8631b793f88510c64aae0b44bc18c3684b06341910e035a0c6dda248318afc9c0c6168a5031a018980c61f261c06a018c701cffa30b5f2fe8c277cdfa352d127e8c239cefa319832be8c3cd4cfa30cdf23e8c3b3cf7a36bd12de8d4f44133d6bd185a292f461db273d1949f8c1eaa7a311fd3ee858f46193643d188aa8a23afba30a7d356057746179a6dd184299374612a675d184699574618a665d186a99174619a679d1849996746121669d186459274617e671d185749474632aa61d186119074614467ed1844e97b467f760d2cb768c2f349da30c353b68c5d2cada317d33368cd1e48da30e153d68c34b4b5a339573568c2bb495a308533968cb9dc12a552d1847398b46330642d1879a9f34619be5cd186d79b3461d9e4cd184238aafae9a30fff2a68c32fcc9a30b1f2268c3cd4f1a348d1110b56346144268d186a08340291a308713868c268ca1a32abf3068caf7c81a30ff53fa8c1034bea30dd737a8cf37c19994f5186d89dd4617625751869899d4616626910a3a8c21c4f6a30b452da8c2c94d6a30e4525a8c3424e6a30d0d29a8c3244c6a32b7d0bfc50d46168a7d51852797546188a6d5187e69354613467551865e955461d7a6551ab8891546149e7951849d965461f52695185c59254618d60958b8a8c2d54ca215151a628985465b7a41519a3d9f94628460cf6af28c21c4dca30ebb2728c36ececa30b8b2b28c312ccca30fcb2328c236cf4a309cd2d28c3734d4a30f8d095a529461f9a7251855194946379a625192bc909462ada7c519238850f2b8a30ef73628c3b2413314c5184539d14611ee545186db991461d6e445186fd9e14614ee36aeac28c3a34d0a309cd2428c6f14e0a31ac52828c2d0c28056051861a901462fa67f918ba58dd4abf2309a337c8c6fb49f230b5b3bc8c3d6caf230b8b33c8c3e2c8f230e9b3dc8c3eecb7230a9b35c8d7a44972325790aa85ce46168a539186ff98e461ffe439186d09f64683225d91845e9b646185e4d91845f9d64612fe559185bf99646113e459187c99e6461e6a599185a29a646a822499185309c6461aee519186ec98646167a5810a0c8c2984fd235291274857a46121a0854b748d94441b0d4e918730827baed23090d2b48c99dccd230d7d2348c3b34f5230ad506ca56a461abe6a918a6a92a4612be7291ba888308aa523)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x871250cc3ffce4335da9290cdefa4c4330b81210cc2104f8330e092e0cc209cd8330e49260cc25e4e83368192a0cc2e1cc83317d3220cc5d2cf0330c352c0ccae5cdf51681985a29206616aa7019bed49406628466019856d9006613b67fe985c597fa618966fe985ad93fa618f677e9aeb495fa61a4a67e9a29091fa610fa7d20bdf4d51a4b7d353e935f4c3c5c97d3092f39f4c23bcaad153e9850098fa610e243e985a29f7a613465de9bbb49b7a617f24de987fc9d7a6140a55e986d3997a6169e45e987249e7a612f259e9bfb49a7a61db249e9853e9c7a616fa51e9849d987a61a7641e985c59fba61f165ee986c59bba618d64ee984359dba6312256e985ac99ba61d5246e987489eba618a25ae987209aba612824ae9a1749cba6562e52e9867498ba63efa5c50a174c1004f9d30fb12e74c24ccd9d30d332674c2ccce9d30c532a74c354cc9d30f532274c214cf1d30c332c74c274cd1d30fd32474c3404e1d30d512874c2ec4c1d30db12074c24c42d657f698a1197da615b66f6985c593da612764430bbb4c2d14aed3766933b4df6a48ed314233db4c2b6cb6d309db35b4c2e2c96d30c4b39b4c2d6ca6d3093b31b4c31ec86d35d693eb4c34943f855d6984d19b5a61b9a4d6984e69d5a6121a1150aab4c2d14cad3248f22b4cd1ecf2d314232cb4cc1ecd2d30d2524b4c3f14e2d30e2528b4c7f34c2d31bed20b4d7944fcd30c4b2f34c2d6cdcd30b8b2734c3eec94a176698500959a6168a666987e6919a613467a698452969a6194a6a698552929a610ce7269afc8949a6c7a262698692909a644ca7c69af48971a614566c698ca8931a612967469843e91442a8d344693234c36bca751446982009e1a61f62586987ff9a1a6125e486986679c1a6520a50698724981a612f240698be99fea62e965fa9861a9bea63c864fa98af19dea6687a57a985d899ea61c2a47a986a99eea616825ba985699aea613a64ba987a89cea616120b10a9d4df6a4c753142321d4c239c68f57da9a96482d12bb53087136d4c3f349b5309a33ad4c3fd4ab530a0d32d4c351c8b530c6f3cd4c3bc4b3534c8934d4c2d6c93530f5b38d4c336ca3530b8b30d4c3e2c83530a4b3f54c2b6cbd530ccb3754c2a6c9d530f3b3b54c508cad531bf53354c708c8d5309513d54c2154b5530e553554c319415214aa984389caa6168a52a984d198aa6889242a986ba9f2a6d6525ca987fa9b2a6081a4ca985069d2a61ec654a98723992a61a8e44a987739e2a61bce58a985e79a2a61f5e48a986379c2a6117e50a984df982a6177e40a9873b9fca613ea5f29877a9bca617de4f2985ef9dca67486572985cf99ca61db2472990339eca6107a5b29900f8508ad65304012594c3ec4e65344492994db8a4c65309012194c2344fa530cd12e94c23ecda530ea72694c2e9cea5308172a94c345cca530c972294c3c9cf25352892c94c27d4d2530ef52494c319ce2530ce72894c3924c25309792094c30d4fc530e652f14c926417616e29846f938a6140276298438958a6168a6629a224918a6b0527a2985c0968a610826a298670928a61c1272298483948a61e0e62298413908a61c4e7c2986fd970a613ea6c29877a930a6150e74298523950a67486642985c3910a61db27829853e91482b0530daf3414c2d14905344493814dcf24a0530cf73014c229c805309fb3fe4c3adcbf9309b737e4c2adc9f9341113be4c27d4af93558933e4c2edc8f930fb73de4c3924b7930c3535e4c7b4c97930a5d29645cf2611ce53c9820098f26889243c9b1649f726ed925dc987009b7261c0e4dc985e39d726144e55c9872499726282a45c9b7489e72613ea59c9877a9a7261da649c984e99c726190e51c986239872618a641c986a99fb26186a5ec987329bb261de64ec986398bf42ed936ac92b64d1124cd937ac92364c27d41bbd7ac985a296b261e9e52c8b564c2f9495930b453964c3b3ca5930ed9183d58b2610e242c984d19f32688925cc9852e9b326e6924cc987fc9d326080a54c98703993261a9e44c984979e32617e258c985979a32613ea48c9877a9c326284650c9879198326124640c987249fd2612f25f4987a79bd261b9e4f49876d9dd26f842574987c599d26131e474985e59ed2619d65b4986dc9ad2617724b4984b4822c2e693444929a4d5624c693714921a4c289cfa930e492ea4c5054da936e9126a4c27d4ea930ef52aa4c274cca930c8722a4c311cf2930d532ca4c30d4d2930e6524a4c31cc1429714984d794526168a6149876c9052613467e49b3c49792688926e49b324939261a5e7649870f95926c0a20e5eb324c268c8c9314233d24c20f4b4930adb3524c276c949373213924c2e2ca4930c4b3124c3fac84930c9b3e24c2d6cb893093b3624c20ac98930f1b27445d12668f6544992479912628461efca224c370cf0930d5f2c24c335cef11684985a2921261a4a704986ec941263f9a6049874b9012618967f8984b097e2610966f89868d93e26be220956bbc4c237cbb115789b6c48268acf13154123c4c3454f7130adb2dc4c276cd7130b8b25c4c312ce7130c9b29c4c3c6cc7130c7b21c4c3654fb135e912b44576261dbe4d88b6c4c2cf4cb114d89856791a22eb133f471593556261aea7150b2c4c76048b130a3d3cc4c2b6cb31309db34c4c2e2c93130c4b38c4c3faca3130c9b30c4c2d6c8313093b3f44c20acbd130f1b3744c31ec9d1322653b44dda44ad1308e33344c31f4a461468984d79ca22f5130e612d44c2984d5130f2f2544d0824136d728987b398a22a513651106b358a26f0624289b6449f2261aea5c8985bc99822d9130b7922445322610e2748984d1952261fea6489820683332891366093c44df424b11315f93444c701c91130b453844c3e4ca1130cdf2b845822610e24089849d9fc261e765f09b3189bc2617164f0985259dc261b1a1234ab84c2d7cce1308e72384c2b5cf61308472d84c3b3cd6130daf2584c660ce6130f352984c277cc6130cf52184d4dc413dd7d0985a2974261bfe) (ReplayFast.packedGroup 6 0xe0937fcc24249ff308fb3bfcc261caff30ac733fcc3b1c8ff30c273dfcdade41c4d5bf984389afe61ffe4bf9a2249cfe611a253f9820498fe6141243f987bd9f7e612ce5df9850b9b7e61c2e4df9844b9d7e6d6f20a96aafcc3ffccbf3444922fcd7be4f3f370f92cfcc2c1cd3f30ba724fcc2d3ce3f30aaf28fcc31bcc3f30d6f20fcc33bcfdf36b79077757be6168a6ef987e693be6134676f987ff95be6889266f985d691be6197a7af986b196be616c66af9855692be61cc672f9864f94be611fe62f9ab8890be6deb27cf9b044973e615f26cf9869e933e6127674f9859d953e6171664f98625913e6157678f986dd963e686a268f98651923e6117209c2b87cc660ca1f30ecf307cc277c81f34f793fbcd5de4bef3092737bcc3b9c8c114f79867d9dde61c8e4608abbcd1124cef34b7923bcc375cf6f308372dbcc3cdcd6f30d3d1ab652de688927379bebc94de61a7a63798ec090de6177e347abebcd1824baf31c7526445b5e61aea4d798cc19d5e616be55798438995e688924579b0bc9e5e61c12597985639a5e61d8e497986139c5e61c4e517984fa96702c2f30b4520bcc3f34fcf309a32f3cd1124dcf341b9273cc2eb4ecf30fad2b3cc32f4ccf30abd233cc2d8cf4f30cc72d3cc305cd4f30e17253cc20bce4f3096f293cc3cfcc4f30f2d213cc2ab4f8f30a632e3cc398cd8f308ff263cd5c44e8f36f592a3cc2be4c8f30d3d223cc27d4f0f30ef52c3cc24ecd0f30d3b243cc2cece0f30f3b283cc307cc0f30c3f203cc2e2cff730f8b2fdcc312cdf730a4b27dcc3924ef730fcb2bdcc306ccf730e9b23dcc2aecf7730e2b2ddcc206cd7730a9b25dcc22ece77309ab29dcc36ecc7730beb21dccd85cfb7326772edcc3534db7309d526dcc317ceb7351b92adcc3364cb73435122dcc303cf37308b92cdcd1d44d37309c324dcc3c14e3730e830451546e63c8661b98b0390d4283730ecf3f5cd1124bd735ab9375cc23449d730f7b3b5cc285cad730897335cc2a5c8d730d3d3d5cc27d4564d5ab982009aae61f624ab985e69cae6889252b9b99c98ae6120242b986689f2e615a25cb987689b2e6124e4cb985d39d2e6102e54b9868b992e6162e44b9864b9e2e6a51258b984fa9a2e61dea48b986339c2e619ce50b98724982e6186a40b987329fce61d625f3986e99bce61fa64f3986299dce61ea65739847999ce61de6473985399ece61b6a5b39922b9ace6142a4b39858e834b2e6730401299cc3ec4c6730bcd219cd1124fa734bd92e9cd48e4da730e01269cc3b84ea730de12a9cc33ecca730b07229cc231cf2730bc72c9cc3f1cd2730a27249cdba44e27309f5289cc3bd4c2730c87209cc311cfc730e492f1cc30d4dc730e65271cc5054ec730ed32b1cc274ccc732fc9231cc314cf4730d532d1cc25ccd4730c73251cc2354e4730d1d050a548e698726239be1c908e688920ddebe1cc34f4b87309f5361cc277c92014c3985e69d0e61d46543986ff990e68892443984969e0e61b46583985d19a0e6106e483986b79c0e616fe50398416980e6145a403987bf9ff66ab125fd984fa9bf661dea4fd9842f9df66103e57d9841f99f661c9247d9861a9ef662fa65bd987329af6662260a14a5ecc2d14e7b30fcd29ecd1124c7b30cd921ecc3d14fbb345d92eecd5b64dbb3083726ecc35bcebb30b7f2aecc3dfccbb341d9040751766168a79d987e696766889269d9867d92766160e71d987e394766144e61d985fd90766ab127ed9857c97b661a7a6ed984fa93b6637ea76d995eb8995aadb34449336cd6b648db30f373d6cc27d4e9b15ad9a2249ab6685b24ad984fa9cb66167a52d9877798b6613fe7588a16cd1124f9b374d92e6cc3bbcd9b309ff266cd5e24c38174d985a2953661f9a64d984d19136615f278d9869e96366564e68d9877e9236613fa70d9850794366114660d9885e86fd281b30d5f3facd63c4beb30cdf2bac5bd66168a4f5986929dd6632a22264abacc2b5cceb309df23acc660cf6b344492dacc3cd4d6b34aa925acd3564e6b308d129acc23ecc6b30ea721acc2e9cfab30ee72eacdd124192d6d599f7d82d129ab344493aacd2564aab30f2532acc3c1c8ab30fa73cacc353cb2b30faf34acdd12415dd495985a29c5668cb2515986bb985661eee4159873b9f966114e5e5984fd9b9661b6e4e59875b9d9661bf65659855b999661db25150a32cd1124f4b30ddf2d2cc2d14d4b36e99252cd9164e4b30b07292cc221cc4b30867212cc2d3cf8b30c6f2e2cc35bcd8b308af262cc24f4e8b3353d2a2cd8c445b796459b82c9116619c2785987bd961661c0e6859872392166df320c86b82cdde64a0b30ac7302cc285c80b30c2f3fccc22fcbf33081f37ccc923c9f33093d0f7e5de661d9e5799843899e661f9a479984d19ee66d3325b9987fa9ae66141a4b9986a39ce661de25399a64498e6617de439985ad9f6661eb65d99866d9b666127a4d9985c59d6661f16559985259966615b6459986659e66615365999879d95aa2d3330b4524ccd4664e3335e990533546665cf66199849e9066628467e9985438d1eabd33093d1b3d5ba6617ca4e99b28c9da6692325699856799a66dc32469987679ea661b5e5a9984239aa6685324a99b14c9ca66ae32529984df9e262c5330f173c4c50a6611ce7c9985af97266168a6c999a3d932662846749996de952661a4a6499871291266b0a25518bc4cda264b13308e72b8c5a2669912489985cf9c26616b65099866d982661716409985259fc6615b65f19879d9bc6628464f198dfa9dc66520a0bf6ab8cc2d14ce330fcd238ccd1ecf63314232d8ccb6f4d6330d25258cc3894e6331fcd298cc312cc6330dbb218cc2a8cfa330ca32e8cc55b4da330b03268cc39b4ea330b432a8cc3dd412bd65198670914661ef67919870396466160e691987239d12292335e19388cc3be4a2330907308cc269c8233094f3f0cc2f3ce8915e19a30c9b866158e4e19850b9d866185e561986b799866117e7448a30cc1004f4330a012d0cc3ec4d433)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b85864b9ce1613ea538587308319ac70b4a8521c2dce44fb0b0b452ec2d1124db0b0d0726c2c353ceb0b0e6f2ac2c2bbccb0b355922c2c27d4f30b0d3d2cc2c37649201698587ff92616113e718587339461616ae6185865790642830b0dff3f42c2c5cbd0b0e373742c3dbc9d0b0cff3b42dce44a8095685be4299a161b424685b9429ea16c90a5a8587739aa1613ae4a8587d79ce42e50b08bd2942c305cc50b0fd72142c25bc83217c8586ff97216e90a6c8587eb93216a80a0d7eba42dd014a90b09d73302592161bfe4485a4429e216122e5885851b9a21616de7390a442c3cd4e10b71052842df414c10b63052042dec14fe0b77052f82d9c14de0b0ea72782c353ce7217705846895c161f4e7390b382cd1ec8e0b248f35825ec161e4a5b0585d39ce42d60b44492582dea24e60b6d052982c325ce7216305847d90c161e0e7390be82c249cba0b0e5739c85b416168a4d058a119d416dab255058fe6994161896450584259e4161a365905af889a4161efa490586ec9c842e20b44492882c2d24c20b0afb2082c349cfc0b08572f02c295cdc0b0b372702cd1ecec0b14232b02da1245119660586ff9181617fe7a05a22496816980a6a0585a49281615f6720586939481610ae6205852b9081617ae7c05851b97016166e6c05879a9d122980b1c073a02c57e4a80b0b453202d0364880b08e93c02c3764b00b30f93402c21c4900b0fff3802d1124a00b6d793002d6fe4800b55f93ffcc3384bff3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcd73a02541168892604586d090116e50a7f85b4c297e16ad0a6f8586ba93e16d70a7785a3c295e16166e678584fa9d0428f0b0dff3dc2da214b70b0f3531c25ae168892) (ReplayFast.packedGroup 0 0x1911688924445ac229e116f6221c06ac22c701cd08b41852422d4114e08b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b76 : f 76 = false) (b87 : f 87 = true) (b106 : f 106 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 84, 152, 175, 212, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 212 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h84, h152, h175, h212, h236]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b106 b118
