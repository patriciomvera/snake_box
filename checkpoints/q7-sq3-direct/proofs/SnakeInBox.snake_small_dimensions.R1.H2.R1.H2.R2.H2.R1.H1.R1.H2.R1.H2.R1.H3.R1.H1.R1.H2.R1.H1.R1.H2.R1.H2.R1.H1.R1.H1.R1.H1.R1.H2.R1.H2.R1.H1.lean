import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776551452888604804) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 26939175854093))) (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186381) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 95119232770189) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 101717107859607) (.fork (leaf 135802102669463) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992414602499211398) (leaf 57730333810761))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 120410416455883) (leaf 113813212455051)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 122609439695047) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523123217) (leaf 101553901350691461298487368))) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 119311307530389))))) (.fork (.fork (.fork (leaf 134705007239381) (.fork (leaf 134704738771141) (leaf 119311307415701))) (.fork (leaf 134704738771093) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 142662397308512430458470552)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 68725718556701)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212065))) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 123709890896033)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 69826438291503) (leaf 61029808201775))))) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 68727732084845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4473273) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14362001467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661569302606)))))) (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 39998783592) (leaf 40133034092))))) (.fork (.fork (.fork (leaf 5784135) (.fork (leaf 48189956681) (leaf 48995361355))) (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 52619682389) (leaf 6431319))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff2cb498fed963e0fcf03f401fa50fd40fd6038b038b81cde0738075581d581e8c0f4707b581ed81f7607dec7ab07fe07ff18fc4c7d28510039501d240f340f4771ce8f4f83ff03ff81cd60ea703d083d9c0fbce39d1f8d07fe07ff03ffcb2d263d307e781fa00fd287ea07eb01c581c5c0e6f039c03aac0eac0f4607b581ed81f760f965ea70fd7b1d198f14c79a8fff03a738f1f1c7c1ff81ffe5f7e311623e69164d8e3eb2d20b260ebd042e31ca18ea5c7388b162b14124e00ffc627642b818e58b2d263b125bda14401c1e07a407abaa26517b55b66b2d20e1603cd03db80f7ca53845ed013b2285c3ffc1f2e073003a703ce80f5d2de60ffc073e03ae01ea40f7807f165bddf7eb1c7a10b8c728627a473583a9c0f420f6796f705f1039d03abc1e940f6f96f307fe31c5a3abcbefc3f6a0ffc596931bca12680e02072203a483a5c1d4e075a43af3892c0ae02fb721891815831945c300c590b6b462da1ff8befc622c43f8038d81c6e073c073d03ad81e9c0f4f03dd03dd80fc40fc603f61892cc5a0856c288803e290fa8e34a42730273c09d0077a43b622878c08e85ec02f5017290dd086ea46a381a981b940deb06fb81ad01be60c5671688a1a3169c2da90ffc1c7a0ebb983a0c6748504050f014381434076c478f23cb936f2345070b74bd185b5a316d0ffc63204495814e850d0e11246b321ad11ad685e106a381a980d521c5a06f5837dc0dd40df607db231590c320c2f02e532f4863dc1ff8c604e310318a03ed90a9862f343742351c1bd6062c458d57e285b5a1864185e630c0b9507fe316e01db136f38bae08e08c5b437421ba91a8e06a606e5037dc0d680df3c5c107fe062b237ad0dec8dee46a3835280d4c0d66037401be00df806e63179983e87db42dad0ffc0b1a165e8918d0ed885d6316e05ca85b521ff8172c0b7e5392b8b89186c0f2e45052a3b83ff02c687db431ed167605b245a5df8b85b521ff8172c05ec05bf3817509d20f0e4447613b863da192b065c2cee1dc4bedc9a8e605603ff18ab50a08053c0535814e0143c0a1a03b623cb909d062c0459d9813862da1ff8c5680f8a702f03ed9ac868dca46a381be01bf41c7f18f70c5b43ff03e29c0bc0fb6461789cdeb21c2dad18b687fe0316231590bb80f8a42e5217b00ba4076c427418a450a74286846b3235ad0a120d470354837dc1bec4bd2063da1860185e0f2e702f0fb68b53a1a981b6e06de3142a2cec0b68981346e5a14781a940d5b9d350470462da2cdc15eecbcd456322bf90ae4848906179254463dc1ff8c4e8073c03ad03d380f752dee0ae06255312d98978c4cc626a3133a14400e54079a96f708a6072b0396e5bdcbedf131c15001cb4079996f7596914a6189600e800f5796f70dfe038481c325bdc1c840e94074c96f718ca18081720e5c6565a409340701039101d241d2e075e57db86328b16757fe0ffc0ffe2cb4988f909340701039101d241d2e0eab43ad21d790ae16cd21ffc622c711837df81f9e07ea038b038b81cde073803ab03d181e8e0f6bc43907fe03f801ee80fd9889e0ffc0ffe2cb481fc9befc3f5e0ffc0ffe310d01fa50e2c0e2e073781ce00eac0f4607a381ed81f76f53a08e08b6b462da1ff8befc0e36071b81cf01cf40eb607a703d3c1eec07e23089b85b50bc2062602e88313cc3da84e604e7813a00ef4876c42f5017290dd086ea46a381a981b3c0dca035a037cc50d00b37060b016c918f68c9705a7829fd1476241a16d687fe30ea81db10bd405ca437421ba95f6e8d470353015b0a2200dca035a037cc0fa8a8680e3d01ff8c1cc0fb642a602c682ac42dad18b687fe04bf985f40b9485d605dd82ee8c368892b05370a1a11ace86b446b5a14241a9406a603548365c1bf606c606fb0305818360c7b4277019310a000b4a0797318b47db41ff8c3368d1f4ebb832a80fa88670288812fb02e008dca46a381be018b687fe060b0306cba128c7b478f214a0149c0a0e078732ebc7974316d0ffc0c1630aba19c1c1d00caa03ea233b81a5c511025f605c011b948d47036c01be0ba128c7b42900325c19140528052702b5d17e40f0e47972221812be26fe16d487fe03742bedd1a8e5110037701f510bdc9d7730740175816fce16e060d8f1e85072be085b521ff8c2246129688801f51c29c84e80ebb86de4c1d0615a4282014381434098744c323c7934283cbac2ae8b37060b614485b522dad0ffc060c060d817291e3c85d605072be183ff01db1143c605d427302cdc182c61443096984c47db4316d0dd086ea46a381a981b940deb06f992da42d942a6817de3c5d4b91219a10cd48656032c81a181a14e87616d6860c02e521867077c2dad0c1805ca42eb297e83ff0bedcc248076c450f604985b5a316d0ffc04e83024a141014d60a1a0797381781f6cd64346e521830182c0d4711dc05ca83ff0f8a829e029ec0ffc605d03b6213a01f1487fe0593183001f6ce0f70316237ad0dec8dee46a3835280d4c0d66037c01bf00dcc286802382316d166f7e3e0ffc60ca1434181e00fa88ada0ebb9838c18ae8deb46f72351c0d4c06f8037360e6833825eaa5eb4316d166e0c16bfad08df423821ff8185e0c3607972282854f68caf0663019a42e4417950228a1de9111c04460787211e1120e0906452782d2c2cd40b370b650d66435a235ad1a8e06a60354837ac0dd40df630220c5785b5a316d0ffc0aff30553825950d08d66435a235ad0a12605e06a381a980d520f2e46f581ba81bec0c57430c0186b02041ff80c588deb437b381591a8e0d4a02b6144401b6c0dbb03ea215c80a981c7a0ebb86de4166e0af742a30aae820022da90ffc0fff303c01f5197a00ada02a6071e83aee1b79060d82ab91e3c8a0e153da32bc198c06690b910575108a48654420b032a80ce00cfe04c3a17402a45444016d687fe302b05c0197222fb7062ba37291f6c8d47037c1819c0b94861a07972282b02f4316d0ffc0c1a030503c7918f68a0e030c03cb9125f18b60ffc0b2607c53811c5f6e6056302a062c86f5aa50c6f742dadc092a86846b3235ad1a8e06a906f5837d818aee0202d5b060c060b16db83ff14440c07e1f5216d68c5b430c830bc7618172a08028b6b444d1807d50d08b5f06b321ad11ad48d6b46a381a981a9e06a906ab81af00dac0deb0375036ac1bec062c462ba2ae8c04005ca45d381750099284cc672185628b560c5b85b5a316dbf5c5fa102e521758bfd0062c46f5a1bd91bdc8d4706a501a981acc0db606e381be01abe0dbb037e01b400dcc6001463702cdc0ffc05b26fea02d287db411c118b687fe063da2cec0b64df8a048322d2c1f6c8b1a023821ff815fe246342b9016b1139e0afa457ba11e40928077a42a5063ec23042dad18b687fe059b81830182c05ca42eb17f501f6c8619062ba37ad1bdc8d47035301be00dcc0c7b45a505b282382316d0ffc0aff058d0918d139c0f0e44b797eec18f686f846f921be91a8e0d4a06a781af01b3c0dca036201b900d8205b257a110718617014a018ae8deb46f7237bd1a8e06a606a7835f81b0e06d0035f1071862da1ba10dd48d470353037281bd60df303162315d166e0c1619ca05b283ff17e241f6c8470462da2cdc0c18062c46f5a1bd91bdc8d4706a501a981acc06f8037e01b980b648b4a05a5831ed120c8a3e0c890aff059b818300a92062c46f5a1bd91a8e0d4a06db036ec90a43ffcb2d25db344bf813b0be32856c02b802b7c0f9207ca07cb81f301f3607ce070f0387c0e600731074f03ce81e7607ae07af03e791efe8f8f450f02f68164c0b6a47ff97cc50bac5f322fa6071e83aee0b7e6fa82351c1bd60c57430c81f2116348c9618b686f8063da716da51c316d1ffe09ce03c0a737c18f6bc2c46efa1bc50de48d4703530353c1acc0dc706f701b441b9c286803162315d78628642030c8293c0b5816ca185c717216d68c5b45fb2377d0de286f246a381a981a9e0d66037401be01bdc06d11434017290c588c574305031ed192c3012453fa14b93de411c11ffe59692f3297c28bdfc886b0240012041bfc0e1f438c81c680e3c5e791c7f047047ff965a4114c08fe047f81bf80e628e76073b839fcbcf21d061ffe59692f7917b491c2e0e5a079b03d791ed407b807bd979e47bf42dad18b68fff2cb481718171e05f1063b818f00e30073a07b782e1c18de07cc47efa17f1b4ca55c8050f02f681bbe86f1580f2351c0d4c09ce037a037b8985c8c5744f9062082382316db2d25e716f4921440144e0a2b038401ca81d2c079a03d103d2c0f540f56047d01eb1143c0bda188481e71125e5eb105b5a2fe91bbe86f146a381a980dd00dee0e3985ca82eb17ab41e7cb3e774fd0bfa4a912377d0de285a202d20351c0d4c07a046a301ba01bb60d7b06f702c68bcc20c5743c8218443dd688cb0332232a80d12068c058322b982b8c316db2d25e84431d03f9d143c0bda0b38237ad1bdc8d470353035980dcd0e42bd005e7e4390839aeb00c1c000e295806b2d25e78475501d601d7c8bda542159692f39a2f6820368fce5f6f56014bf655f887ff81f240f940f9707cd81f381c3c0730074f03ce81e7607ae31f50fff2cb482c58bcbc68120c3404b9083d862aacb49678808e0d9692f2aa12000e32071a038f4620acb497949164c3f7eb2d259822cb497921114c06fe073b039fc0e828bda604f0400446fa2da9b2d25e2642040229c08a808aa0390839680e720e7b039f01d01abfc8592072f2399d125e0ada02a6023690cc886664655019640d180d1f068302c1d7520055845d78b7e82002237d16d4d9692eef17819101c086e021c01c001c2e0e2f038e038e81c7ccb4742c90386d0e24892f056d015302b948661466328d2119540caf068581a0815968bae0ab159692efa82c980f7c0f5703f303df81fce0fe6075f12ca9ae9c596907c73185d0bc227255c7b0b6a462d21ff8b2d20b7a031a031a80eb007b807ed82db80b740fde6ba7016481f4c8f8743eca24bc15b41c7a02a60b3a82ac42dadb2d209ce04e797748bb8a875803dc03f6c1fbc8ef26ee50f0b85b5b65a40e000e17071d038f90e088e0b6ba70287817b4167d5ed63c08acb497709bb7a3afab2d25dbd07bf03f9ca3f7185e16d68c5b450f02f68604e8601030103bdd0c5497782cfb0fff2cb4965fcbb3684e602740391c1dac076e476d03b5c0ed20724076d81d991d0c0e06076503b1c1c0e07640763015c0164d302a16d68c5b47ff965a4babc85f105f5031dc0c780718038d01ce81cee0f4a07b781fb80f988fdf476ba15c0b4ca0b262ebc03e9d125e07c4553c02b683aee0ef34dbc8275c38b405fc6ae407da8563942e897c005fa42fe21e190bc20a7b04eb81f111de6892f028491b29599a0caf2e1c22c680fb48b3702d2016d11b948d47035701b60c2fc100516d68fff2cb4974090828093a024f01c000e040721072301d281d2c074c074f23aa80eb00eba075d83af91d0c8570049781424164c4d472189017e90bc20e9b6e9681d4154f00ada0ebb81d1154f689d7065782cdc198c0452421e01585135e8aba43612351c36a565a4158e5d20453d8a1a18cd48d66458d0351c0ea48dca059b816902d852fb02e00cbc006e52372d0e888d4706a501be00df85d07458d01d49166e05fc462da14d80a720a772e84a1898185e064418f74bdf460b0c56acb4919a909d40e8b5666dc3885b5a316d1ffe59692e52217200bfc06010301030180c740c76071d01c780e7c0e7f03d481ef01fb605c103e723f9d1db68570049781424164c5cb142f081f19b9be853c1434231592cd6359ab99acbec062b228681e5ebb50231681f719fd285a4059b81a980dbc06e1057d22c3d08b0046108d90fab553c02b683aee1c5a077baa9ed0fb889d7065793fa5166e0cc6035312f350b688452435d037b80a940dcb421e031591a94053802870361812b613660f8c862946f5a37b91a8e06a606b301bc450d0167d25f603bdd54f03eae1ffe5c8d03e503e5c1f360e1e070f81cc00e620f3a079d81eb81ebc07666e47063e90ad80adf07bfa3e3d3aee1b7938b10b164ab3596902b816794b90488a606ff01ca81cb40e6b2d9a0740853ba1baacb4971e10a800e1603860396c0f340f6707b7165b43df565a4b8d00ed603b723b680ed20724070303b281d8e0e070763130295f6e0a7b053bcb1cacb4970d81eae0fce071f03df81c7e074103d603f781fcc4d4717db90c48125e050902fd217841f1cdc5103eb2a9e097f61df2158e5969059b93f2c2d4e97004353037291b9686de03708351c1a9406ae036c0356c97c007895666817f113ae077c6e1c22c68ab503eea11bcda8c08dd5c2d07ad8386c1f0e079c03e15c2f853b8bfa872f81c3acb7565a4b6b45b436e11a14400e120e5603cc81e840f4965b616d48c5a6e0522f9817ce05f4038c839d81e9607b803f0018c0125e431217db82c68319407d94b5483c2d4524293547d3229ec14ef2e4608e08b6b462db6f41144e0514051583cd80f54092f058d014240f408b372df403cf90b4805b046e521b991b9c8d4703530353c0dd00dee03790632817f48a7b053b855390c5886192d5b0ada0ebb8a9e054f6877246578275c198c1c204228a11490ca888860447010f01954077e426c219c00d84b45046a3825781b0e271a08028b6b6de3a2a1c15140e1a039703da89a8eb69e0802847045b5b6ec5087208770240838ec16340e26459b96ed81c14aa780388a1690b73416c213ae2adb42b0a632930081b5ab7485ba62cb723f280fa2db7c456d075dc0a6017224a2f2a7b873f024bedbe411c116d68c5b458d16e48b2dc8b2f02cc157e11f5e8dca46e5a351c1a9406d80374036b8342eb4b60802847045b5a22ac08ac08af039a22cdc0b4805b046e52372d1a8e0d4a06df81ba01b760b0e42be22be90aa00ba70b955b652cb7239990a122a78056d075dc54f68e4b459b832bc13ae0cc6156da11493194843c037421ba91a8e06a6036b036a96ead57e10fa28dca46e72351c1a9e06e80379063282cfa2a781ddf086b037f01c201c2e0714071781c70125e15ca61890bedc0cc28cc642848632819540caf0b3e85aa41a3e067203822d618705d65a4b67685100384839580f3207a103d25a33acb496cc50e320e7607a581ee00fc02fb70c65165a949ac1001080288df423823ffcb3f65b0a42080104809000e3b049781424b63c07114e3d075dc15b43811b4830ac72d89a63290dd086ea46a381a981b940df32d3d229ee3404becd14f60539053b813a89722168743833262871356991158e5b04473f01ea81ef569b608028470462db6a1d144e05140515028ac1cae0f36049781424b5485ad003bf213a817f48ddf43782351c1a940d4606c383618214e89ca44af022180892082a441596b8468a084c14bc7cbc682002237d0ce086724673232a8195e0659032a0333c198c066602052227911bc846e42311cf696668237908dc84612d6496a302cd96af2178e1b795c461504893924c0603c821e810ee48a1a061b059f54bb214060802da8c03b9259f51bbe86f046a3835281a8c0d86026c226b908780440049f820a9130e84220338219c919540caf24d423318aee4178417ac18ca43742351c0d7006c206c78377c97c0077e56668237908dc84582d4601dc913ae04d844d72110012b6850e060d89ee9cfbb287d6b1806704bd54fedad36169b5125e5a764c6521ba10dd48d470353037281bbe0df327e58316d0b688b67459d90c197d9a29ec14ee04ea04eb92e441c9c8e4b64c50734acb4da338200a2dad150e0544054501cb897108a7b85bb0401423822dadb4985a36454382a2c0e5c0f7a040d81ec19a8e2cbd03d933fa50d4c06b0036f02cdc15ee857c4adaa306c09121182080088df47ff81ea81e7caa7804978142438f41d77056d05f8036f22a7b446f21565195e082f032f0331808a4848410fd59692d18239f85f6e18ca2cb52fb38200a11c1b43085e80c6521ba10dd2afb746a383528115604560457820781ccc8dba06d381b800aa82cbd039a21621166e062615f52fb3453d829dc09d409d7049782dad0a125a00073303bad0f04afb70b53a913c6b184a1f435305f886b5c8dee078d217582ebe18b23aee2a78056d0a9ed494a3b7a08e08c5b4597816601c560f6a07e5023ecabf08dca46e72351c1a9e06ae036c01ba00de418ca0b3e83bbd2d5211cf67d35969058b16785164c3f3a080088df6cb496729081008a60453837f80e540e5a039c839ec0e808e476aff216481cbc8e6744978142415b4054c125908de85b523169b37e8b7a0635038bc0e320e7607a581ee097ae3b5ab2d259bc45930e3facb4966e5164c3dfab2d259a4076d01c901c0c0ec703b203b1892b0d74e0765a3b39125e0ada02a60918d38b4bc5d02f081d8109d4beceb2d228180200365a4b31a880e038401c701c7c892f0ae532d1d0b24066146632386d0e248caa065782b680a980d1f034121c5acc5965a51f7565a44a1659692cc0965a4b3080b26b30159692ba722c983d642c983df52e2c3eb43ffcb2d205940713838a81cd4073603aa01e880f680fbe07df81f900f9287e642b802c98b2d22fb70c650ab6d14f72f7211be8b6a45b5a31690ffc0ffe07ff81884b1b08594059502cac0b2c0c6b0713838a81cd40736075301d500f440f6603da03eed1f7c0fbf03f123f1c0fc808e6023a018c40f92cb7b0653815c0b1f284e6053d814d80a720a770276013a813ae07684783a3bb90a14175957c7832bc0d30590017db9351c862416a7435301b180d9806de02fd2178473eed9020338219c50fa08caa032b02cdc2e008d1f067b037291b968d4706a501be01ab606fc274d017290bac0bbb02ee02fc816fccbdf42510191181f80604027703c6d0a000a2e04f321e5112be0521045bbc2b83e0a58ca5fec2c580b20092f046f211b90f82ca701f5d42de458b15d380fa0b02742f0963c109d051fb0ed107c1456d147ec0ffc0768428506bc50b200caf07d7224bc198c0d0e034c0153008a2855842b2222380d008bf34655018500d18160608008b6a43ff03ff81ffe5828420481268126c0937024e037fc0e020720039101d200e920e9703a723a9c1d568eae075781d691d6e075c0403816e4194e05702c460bedc862458b06c598a4d5203762ca09d8074244338e9aac4e05aa42cfa0e8a4743a802017f484ec03a121428098286704339232a8195e0ccf067705c88b12485e62e7505e1080d81d0909d0050a0260a19c119540cee02fe213a813ae0e8a63622222c148e26ea162c574e074fb61f592700e9a456d1620d09cd6196142c587f4274147ec3a15610021ba1d0a1d348ada04330316db0cc84e604e703a292d528ddf437821bc91a8e0d4a06a7835980da806f806ad836b80df80dce055d57f2ac30a13b013ae074242852480944902858b0800742449782fe91bbe86f046a3835280dd00dae06efa1bc91a8e0d4f036a037381574059005b5a1d45166e2d2c02a602d990b9485a2100725f110a18088e17ca8e8a87ff813050bcc06704338a19c919cc8ce7465501958195e0659065b0333c0d3c0cff069d0341c2e4415f50625a6bb50ab28c0b0a910b6a462d21ff81ffc0fff2beea2de80be205f205f3017d018d40e2f038c81ce41cec075807a581ee00fc007ec47ed82db81f9e8f9765bd8329c0ae00a162bf7a1398139c04e80785a3b59a3f616a946efa1bc10de4c31246a3835281a9e574e06b301b500df00d5b06d701bf01b9c0aba062db5bd818f6aebb5a7f57ed458f8f87abf28bedc862405fa42f08406c1daccbdb85bd574e07d3224bebf0c17842ac43e1d2fc00590122c87d985b5231690ffc0ffe07ff95e410b7c05fe05ff02ffc18ce071c071d839ec1cfc0eba03d503de81f9407ee05b782dd80fe087ea47cdb2dec194e05702bca02858af6284ec02750275c1db48f0f477b224bcaf6a8b1f1f170f8b420021798977f2aaeaf36040057db8ab6dac800f8b42f083b69125e0b1f0312234d91a748d3b465501964196c06540673033382ac2cc54130f0b1625d12c09d0bc22447031226b787c5c139809d00eda68fdb027846fa31690ffc0ffe07ff95b5d0a2005110289028981c1e07090394839580e94079803cc83ce90f420f4647a503d390f52047204738317c0c640ca702b815b60ae72574d2bb721399813d5da455b68b162ba715d243cf413b009d409d72ba403b191df687714baca32bc0cec0678034b01a60207a887b2bab0e7dd0ce08caaadb907fe07ff82f1817940bf202fb026ed0980269a162d302e0a08050a18f0213b07635142d080084ec02750275c1d8c8efb43b8a22382eb28caf033b019e00d2c09ba5210903d82f095b681e6ed6f1660581e7915b45730427651fb85b5a3b1909d0050a0d78a32bc198c56f502fe2377d0de086f246a3835281a9e0d66036a01ba00df00d5b06d701bf01b9c0aba2b89a17480ac0843c0497845285b522dad18b685ca42eb15bd818f6ae07079fa15305a6c055843402341d19540cb6032a033781a3e0ce705bf2261d130cafbb17d706cac12d68c4b4533959c859dc419827503bed111c092f08a32fb72189159001d8c84e80285017f109d409d7077da1dc573eec6ca4338232bc19540676033c01a58207a887b0803212c23a842c7c79bd2db544cc219879bc100116d487fe07ff03ffcac7c854002a0815081c2c070c03960396c0e98079a03d723d9c1ed68f6f03dd21ef00808080b02dc02ddc194e05702b3e22c5852980f5a449782858ad5c2fb34273013b013ae076447732179ab3b41784155e86804340a34191a0e8caa032b01964196c069e0337019981a740ce70afa8237908dc8c4b430215a540ec884e804c3b59dab22411c118b6901b437421ba91a8e06a606ad01b581b940df7035a036a81be628682597031ed166e059005b321ec5169e08c704832241c8034bedc5298564003b2213a00a155992155e868043412341d93188caa0657832d8199e0cde067701a78198c067e067385c882bea48722ac3092f07ad22c7c0bcc0aaf434021a050d048d064683b263119540656065781964196c0ccf066f033b80d3c066e0663019f80ccc0d3a0673857d411bc956144c3a312d90e409df12950b6742da22d2eaf8c13b02036a842080088df43ff03ff81ffe55fd44530229c08a80dfe039081ca81cb407304735839bd0e74073c439f0329c0ae0562744330e5eab0a213a00a145609072f2179811b68b6a433221999199ca404465501964196c0d1f034f033981a77558e1c8e84ec04978285808d8866446550347c0d3c15f52b0422c7c72f55805abfc8e5e4b0982b68876205901ccf2fb7080d8a24938c52c6439953edcabf28b16050b55a5850b55f482382316d165c0b2f0b6155a56ad3157aeaf6c2cec0b3c047065e78c5b83ff02c7c7c54fff916d68c5b47ff8329cab7e8c77031e01c681cee05c005c381f310ae055c16ae8017f109cc0a7b02760275c1dae8ef36ae629ca417bccbef1f4f0ddf43792351c1a9f4b2613ae04ea0779a5d0c3c3411c11bbe86f26857a351c1a9e0b4b2c8f05fa58121623aadea2c7c3e1556ed163e397eab728b1f0e1d55b7458f879caadaa2c7c7adc3ffcab640b1f1eff05702ad7225fcab5740da976a84e82ad522c7c3e350c48163f569e0b493afa601617f2163e386e080088df43ff03ff81ffe55614435810d810dc06fe038001c201c2e0e1e438a01c590e300e36471d0201896f60ca702b80386daae20e064276024bc16d48fff2ab9b2d1d15b4089f4330a1989198c8caa032b032bc1a3e069e067f81a080d3816130afa8b8f01896a0490ab32fb7080da93585b5213a00bcc092f0ae521985198cc5e44655032bc1a3e069e033901a702bea4cdd130d07fe07ff03ffc9f6e52572a9a81fa00fd28fd6071701ce00eac0f4703db01f781f2c87d24200a3ff81f0cd4c942730273c09d00532053301de10ed4c20e207c103c881f241f7282b21be11be6c08f06a381a98105486bc0375012982036133218b687fe07ff953a519340a6f053b029e80a7c0ca7064f819440fe20e37073d03ad81e9e0f7607e303f681f3487d4463da1be11be48df3437d2351c1a9406a606a781af01b1e0dba037701b101b2e0d4b036301ba80d820f8a6a6ca2b68139c09cf0274014c81e1c877a43b6353b0a9de85e129b782dad0ffc542202372237989a20f2e4230951ec08b04c50425b0bd0d1e3c898fa8ad07fe28721508879741ff80b2054d21f6d07fe07ff9501c0fe20e37073d03ad81e9e0f7607e303f681f3487d46a6b81db109d007fe2a648f8a83ff153350b200fb647c522b68a992853205331471a1d8c1ff81f14d4c9427354c88ebc52ce849781ff815b43dec44e70273c14cc0f0e43bd352d11436050c078f23cb9a8241613226894dbc08dcd47b11bd08df43ff1514ca924549d4b09a347d0d22d4120655032bc1e5c86640334811b911bcd49f078f2e4dc08b4546e08f1094b051bd3bb83ff11344a6de046e446f351ec08b00f1e44a5828dca77752160ffc05e1226894dbc08dc88de423081160a8f60f1e44a5828dca8fa0f2e6a11236e91b7c8d4703548362c0d945176096c0a4ba8c908df47ff8e4dc08b4546e023c2333d5b6c8caa0607833f80d0005480ab3040047ff8111808c4040a432a232a819740661043f089f85b5a252c146e2f9046cf2367d0da08d4706a501a981b2c06c806ef0bd0d09f085dc02e88bdb85b5a316d0ffc0a6e029d0a1a11acc8d67435a235a91ad68d4706a501a981a9e06a9035e0363c1b7406ee03620365c1a9606c6037501b041bec54220797212d898a0d0e442f08263c8762536f07db211b911bc8461022c0bd0d13fe85dc061d013b917b68c7b430704f8aa090584ca6de046e446f22cdc118c0464022c126a119540680069b015651896854696c50d1f4348a349919540caf065b019900cd2065a023734f3446f43ffca6c807ca03e601f381c3e0731074f03cec1ebc0f8f69db21784300685e60b09a5bb91a3e86914693275dd09d80caa0657832d8139c09cf0299014b80cc80669032d01e051dd4d3bd023722379a6e8046129e681e49096c0a4b29e4aa1a11acc8d67435a2351c1a9406a6035e0365c1a9606c61ff621325129613ba080088df4463011924d24100108028fff025b0292c2b1a21c629dda252c094c078c60d5082a87ff92724cc0412d8149604c9453fb2d846bdc3ffc1efe8fff296722b6809cc09ce04e7813a00a640a66029701e051dd4876661d881f210b20536f02382316d1ffe537429bd2406d0dd086e943752351c1a9406a606cf037dc1bf606b406f986000a70a8a6a0527814a014960906463da1e49167406444bf9030783c64316d1ffe0a7f428f028dc18f6878c45a5019312fe40c3a0f2553775434270986b34739114d427174f8b0fff050d814300f1897f20f25066443332333919540659065b019501a3e0d06069d902f4625411c118b68570295b94b6509d85347463b818f00e340e7707d3a17f11bbe86f246a38353c1acc0dce143401f11a2568ada053310ec40fb485902857b2c8c2da42dad18b6d32a4300830180c740c76038f039fc1f5687c6696722b680a640a6621d881f71a2fc4fe9435301b78166e0afa457ba11600a8c08de42aca56b43334100508e0d32244130209c11fc08ff28fdafb3862db4c5d18f40e2b07b501f0998e0d2ce6202131180a7949c6a624d2ce44e70273c0a654c3e0e1c079c074dc3a182382316d880852e34513814501456070a074b03cd81e7cb10943b921df920368ada037421ba50dd48d4706a501a980d840d9e036b037280d880daa026c226b922968aba021e02638131615c644e322d6c110c0abe444fa1518198c957a0ab30401550834b75082204122625101b8200a2dad9a8e52b9897752cd696594b3909d00edb07650381c1d8e0769039210ede81b531ca7dac1f18a58e8ed74274512b86b30373a1c84397ca5820e07074303b1c0ed30e8a09d0070e03ce03a6c0f84431044eb813aa86542a1c1514b69e18b685e1294c218e818ec071e073f83ead0f8c9613468fa1a453aee8caa06578273c0a640664033483bdd2cfa8ddf43792351c1a9e0d6606e70a1a0939207dc42c8162a85b5a316da4ca84ec293ea2fac0e340e7707d3a17e963b88ddf4378229ac0a700d4706a50361c1b0c07c44f9922738139e07864779a271d098826baa4e02fb34715839b81ed407d143e1331c12c26c404029e075dd139e59f208e08c5b4513828ac0e140e57074b03cd81e7c879c58849d788b1c94964a4b684e802f301c381cbe079c17d9a29ee4a352ed51d8f0e820f8885e61daf0401423821ff81ffc0fff0563948e908220412021d021dc09000481070fa38b90e340e37438f14440194e523d0703a13a0a47c85e6a30f517a0e1d04ec22860aa7d04a41ff81ffc0fff290881f281f2c87cc07cd21f380e620e9e079d83d7815be0ca707ff83dfda43e9613468fa1a4519540caf0332019a42e4449c998fb0fff28bd224bc09cc09ce04e7813a00eccd21529094c2b87ff814300f24b0d798fb0401423821ff81ffc511028fb22098104e08fe047f81ce11cee0e7a473f8329c1cbed1fa28bd2139809d02fb343923415480dc17840bcc2fb34276072483ff03ff8a3c88f3607b501ed90f720f7647bd8329c1eb6d1e742761127485bb2ef21d9496370274517a83ff03ff8a3aa8e96075501d590eb20eb6475d8329ca3b0c4c71d370e8642741461874dc1ff8a24ad1b003f883d3c1f8c510c68dfa14c80ffc0f8a43ff147180b20517c1f6d1613468fa1a4519540caf0332019a68d9c1ff81f14d1bb286acfe78b09a347d0d228caa0657819900cd2172203ff127240b203eda08e08c5b46539467d165e0c7a03f083f2c11f607c268d0945e909cc04e8260d07698b1ca13b0900c11c118b6d1854513828ac0f4c0f5603ce3462ca324897f02f3131ca6b443b1d09d8518c42f08cfa1883d329e98e5330e09cc04e81884a4374763d3f88b0f4179a8bd545a1a2f2517b4273017f1a17487c642c801f7198bd31ae0f8ccc729bbf05e10b7601f191db6961342760347d0d228caa0657819900cd2172228b5142e85fd4164093921f7216d68c5b688632c6517d605c005c3944a40bf88ddf437821bc50de48d4706a501a981a9e0d4606b3035bc1b0e06d806b7036181b5c0dde03688373850d0513718f0229aca27e512b43e2217981dae850c03cb224bc61af326a139c09cf027401e191de68ed744e3a131234b4178417bcd12b44e70273c0f0c8ef3634b2263813164c354535422683e2331ca8204139809d809d7027550bd83ff03ff80fd007e947eb03d1c0fbc511142f09446109cc053e02764de787ff1415420360f8643b5213a098e538d28001416a0ffc0ffe02b702b783f4c1ff8a15050c8287fb4419194f43960ffc0ffe03f4a1f61a1d685e126390f8683ff03ff8a1d007e96875a1784a1de86ea4353037cc859284e602760275c09d450cc0ed50ffe080d81da909d1379e80d0c0000274505f83ff142e8a1a650e01f6d04b626282ffb178fc13ba0ffc0f8a686aa584d1a3e86914655032bc0cc806690b9149c983ff131c87c550e6509d005fa42f0817f113ae04ea2690331c80ee8c9490f0107fe07ff03f690fd08ca7285d017f197c004e602760275c0f0c8ed764a48ef382382377d0de4d0af46a38353c169c0d6606e70241950d059121bbe86f246a38353c1acc0dce14340b6783ff03ff815fe504e427302738139e04e8284e23f690fd08ca799350c5b43ff03ff8a0be07e943b623c390ef485a4271e0100508e08b6b67f4b351c8c502fb70353139f41a9606b006bd81b780dc205ca6835a17440ba40b3726a2a16c115fc8ac64294037291b9e8489041d0118129b88d470354820a91436049806b3035bc0db006d284c90b3702a4816c11b948dcb46a3835281acc0d7e036c036189d1939ae1ffc503603b53415420360bf746efa351c0df03907859306e843752351c0d4c0ddf06f98e41c2fe41ff81ffc504842d201fa0a0701fa60ffc0ffe281ea3f690fd08ca7281fa17849f6a1f120bf4b02498e70ffe27f2a25fca06ad0362034217867dc4329e1ccc100116d68c5b43ff03ff80fd2ce3d17db824bc9fd286a6036f01b841f14cfe74b09a17880bc80d1f434821a451a4c8caa032b032bc196c0664034c834d80d340669069f8196811bc846e4afa8116008c24fcc0b80237291a8e06f827f682cdc9ff605ca42a8016250c220c37061d8311d18f68f2e431f011908352182611be8c5b43ff0152415fc860403070307c188e8c7b478f2322808b413ce0c2d0400446fa22d808b8c1a20d682868965107fe27da8f8a83ff13f289f9e1db211be87fe07ff03ffc1a3e86914655032bc0cc206640687819a415b617220228a114911bc846e4242394c83ff03e290bcd3ed62662a1a214f617f29f8485e120342329c8732aadb42f3029ee5f153ee5194e4399618912f809f6a0780509892f003ba43ff89f6a3e1a085c4b793dd10b6b43ff03ff81ffe4cd6271a01fc41c6e0e7a075b03d3c1eec0fc607ed01fa51f348fb643ea215b80b480590271e9351c8c502fb727a101db199d64f9367ca82f7d16fe17c20ddca89897df0b6b462da1ff8166e05b046e52372d1a8e0d4a06a3035980db00ddb037c036ec0df84f6102e5217580aa04f6e03bd33dc018f6851e032221810183c0f1e613a0be78130e89864625a5894dd143228186ed1760ffc494922bf315e933380f0e43088dc400bc0898744bb065b968b43cba0802847043ff015249e96077a64a485d652ea04686065785c881e3c8660060f82bf9117c08bf0483220a90918042292d50401423822b19088004410415224190aa2044815af08df42382316d0ffc092f059b816c188640dca46e5a1b991b9e8d4706a501a980d520d460357035981ade0d7e06c5836580db00dbf037c0356c1abe0d6e035c836180d900dbb06ed035ec0da428682759a14d80a720a7704eb013a40ef48f0e675f13bf10a920ac66720a18100c1c0c1f16db031ed1e3c84ee277f011b911bc845a023c21230118c090647972425818741402199cc1059df30b6b42e521542774431690cc88ccb4667232a8195e0cb60667833b80d3c0cc6033f034ec2bea063646252323cb00410010802847043ff02b5d110c4ed4424601240089015414a9e8162510548caf0237230ec10560cae16418f2e8200a11c118b6889a048322259568e04220215012e8240e138302c4a265911bc8c3b061b812b908b009de063da30784f74100508e08b6b444d13a680b9485dc02a80162515ae8490867f047045b5b3a4d9d4405ca42a4817449d348ac6457f2110008824d454230224190a520a1b31f7047045b5a17700aa00bbb02c4a2b5d0920507e08028b6b42a481744158c8afe441d468285b5b39ed9cfa05ca42a493a309cd7394a14d64e870267054890894272a0802847044a702b19704204400483220a90894096e1397096f0895152283ff026781e1cce5f6735a29ac0a7004014238226b909b0883b0220820a9120c84692a59040145b5b39840b94854904a702b19099284cc420d152d8238339605b5c11c116d687fe03bd339449ca405ca42a80493d177c1522456ba12402c4c1526725c10010ffc0a1b028603c79870a3cba08028b6b444d02b199c8285d40264a13310850041a0869040145d5a2bf910771a0a18b68a7e064f8194418f686f846a383728166e16c616d68c5b47ff03ffc9bec8a6f053b029e80a7c0c9e0653819400fd00fd6071701ce00eac0f4703db01f781f2c87d26034231ed15bc06f846f9237cd0df48df646a3835280d4c0d4f035481b081b1e06c406a581ba80d820d6b080d81da96e9239064c0422e980ba2427504c3219c119ccc2740655019640f1c8ccf0333013e12e44045811bd0ffe07ff9377c0fd00fd6071701ce00eac0f4703ef03e590fa48ade26f3a13b2665c3ff80ed4cde044eb813a80ef0c9491e1518158593047045b5a316d1ffe089a26dc22cb8165e0598071583aa81ed407e107e5823dc0f948faf43e8a15c00b2005b046e52372d1b9c8d4706a50353c0db006e806ad836b80de41a1702e522af90ac28a9602e9059f422142dad18b68fff26c8a18040c040c0603e721f711f56857002d2016409b368666459b819640b608d0606e52372d1a8e0d4a06df836ec0b0c8af7454b81518557c24bc08dc88de423081160166e0b0f457d236fd1a8e36ea0802847045b5a3ffc99ae4d6944130209c115604560457823f80e628e77073321cd10e48857002d2135b48a168b3702c8016c11b948dcb46a3835281b7e06e806dd82c39161e8afa42ef017442e54275c09d40e4b64a48e4ea63ea15c09ac08ed7664d2275c09d40ef364a48786a6a5b35610f408f3e6625816900b2010e222974d55269d935326a55353514f609d7027512ef11dce8eff4497ca56a2522fb3a69dc604a5d74bb5838883e7d0b210b7a0dac95f485b70c5b459b816400b608dca46e5a351c1a9406f8037e43b9853d814d814ee09d70275133699a644d2f65df0e07874321d1192923a2e963216a765daa5c010d4c0dca46e5a1b301a8e0d4a037c01bf099d64d204497cd1e8783325243bb4169008008b6a6684b25242eb28caf069f857d49a1e098744c3212840944178f373d0ce6613a019641df48d3a207e4cf9876f2be3c08dc8461267b826190ce08ce6613a032a80cb20edf434f034e881f815f50aada18446254100118b6895e02580257c081487705c9b828191dbe8c3a207e0c7b85b521951195c865a4655032bc196c0670069b034fc1a4c09864afa8312918968bb717d70b7e876723bad92921e0a09d932de16d48ada0ebb871e84e4a055945bf2f0c1173c065461658cae87ff03ffc0fd00e2e039c01d581e8e07b698750470462da3ffc996e8b2f075503da80fc208fb03e521f450ae0548a0802847047ff9329d104c0827047f01cc51cee0e66439a215c0893a05a4059b930fd813c100516d6cc7d42b81326899268a8702a202a280f6487b042d202cde232c316d0c78071a03ed23e9d0bf885a489a50470624e9322d1d2c08fa03d023cf90b48548a08028b6b5813b12ed17ae05e90208838990e2285ca42d202cdc0dd095570b610fff03e60387c1d3c0f3b07af01f211f1e8590056f98fa8fb806f2a62f0f52e635c3ffc0fc207ca42b8131198ee41001125e499824d1930f908dc88de46550231c11940680069b126cc20541951195c865a4655032bc196c0d36069f834982beb2ca608dc88de4212020b8205412d80990899744a591d32185d2f10763c1ba1166e0d47036b43bd82382316d8976c49d059702cbc1d54445d0b61046e446f2231c119526a20fbc0f966164b01a12bc4406e08e08a7f4527824190b3c044109e685b483c321e591497305608028fff260d01f281dd4878147c7a1e4931f49a070525812d82bac150c4894012986932272e08e08c5b625da2cbc880e1f4616d68c5b45f5817f10f0c879646efa12d81a8e0d87138f0ac796334bb5156dabedc31941dba08009b7945e582f1c1a3e86904348a34993aef2e7215b4088e97f509d785bd46ca5cfba32bc0ce08cc60687032a808a08aca443d82a6c803411c10ddccbe91bbd047046f5a37b91a8e06a606b301b9816ce85b445a7165a87c58c01c7c7413a82fe4316d18f685a62ab70a772db909d70779213a896003c2e96fc3e1e0ce086724655032bce3ac2cec9d1425985bf42c5d65ec24192cc32c8a0b688dca46e5a351c1a9406d406d7300f83b9224fc4d74275c09d4077264a4877e84eb85fc9392a48d8705325243834100516d68a8702a202a281c344b880f610724076d83b281d8e0e0703b4439984af89868765a1db90e480edb076503b1c1c0e0e8603b403b6897164b19876f05fe071d839f81d740f7a258c8faa865501958195e0cb60330833a819f60d2a0677834bc0cb51db60b480b674aab255390c325ed60c425b7215b41c7a0ebbad4e862da5c011b948dcb46a3835280db006f806d712d60861c2c5844724b191f4d042e249b8817096ce33e025b507cb496d8a53765b72329c4f464b4696db07fe96c704ec96d70fff2f9d0570529708661c370c7b43250c5782f0894dd0ffc4b6004330f8a83020afe835306d087ff8329c0bd20bd705ed12d650ae05f3a4f752d5e16762afa4f461f2d25a9a219838743ffc2f9ccb4f44330e9b85b5a172967c04b4617dba2c5810cc0e1b968b4b190e2108660f390400443303e2c0f82079c07c72bedd0860085e050b010290ca88cae432d232a8195e0cb6069b034fc1a4c05900afa92ca43e042cec8832864451218abaa58c87d6a58d8c4a823821ad00dcc05b445b3a16791db431ed1acc8b4a2ab107fe06530329c3f946328b6e42da98be84072928884e60276013a813ae0b6a462d294dc95fa8b7a05bd817c817cc05f4031a031a81c5e0739076b23e1d0a120ef24785b2c010bcc88da8d94c6f90657c70c820022da995ca8936049b837fc0e400748075301d091d3485090260ae6e009828ce6432c8199808dc8b2603af217988d8888c7921908df462d32aed0a22051205130383c0e52079803d40317c1d8c8f3743b8a3bed0a122ccd0497811b9959496300dbca5a8d1eae84a102c90965079fc10018d94b9f74657819c10cec0678034b032a8207a8654043d810290888042413750b6a462d32a310b7c0bfe05ff831980e380e7b05b782dd81db48f0f47c5a3bd9125f2aa68d94c7780c490509254d811b911bccaa302c80fb784638232893508b26065503f991a6c05e60c49040043322332919968caa032b032bc0ca80ccf0677034b819d60d2b0663019fa3b6c100111beca8042040229c1c8e8e5e472521c99125e0509122788de846fb295d1c4e0f660473011d00ed08f07477721f05125e05091666811b911bcad1b420022da911944a5b443d820bc09420b2603f325b9c2e7eb9f74bc1032bc0ce08ce7433b032a8196c0d1f0683c7ae92ca0401936f217012ebd4a519485494924eb9294992d1287e92d21f020800880e07032386d0e088e0b4497814242b9486614663232a8195e0d1f03393586846fa24bc944e0774476f23afd1dcc050902c801dd9599a046e446f2231c11940b2624d421df1195405e60340034d8933049b31c46094d5121411e215cc497c64f99275c5a5e850924a488fb96b18244f023722379941c9b7945e38347d0d208691469325e3d195406560657832d80942e05a08008b6a47ff91b2973ee8caf0338219c519ce8cc6033b019e00cfc0696034c032a80cac0cb6032a033fc1a0e49f542db0e8080a911a126c2046629351040045b5215040a84080b05bb81d911eb48509059301ef90bcc0aaf434021a091a0ec98c4655032bc196c0ccf066f033b80d3c0cc6033f0339c2beb252a93aa23ef1d97498a059301db9142c49c74b09a347d0d228caa0657819900cd2046e60d208de820022da9933049a3023722379118e08ca24d4232a80d000d3624d985e3c08148b7e4657232bc1a7e15f58be90400446fa20bc08b20aaf423c2160019ac8c4a465b01a80afac100111be865406678e59c20542da90cc88cce4d32a32a8196c064e068f81a781a7645f416fd0b6a42db015380c28498c0557a8079199c9a65465b019381a76312a0d00b20d1a0d0400446fa14246b18244f023722379118e08ca20d2011e136f204590bd639f783c021d811dfc05090593016400f128f0642f305d658b908caf030a019804808046e446382328111e55060b243e3a08008b6a64ab125610a12244f1ac60d6b908dc88de42db02f1c08b846af5c8721188bd643b3d0b241dba142c44d14b09a347d5f645e3e08e086f846fb2351c0d520dca06b5a23fa43909868ba8084c52e44c18a0a1405e6601d4936649d0cfac67d42899249d923e051340768914b04320e854937247e2219874d421987c3c100116d4c906449b024dc09380748075303ab81d6e492448d40437417f48b37221da2d380b4d140e0e8484e8074d22c9818b4875e4285017982ac286704338a339919540656032c81a7819d60d3a0afa8312d1894c90c46131242c31b416403a8c316918fe064004d3118b0743d23c109d048fe03b403b181dac0e47070348a588d4123d8080088df647c122ae44f410019160237e16d48c5a42de02de80c68073991cd0b6a462d32274916885bc05bd018d00e720ed648d404374164c0fde423822dad18b68bfa54490579c2bac0ddf437821bc50de48d4706a501a981a9e0d5606b301b380da806e806ed81bd00df00d6e035c836b80df806ac0368824bc15cc0b3702c8110ed0fb285a205a7016985c2a0906463da3cad147c064443070143056ba172a080088df6456922a1081008ea0475c85f82002237d101c047604774865a44f01da01d8c489f2285b22788c2a8eda23020ecb83b224376285c100116d4897f2435a15040a840e16039601e601ecc0f6e07bb8202c16ee47d303df214288a168f5a42f082abd0d00868246832341d19540caf032c832d8199e0cde067701a78198c067e069d0339c2e4415f50ab0a312990e4462c1dcd486d04b5a5801148e04dc2a830c2704f9c581846fb218c90ba84760477038bc0e3846801c3708df4475023ac0e720e7b23400e5ea42ba1784164c450b47ef217987c3d1d2c8fa647d263f9121440a1321120bf88ddf43782351c1a940d66037c035b80d720d86037e0a1a08e4b1cce08008b6a462d3142d22344825241422ff817fe060007f323e2d1dec8fb74312234d91a748caa032c819500d180ce604c3a26190942040a454f01090583d203d1e6e892f90330c5b42d21131420108d4706b301be050d00c7b6392814a045af1b8616d68b3702c811b851e7e85dc05dd918b4225447e01e3f0400446fa1ff81ffc0fff234001dd11f1c97594ba8032bc2e440cc6033f01a201a7e0adb0afa8114908a2843e043d811e1110e091b0205214d10ca884d16b350b6b47e381f990a140b3702c811b858a16c62c03e0a3eb90bb80bbb088d024bc2254462d03ca2292c618c89cb4267211241afe86c046a501a980d640d9703630235971dcdf56285c100111be8b6a459b91e991f8e08e6023a01f991e0e850a02c80be3c0f82c62c07d723bb9125e17594bc10e7dd08dc88de4657819c119ce88ca033b032a8196c1006468f8341c10f604a1041782abd0a9c058005bf21891189485ce052f09aa828491e8d8c5510f2080088df45b5231690ffc4786428881448144c07a80473818c80ee28efb5cfbb1db18d94867042db01288195e0caa033b01a600ca804d245f9021ec480af0ae08008b6a462d31d3d17fc0bff05b782dd81fcc8f0f477b21891488e46ca469b232bc19540cc60334819d80cf0067e034b01a600ca83a026c7508df462d21ff81ffe474f428881448144c0472062f81dc51df6c6ca5cfba32bc0ce08676033c01a58195405f6032a0347c09a889a6443d86cac200c84441375468003c02c0207c7449805b5c2da918b485bc02f902f980be806340635016e80a12472042fe2377d0de08d4706a5035980df00d6e035c836180df82868059b811c116d68c5b621da2d380b4c0906463dae08514760441032221750243acb2e16760b5a221aa1128149f1c7e8e263bca08028b6b46b7835d81b0e06d80aada24a922548ad7421602ef9c84488d98dfa470c465791b281e168b378e1746cc11bf46e1621e216880b4807d94573024bc5c2a0f2b4525840241afc0d87026730c6824601258886a46f663652291c111687da1f0ec43c42d1016900fb28ae60463811b95c2a06644333232a80cb20cde034481a3019cc057104c321609153c25ae887885a602d702dad18b685fc46efa1bc10de48d4706a50353c1acc06e8037c036ec0df80dce02e5231ed8d0eab920cd21c218d8f04004657019c9700c237d0cd206762dcd0400446fa2da9126c0937024e037fc0e400748075303a1d098486704338a32a80cac0ccf0675811e1087c051909a508df462d21ff81ffe358c1cfba5c8808f086704338a19c90a320caa032b032bc0ca8069e066b833ac1a56067e0b080f09d0a688c7e0bed040142382e084135e89ae42200241914d4082a45a70112016cc892a42af010b02b4c890c9d14128084e8261e155e884a08150470444d43158200a11c18c08460d2310a25fc09d0086723352104410d6043a043b837f81c7ec50b4c6521ba51a9406d9228aa169082a518698c520ebe071f01d0022340509232a42de82002e7dd111606704339232a8195e06540677034b8198c067e1b080e74844f42dad125e462c03be216401f74c43d45a7016980b5c44a022ee02f790bac0bbb1c460402411be8470462da35181acc0d7e037c02419099c0c7b4483828f808f085fc446381bc108dc8d4a0d00835b81b5c34970f133b503dd705fc626922d3a2db518142fe4361d0d888d4706a5037281ace28682e01461b4435837f81c7e8e0745ed450ba30a82fe986248b26071f01d02285d18480edc8e866fab0b6b45ed017a417ae0ebe899105e105fd318248c0f142e10d646051c7d0dfe03a022c9a1894188489ae85a205a7016900b4c45102291912808bea85e102f3113591c8e0e062be708668be10c5a46252312d184d0e928b4e45de470321c4909d0050a22f3917208b6c1c120c2845e4049795ca8330a331919540caf034f01a70ccf5142d899f160e08e08b6b462da17480ba205fc46efa1bc186248d4706a502d681acc06f806d701bf0158c8906463da12283224100111be8c5a62bf25cb58af48c260657865b80cec0d3f04c3a18d96e20851a063f810d810de135208e085fc46efa1bc186248d4706a5016b816b40d6606b7036b8120c8441051d93cd82002237d08e0845404550391d1cce84e80285116310c280c260cb70261d127e458e0725217f11bbe86f046a3835281acc0d861c108906a2bd224be2c2c2c190d188d1a4655019581a6c0d3e333d457e62be046e862db15e0c0b431690cfc0d3f2b55199c1393972d833225852041c667032b05cb6080288df423822dad0c7c0b3b02fe2377d0de086f261892351c1a940d4f02d7035181acc0d7e06c381ba01adc0dae037e03738120ca24304838ca500c8893a20415218100b9493cd4211017581776043c022081338692e200822a0214282b2cb6f7065785c8808f08cc6069f822792bea088b0625a667076f4237d18b48ecf43b0314bd0a6005312246811e11116089e4330a331919540caf034f01a722434237d18b4adb60b91011e11116089e4330abe0519540c26034f06368200a11c118b6886b021d021dc1bfc450b628aa35281b5c0df2063da2cee1dec2dad1b4e06d9166a22ee82b55142910d60dfe2285a17a62664a5397d9c2198898e11a82281a406d0dd0c40a5f6f047045b5a316d17f495db0aeb0a2481bbe86f04378a1bc986248d4706a501a981a9e0b5a06ab035981afc06ce036a01ba01bb606f4037c0356c1adc06b906c30366c1b5c06fc035601b44120c8c7b451f018f80c88860e02e521758577eae3a89a8b6561c8e0e06604f44ca455bc43d859bc43b84978285a233c2dad170c0b8b17bd0401420890bea2623102082a443702e541c000e4312ee167710f218b6c4bd02fe2377d88768d47059d954f862da31ba25cc25fc893b0e6685bc85fc46efa1bc988768d4706a7816781acc06d806e7112a90ad0b17d0585155b8238235981b4c06d80483261e18db42dad0b840b8a05ef237790d4c06f10bf9040145b5a13b08808c46145438151015140a8b070d01cb81e6c0f6a04978bde50bc3121618b48ccf466b232a8196c0d360350058ac3114237d08e08c5b450b02cdc0b20446543d922d380b4c446346a3835980df00906463da241c0c7c1a65055f211b911bc8daf4463811600d4c0478436f0b6d90c0815fa0800c3d411bf446246a381b5855f41b602b4411c118b6c45b4597c407880da60106e54100516d6c4102215a24e81276093e072303a581034081f05c5910f5169c05a402d301d49125e0a16186b83a3d0a18444146a381ac411ad110211350e221b2c06f4030f0502859b817f11bbe86f246a38353c1acc0dce8859047042cf043084834355d0d588d470353035980dcc286816cd0470620d2395c11f4152242d7016900f40c41e18f025719203698041b3d0504028601e41125ec35e21babde60802889a02b0a2af9083c0af203222147862d8110a080284704208812005ef285e9217d0d47036b10cd880486d8823823aa811f6548a08e08c5b61f810f7d165c0b2f0715839b80fa28ada21fc016407d7c801914cc0a5f21d8a178463b08bfb429e10ee82382316d144e0a2b03850395c1d2c0f36079f22b680b2007a050032299814be310942f0c3b197bca178487ac87b056d622b6814cc0a5f21d8adb7a1e210f1486ed0b50823e046e446f21170116c040a44250118808f08ccf56db232a815d60680155f3dec0ea10a66052f843750ea08ada21d8816403a94100508e08439043b8561863da147832243b3915b443a345330297c5a5e8b6a462d215300ab0ad3603402312918968caa030a030981a3e069e80d50c0a0c6d272546610ecb42764310876723b2d15b430274273071e83aeeb50e5f6e431221c7a1be11bec8d470354837281ad628682c5542db2189817e90bc2437a4743213b02fe4355c0d78043409910a2e02908ffb52bea869e469fa32a8195e066406570e4dce33c406c1d9685fc453d814d80a720a7702750275c2d4e8760475fa1a980d6006c6036481b300dbc0a16059b816d11b948dcb46a3835280db00d5b037e10c5116d68c5b456390ca50bac0bbb02ee02ee8125e0b1f21a5a16900b4c0ecf463dac35c81f8430b0ec5155b456ba604d81f808860302013b80ec28500051701d890a430cfa0854225a080087fe16db05c887fda95f5464d81a791a7c8d3f465501958195e06610677834bc195c089e45f9021ec2c3e26fe16d685ca42e881748863e0ac64200a11c115fc848961590401423822dad11340ba602e88174809f08ac6441d012242214f7b0767413982fe4377d51304066166e0f5b21850c09d21ba3b2e09dc140212fe04e8216f21640604e85fc4200a11c116d6889a06efa1bc10de286f246a3835280d4c0d4f06a3035580d5c0d6606bf0361c0da80dc706d701ab01b9c2868055d02d99157cad2c16c1016b10a9418084493812481054886a05dd82ee842dd0b712184a1a2203217f20dac8dae46a3835281acc0dcb14341012832a232b90cb48caa0657832d81a6c0d3f069341188655032be10043ff81f9e07ea038b039bc1d560f4607b581ed81f763d4e07eba7ba0142c3ffe212e901a10bc2426c03b530ab516d48ffe056f0fda91f0c87d242db248d85b52dd24722085b613452430816d68ffe1392860210fa48ba602e8811c118b68ffe02fe2377d0de08d4706a5035181afc0d8706c301bf08510852005350cb9c120c85a01c10819100ef08c7b5fee33ec862da3ff884ea098643382339984e80caa032c81e390d3c0d3a207e057d418f68c4a4308818507c6c556e1ffd01220ce08ce64655019641a3e069e069d057d5ff0c3ff8203686e847c32f7b01a8e07d246efbcce8200a11c114fe851c04832112016ac44ce0802847047ff02738139e04e80299029981e14877843b523e19841c3fcf6079103e081f205e1080db07dc0dd086e94375237591a8e0d4a03530353c0d5406b6035e036780dac0ddf03620365c1b540d8e02fe215b015bc0aba210ba12981316094b041521e3909dc42242113229a8149e090642d010a284e3a26ac53fc10051ffc0a6e210b2272d0a8c042a02aca27fc1a0c8f2a432c81999a19507fc264411c1131609cb44e3a247809ac090642d0056287ff0143014360f2a43c72d0c90cc88cce4655032d81a3e069e069d8584dff0c34d8cabc10051ffc09ce04e783c290ef0896e2036082a8200a11c11ffc0f86458f90708834284610427811b910548664433323339106e041a065501964196c4147032a0347c0d3c0d06069d8ff3d2bea101b4625a31290dd086e94375237590c0840bd149d1020c1a8e0d4a03530353c0fa4878e43ec2363c1bf60df306c71043c13de8906423509de8200210051ffc05e10b09b01a17f9e8d1f46932273c720e8caa065b01de10df08664032d0351c0d7841a8441b8252c1054878e42110e4dc20541005828e84c94220152d846fa9651118ee59e08028470462da3ff88274082a441b81068083841471fe7a406d0bd20bd7026301ba10dd286ea46eb2351c1a9406a606a781b081b3c0dba03710377c1bcc06c406cb8369c0db20dfb06f9836380db8416103ec22c9c0ae40aaa186b815f115f68f2a42d002cfc120c8c7b4308214a4829009ff57a1a1de113ce064a04e7829fd7bd8091e03e93040856bc11c118b68ffe20a4a273c14cc07785c109052009b2890643c7213b814d4051e04ff831ed1e5485aa03262d0c90c220cce48cf8c4a87ff4110851b84d987ff029d8720e86f846f9a351c0d4c06c203750406c80d089cf026c87788200a3ff80850084e2094a29bc720e8df246f9a35280d4c06c403750406c80d089ce04e58f0a9fe7a406d131e06e84374a351c1a9406c206ef81b1208bc1991199c8caa065b0347c0d3c0d3b0afaae3c823823ff8820609065c1081de1139e3dec799f0c5b428e027ad09f089de460f031ed18740a4e02d4064c865b01938d39c17f11ffc0ade03e92f7b1139c11291e150b3f060f028e8322411620754352d0d5086a60354837cc1baf03b20d688d6b435301aa40dd40df6080d8e41dfe7c100508e08ffe205e220d81f0c882a458f8213c11bc866443332333919540659065b019501a3e069e0683034ec2c2615f506252312d0c22293a204181e390fb088be0483302f40fa48ade2040236fd0dc08d4706a50377c0dd20df2080d8e41c5fd5024c5b54100508e08b6a47ff03e19163e407c046f220a90cc886664667232a80cb20cb6032a0347c0d3c0d06069d8584c2bea0c4a4625a18445274078e445f02419810607d842349023c720e3fcf480da1ba51a9406e0204001f4915b405585e1802ed85bf43ff80df08df346a381a980d7806ea080d901a1132e89ce04b70f0a85b5269950c2901a60aa205a902c4a2bbc2c543ff8163e08de43322333919540cb6068f81a781a7616130afa831291896a93a045f878e822001528210c18d918142dfa80001ee8049783ff880308a7a05358facc1ffc402507c322c7c1ffc403603b52dd24720ca72503e922fe91bbe86f05f4ea351c1a940d4606b3035f81b0e0d8620228558512bc04b11f298f0a87ff019c119cc8caa032c8347c0d3c0d3a0afa8312d18948c2a149d03ca9142e1e3a18b48ffe050d814300f1c8f2a5ffe2d0c914b60a4603322333919540cb6034f034ec36ac18da1ffc268a42f30584d0ed48d1f450d814301954078e479521990163ed0ca7f9e8c9a1c83a1be11a8e0ddf2007a2fdd1ffcff7e16d48ffe1fff02fdd0ad80ade07c321f493aee1c7a0d6f09c940ab28c4b45cf0b7e829f029ddfe7c3ff8163e3e1a18b4b43243322332d199c8caa0657832d80d3c067e069d857d468b40534428c06369ff405348200a265d66ea325e13ff0cfb433f232a8195e0d1f034f01a701896a93a18950ade07c3275e03e94e7dd2eb297500338232bc2e440caa0663019d80cfc0696069f8347dfd0c100111be8b6a47ff0fe5d09cc04ec02750275c0ed48f0a43bc2142808642131539485d652ea005e6065785c8873ee8cc6033b019e00cfc0696034c034fc0ce095f50655019501a3e3fa142db012886c20040a443d8227911160478428c814d1136e134a16d48c5a5d0102df97efc84b1052b0146878568bee0c6d0b6b47ff0f7ac7d620f0a5f7ca2dfc172c3f6903b5214287d5686f046a5037687ed40f8647ff0219c125e0b1f18310e4190ef08549726b04005cfba5d652ea00670465785c8819540cc6033b019f80d2c0d3f1d01019502bea040a429a21110148eb5da1ffcfaa216d48ffe1eff03e1910cc3f5442b602b780fa49d7705bf22a6878ba97224334219a90cac06590343034285292fbfe080288df42382316d1ffc15e705fdab2947c1e0ddf43782351c1a940d6606bb035f81b160d96036c0356c1b0c0dae06ed01bf0133c092f050b02c7c7bd807d25f86afc70099284280415225f91056041c020d02ead5b160ac6430201de10c842db60f700a2290910090642460307c5984047843c72116846f4100518b68ffe0254812a01314082a42770213c744609ff063da3ca961ae3e3664d30401462da3ff8132e84cc4254820a909703a230795231ed61ae07d842d4146187ff015b015bc07d2444702fbcf70c3ff87d6885d61a2a0faf11f0c88661efa810051ffc15e705fda57581bbe86f04378a1bc91a8e0d4a03530353c1afc06b906c3036b80df806ac03688267868b08a6e1ef601f497d8cbecd0a862cdd41054b38059d3248540b4204ae460f06448200a12e81314082a5c0d010700834fafa080289974266212e81054883b021001298158c8b3f67bf0ffe03b5214283dd00ffe07c3217987d3a2fda406e2dae15bc3df41f0d0ffe026d0f8d40ed4850a1f013ea387ff02e5817f68ade07c321f4910ce05e67c930ffe07c32219c0bcc3e8c1e1622dad1ffc0ddf43782351c1a9406e806c3017290bac35bb42b602b780fa49d770de1a75d5e71c100508e08b6a45b5a3ff816fe0b961f2481f4915bc15e71f0782fed1bbe86f046a3835281acc0d7606bf0361c1b0c0dae06ed0f94d12bc15614338219c919540caf065f0333c1a3e0cc60b9102df97cae04ce04e52221808940449044f22419105484be421e02a58158c85a102440245944542dad70908baa058fb92c8200a11c1225409c744e5a2419099c84491c10a25584154100116d48fff056d075dc38f41bc35094a2df9195e0a9a1392a19a4155c858e0b91010603840a0150a9105a80fb1047045b5a3ff87bfe842e1f0103e19125e0a161ef601f4915bc15e7089402fe91bbe86f043792351c1a940d4f06b3035f80dd00dae03688f83916fe3d8502670f83c139489c742250241921068488048b0a7f853539098200a2dad0b9485d61a2a025bc66ea3d851a2c220a9099c0a6e3fa70d4646a38377de164f7f5384c351a7be63df846bda1a980de2f0b216d6899744b7a037856f0f7b03e94100517ec86f14353035ec132ebd4c099908663e650b6b47ff02738139e04e802990297c1e14877843b523e197b0a8ade1ed60f7487bb205ca44a71ddb8200a1ba11bae8d47035481af00d50effe085c0bf64200a11c116d68c5b47ff0377d0de086f146a3835280d4c0d4606b301b500dd00d8606d7037681af60aba02e522538163e38210264a2419085004b60527820a91e548a9602200c35c1756bd520ac5040142382316d68a8096f1e162377d0de086f146a3835280d4c0d4606b30361c0da806f806b7036b80df80d7b055d0265d0992b37504152213809c889cb426b029b80a500a4f063da24190b420562448ba2bd8322410052bac15e705fda377d0de086f246a3835281a9e0d6606c381ba01b0c0dae06ed01b447ad285d61a2a025bc132eb3750217020a968b0884e053709cb8200a11c116d68c5b47ff01729129c04cc5c1081325085c09064214012d8163e0a4f041523ca9152c0440186b82b19175684d943ec219080a7477660ca41ee87a9104a977fb040042188217c20543ff8794485e102f40632917ac0bda07c321ba10dd2876a46a38352809d006b803610363c1bbe0d7703620365c125e0ffe1e95a141014ee0a1a07952f319e7243ff879d2bd01429b013a813ae0f0a43bc2f4840a12f33616d485b602588142408008ffe1ac60e7dd0ce086714339232a80cac0caf032a0197019d60d2b0663019f87404040a421101110153e042644bd8550508c208ce0503230d83ec43ff879d685fc42b602b780fa49d77054d0f1741e148a4b02848a9ed195e0cc60e10211450ca8888606550272d0ce0d16e1ffc050979c90ffe079522828798c3ccd1e67a2da91ffc0ada0ebb86f0d16fc8caf0663019a4384084524bca81951087807784655019c0130e893f109b04d983e922b782fe43ff809d409d7078521de16b1839f573ef0b6a47ff016d812cc09864338219c50ce48caa032b032bc0ca80ccf067b833ac1a560cc6033f070800fa48ade02fe213a813ae0f0a43bc2148408008b6a5d010f0ad081485d90222027dd08cc55061ffc3c1f42820297c0a603c33427603e1978b4856c056f01f493aee1c7a1e3b0f13116d68ffe050781e39399805ca42eb0186809720ffe19c08100538ae9c1e06f5acdd41a8e0d4606ed8cc5041541005149604b60264acdd41296082a42671fd385b523ff8172c0b7e454d0f1741e148a0b050783ca90f1c84b602540306809928d7a435f235281a9e0dda06f782ead38ae8546058b0556844702fbc744211461ffc15d60af38f13917f686f046a503768141e078e425403068f80c3ff878960a0b1e55040147ff0f0d90c3404b90264acdd4132e8bfb44152377d0de2884f06a381a98141e0d9606f701e390a0484f40c550b6b42e52686037443ff80a121daa68a829fe0800855842aca2a6ce1b413a85fb410010ca80cee0b10040a82002237d2a8284784222010f8081484a113550ffe049783e1916d68ffe1dcc21398139c09cf0274014b00a5c0f0a43bc21da9143c3c011e028579c594a167d4aeb0e8f81bbe9ea946a3ba2287ff015b015bc3bfc0fa50ffe044d3bf982662a24c4cbc25b841543ff811343bde42eb025bc17ec8ddf4378a351c0d4c0ddb0356035ec132eb375021a2108866288611105da18640c34066443ec23ca9195408cb066f033dc12d427de080088df45b522dad1ffc0fff1dcd22c58399805ca45cb02538774c866446652199919540656032c81950199e0684068581a240d180d1f066b81a381a0c294905bf22a680aac855842a302ebc175c0acb444d82228088c040a423c220bc151c090e42b8816690c180591031f02ead0fb0954a0583a232c79543ff80c18059102a481f6117569eea06ed23ca91a9404b606bd04c985b5ae97501bc237d16d48b6b47ff0eb640ed4bb0b1d958ed950ad80ade03e9275dc38f417e0153daa9e036f20caf0e2d033180cd21c2043ec2114908a28654432c21644088c0caa032c811e119b60670033d033f819e6087a02420121868a08987446f26f7816fc8b9604a3817290f1c850e74b90b6b47ff0b294768c8538050d03ca917f48ddf437821bc51a8e0d4a035301ba00df80dee02e52ed403dd626e9769706665a1621964178e096633ff0c5b4306018a53de032b018f70b6a47ff0ece40fa49d77056d071e82fc03a89454d06de40b6c3a5274390b6b45fd2377d1a8e06e802e522e58765e39d145e3ba1c858b0e441178e054973770ffe053b813a813ae0f0a43bc2913c54f0358c03e922b7876348b161c8822f1c096239fe73ef0b6b5d2e017290bf48c5b46efa1bc51a8e06a6037c037b818ae862c4f780182863dc2dad1ffc05d605bf8ebc914ee04ea04eb83c290ef0a44f153c0d630417607d2456f0d989162c39e4062bae7dd0dec8d4a035c81b21cfac3ff868a835bb42b602b780fa49d77153daa9e036f20caf03bc2331838408452432a22fd908780caa0378219c01a94098746c3024fc26cc11c116d68ffe02760287874d83a7d0af385758751207d25d57ad15017f491aa06efa1bc10de286f246a3835280d4c0d4f06b301b381b8e0d6e06d7037b80da23aae14fd8a7f518ae861905df018680bbc04c95a5125455123e2d5e594ae8fa68a80bfa46efa1bc10de28d4706a501a980dd00ddb037e037b808028ffe02c881f61751e86644655019500cb83a9619ba8ea5441542579ce4c12e80aa4331459c9a313995848d005b543ff841761eeb0315241ed09723caa16d48ffe0ebb85f8016fc8b9619c082dad2dbe05ca505d87d2862bc2da916d68ffe056f01f493aee17e005bf22e5874e0246303ec21645d3742dad162c3a5c105e05ca85b522dad1ffc05d602db0e9450ad80ade03e9271e82fc00a9a1d290e9700b94860c38bb0c5b437421ba91a8e06a606f5837cc18ae862c4f78167187ff3a4285b5a3ff82bce2ca50aeb0e8f80fa48ada0e3d05f80153416e047ff07aa541428b1602ab21644403c1f6216d68bfa46efa1bc10de28d4706a501a980db006e806ad836b81bb406fc06f70172908028c5b42a4818301756862a4254820a974460c7b43253269859f96bc837410fc8330a32a80d080d0b14a48acb85b5ae8642dbee73a08008ffe02750275c1e14877842588e7dd6b1806704338a19c9195406560657819500cb80ceb0695833180cfc3a021cbe840a846fa31690ffc0fff731106704339232a8195e0654032e03319cb94e4390942261e16d486704338a19c91954065606578195019dc0d1f0697032dc198c067e0e1002df90944ddd608009b7945558347d0d2086914693275dc195406560657832d80cc20cfb0677834bc0cb4377608a5087b081516df1a6682dad0b948bfb4378a1a981bdc71ce0800840147ff025bc097204ba078523ca91054882b020521110153c08cf084d39b704c32e68168ac19c208028ffe04af0259809620f2a47852292c09d40bfb46efa1bc11a8e0d4a06a3035f81b0e0dda04e3a272d099c84491c9b082a87ff026190ce0867143392339919ce8caa032b032bc0cb20cb6032a01970199e0cff0663019981a0e396642750275c1e14b9720ef104a1043d8227911160478428c826a909a485f6463f026dc29a43ff8153e0444044f25505084c96e5023301f611e548c362ed504005cb601029153e04441b319541846fa21ec113c888b046f2116423c41001080288df47ff02fed1bbe86f046a3835281a8c06b906ed0e5040ef0860c05d5ae52d12ae082a42110102910f6089e446f211b908b2091a08f1040047ff03ffc0f1c84ac441581029153e0aaf4bf10548820021005726c082a4211010293c748ffe025501e39116e237a12ac78ea16d48bc61c9602619130e8bb704b38911c4808e4aa0ce0af7b72410400449f82ead0c080624469b232a80ca8040a441708de862d23ff80ce08ce64655019640d3c0d3a06252312d0c240604031b22ead0c0c04aa0f1d0ffe1c830f86820025d79130c8d264258358d853732ca84ff04be9af28c5b87ff0e0600ef089d71c4605c88711a040145b522dad18b68ffe1c61a377d0de086f15c5ea351c1a9406a606a3035981b0e06e8037c036b80df80dee02e522e58174c05d404ab02ea816fc882a468fa75dc195407d243380261d098285e604af03f5d0ca438ce07852257c1e548a1a03152186018f6851e65610470462da1124225409cb4272224190a5004d6063da168456342da90bf88bf74329017846ff66022080088df423822da916d68ffe06efa1bc11a8e0d4a06b301ba01b0c05ca5c1082e58120c8b7e42460347d0d2086924693275dc08f08caa032b01964196c07d24330819c00cf40cbf06798196870a084c1426d012c012be381a42052276c0a2c0a3703c7222ec278424fdc40c1001199e86695af1a32a8195e0670034886de42b2c884b130d0b6a45b5ae1d416fc8b9602e521ba11a8e0ddf02fe22fdd0ca460220800847047ff0347d0d2086914693275dc195406560657832d80fa486610338032fc0cb43850426d0e1500bf88ddf5c0d2351c146e0a3b06b301e39120c89460246010290960567618b68a76032803279c0fc3ff81e14b848432903f5d0bcc156144af36a882382316d0bf88ddf43782351c1a940d4606b3035bc1b0e0da6036c01be01bf40d861c10824190918044a0527844a9704e04d9429d0147818f68b56056ba19311254946105858aaa8200a10f00880089e441521088447c28ec0882136618f686f8437d2351c1a9e603e1bbe980d0de1099f1c06b7f78330833ec19de0d2f032d37988ebb82b6836f2213935e30b6a45b5a316d1ffc0c9a032901940193c0fd7463da17981be6999c03530312d0dd4371002e52261d172c06704b0a0b7e820022da91ffc376007ebadf19127e04a202500128416fc878e468fa1a410d228d264ebb832a80cac0caf065b0198419f60cef0697819a40cb417220205210886c200f0a42750df5121b8632a08028b6b45fd2377d0de08d4706a5035180dd00dda041521729152c0c1a17570c5b47ff0de44130e84c142f086de512bc0d1f434821a451a4c9d77065501958195e0cb603e92198419f60cef0697819a40cb417221bcc03c2909d40bfa56528377d0de08d4706a5035181acc0d7e06c3835b81b5c04ce04e3a29a814dc05281a4b8c7b82002237d6c2016a342052146410f6b6e216d48b6b4338219c50ce48caa032b032bc0ca80ccf06770347c1a5c0cb70663019f82e440b7e4bca82e580b9486e846a381ae01b1e0ddf1bba85fc843db63a82002237d1ffc0539053b813a81e14b6100205220ac10f60a8f020ca2568113c84580445811e11176078e460d84f885b522dad1ffc062102f305d656b0a199c065783c291a7e04ea0afa8312d6e2009874338232a81a3e0b7e45cb0172930105b7e080088df45b522dad18b48ffe02eb0d9890bc20bbb02f402ee81fae8f86524681f496dee17221b7da5d65333835850657833680ce80676033f034fc133615f506252312d6e20098743382339d32dc8caa065b03238191e0654068f8341c0a688b7e428c81738173c047844d3ac00c155e85594227010291094123a08008b6a47ff8128809420b7e468fa349919540cb60338033f80d00065a04c32102910960aaf42a422b9c15d4c00a1ffc077844eb8daa1b78c2da90cd2971f56db232bc173e5c8e08028470462da3ff86d8e8c9a053b01940193c0c7b437c237c91be686fa46fb2351c1a9406a606a781aa40d8406d906a581b041ad6099e026c226b9242a0440049f824191054898742240339932dc8ad7432c816a41a7418520fb105fc46efa1bc11a8e0d4a06a3035981afc0d87036c01be01b0c06fc04cf0dacc130e893f04d72145814d4864618b68ce64cb72196419140c9b069d031ed1896851e030232b0846fa11c116d48c5a5b3e817f11bbe86f046a3835281acc0d8706c3044a8120c8907051d8110409b2893f04c3a5c7c0ce0867143392339932dc8478465501958195e065903170326c14940d1f034f033e80cfc0d3a029a22df94c7e28da08028470462da29bc14ec0a7e03280327818f686f846f9237cd1bec8d4706a501a980d5206b6036b01b101a960d6b08950272d120c8449662d0462084d0ffe07c32d7bc0ef0b5b91b2c25c896b180f0a4275361a820022da91ffc35f81b0d214f814ee04ea07852d6306b0a0fd75b1ca128809420b7e468fa1a410d228d264ebb832a80cac0caf065b0198419f60cef0697819686c20102a1ffc362a04c3a13052d46895e04af828b81e54878e430d0715d0bc08deb46a38ddb85b5219c10ce28672465501958195e065406770347c1a5c0cb70663019f83840361916fd35816b77040047ff0d6141fae86521a66a29dc6c20360408150c5a43ff012c02b3a8444052382279137e89ba426802fc9191614d211be8ffe043d82a3c0832889e4445811e11176078e460d882782fd42dad1ffc0a9702ef0d7601fae86521a66a29dcbb54316d13ae0bf746efa1bc51a8e06a6037c035ec6b748650064f0c7b85b52333d0cd28caa0657819c00d00069105bf26de448c0261e16d48c5a47ff03ffc0bcc27290baca66700fa48caf02a8034fc0fb095f506252312d184c196e031b2261d5f5c0c0b025082df91a3e8caa067f01a000a902abe2bce34546af50ffe1ac1a13a813ae0f0a43bc2913c6b0a0fd75ac605c89ad6423796b3211ba080088df45b523ff80b2207d8446f211b9118e08ca023c211642f1e040a45bf26de40ca884a20b80898782002237d16d4845c045b05e3c08f08b7e4dbc81188094417ac130f15ea08150ccf4334a32a8195e0670034886de4baf4c1892e505c8a6b023454690f0c5b43280327818f686f846a38377c5fbc31691ffc34871a480d3341fae85e605fd2377d0de086f246a3835281a9e0d460358835981afc0d8706c5836581b6c0dbf06ed81be01bf40d6e06c3036b81b7606d10f9901f496a183535431f0d16112560b1f1aa2215406a00840147ff030ec0bc08976025e03c29133c082a583101de10880136211be8ffe03ec215c834ca08de423721160118e0b3f057d21810183c2db61812878e82382316d1ffc0c7b46450d48968b0892b05370d33c0fb08b1f186b865b81e5489874adf224fc16accfb618b48ffe03bc213382e5017594b91032bc0cfc0d3f0afa818d90a34053442900d33c0fb0858c186b8c1881e54b0c61e15053c05358d3890c7c0c5a47ff024bc163e34ee03ec2154069f00f2a5a160beb068b4046e431b21190305e34fe08028470461d81781097804fc041521625652805a9120d0ffe0d328c35c11bc846e47952231c11940a1703c721168116e40b618b68ffe063da3228699e07d842c6065b8130c895e04978c35c1e5495be430e02d580bc0aa7a42a908d682d4030dd61143ff869508a6b050d03ca9125e342c105d87bac0fb08470462da3ff817f48ddf437821bc51a8e0d4a0353035980da806f806d7037b80c528c16063dab0890b5005aa03e922ae8120caa7802d00b8203bc4a7f517f686f14353037b8182c18b208028470453fad260120c8b5702952ca5015ae84491055320508e104014238244a809c8890642248ca5041543ff80a08050a0505028381fae8f2a43c727d28e2bc3ff8162c344f45fda377d0de086f146a3835280d4c0ddb037e037181bdc346f42820142814140a0e07eba3ca90f1c861a060b862a87ff0d1441fae85e6124681f49164e8b3f02a8019110c080c1e03c72be7818968624464d8184432dc05e044af0986864d8309c625429fd0a40cdce19540ccf2e450516029c014e94a7c2cfcb4746de44c34592c125e0509062da3ff817f48ddf437821bc51a8e0d4a0353035981afc0ddb037c036181b5c0dc606f7031ed191434255a0d214381434078e47952d0b011bc846e422d022dc118c0464205b06644333232a80cb20d1f067306de57ddc3ff81fae8b274f990179832dc0c3703e9255850aa0095e0bc10ffe0617018a967f62c225a05ad0440fa4acbd4dd3047045ab0241908820af202bc0ac6823823ff80ef0aa7803e922d580b5009064579015e01836078e451709b9c14fe890f158d047047ff029a80a5205280527024191e14899e0795248540ef0a44f0f7526e996c304d982940f0a82190e0682190ed6953c07d198ee07ac856d075dc38f41eaa03d62186452fc1e8210cc1f0a1ffc0a7f44958a2481f9e07ea038b039bc1d560f4607b583eec0ef08f8644e7821980802847045b5a316d1ffc338c448781220674c9ef1025c82ef812de04ba063da3ca917f4ac224785220a90a420ddf43782168810560d4706a501b501b5c33ad03ec216a01574054a157f0b1a0f752232c0cc8acc246550222cc87c100518b68ffe044d0265d66ea043442148ce4c1fae8bfa48d50377d666e8d4706ed81be00bc0864a18f70c5b45fd2377d1a8e0ddb037c070882f0410051ffc337c04cbacdd41054b38003e927cc81faea9fd458b26ea823822fe923543377240f047045b5a2ef817f4ac2246efa247d9ba453a8200c61e4483411c118b68ffe05fda377d0de08d4706a5035181acc0d7e06c381b380da806d806e381ba01bb606f806b7036b80df80f8659a822738139e0f0a43bc2293c0a500906463da1684088232e90c89040142382316d1ffc331003b52ccc8120c84940493014a418f6b337041522cfc08028644599d82ae83d52883b0ac30b6b456ba1778177e41ee1ffc04ba04cba7cc8240e1f4a08028470462da3ff808f2331a063da16846528064444152cba50974044104cba1338109c1f3203e92ad19240e84e405aba30ec2954100518b68c96198a020a90b40ad1e080284ba02f0210a44cbc11c118b68ffe02850179865ce090644838cc0018f6a88a0645014a01e548f0a458fb2678200a237d1ffc05a1194a01911105484220acb232bc198c06690b91011e165d2843c022082279099c0886044583c2912ee1392158c8af6122f08df462d2316d1ffc048c02930293c0a520f2a4785231ed12be063e0ab0a19c10ce48caa06578333c0d3c067e0b91011e12bea0636429a2309c145e5c325128245e16d6aca505fda377d0de086f146a3835280d4c0d4606ab035981aec0d7e036a01b600dd00d5b06b7036181b5c06fc035601729172c3249655f0b3f0c890401423823ff81f0cb24c592ea2c7c64f0b28603b5214280bcc329304152ca50120c8526052783ca91e14895f1933a558519360c270673256b0625416855a3c100508e0881602a88c7b908e0889a02930293c0922092604bd021a842dc100508e0b27c048321498149e099e193ea20598f5cc9a8200c10050b422b470b5e15b78200a316d1ffc0c7b5445032280a500c97079523c290a0c326703b52c9a463d820aa240e1461132f05e604af855850ce08ce64cb7232a80cb20c2a6417084f1055047045b52316d1ffc0aba03e922b683aee1c7a05bf2584c15340aae42a302af9167e05a050e90ffe03ec2163192143ff8139c09cf027403c290ef09cde0ed50ffe191f880183e942dad17f68ddf43782351c1a940d460357035981afc0da6036c0371c0dd00d5b06b7036181b5c06fc02e52285808e08c5b47ff0c8240ed485e6190b8241963da0c7b5445014a01e548f0a44cf030ac488e3062090a877887ff01498149e0f2a4785230ac12be156143382339919540659034f034e8ccf411c163c83203048321250124c2b5e08028470462da226808f231f6063da14a0192e0ad7444b221582a2a541208028c5b46370168416ae2b470b5e05410415424190b42423a0952a7fa167e0b6b444d019112d780ba704d710568200a2aa90852085a132f31dc428801e841e94c09e63b087aa07e501fb9813c2dad18b6b02a58b022e38171e0bea063b818f01ede0fbf05c3831bc0bf4b02406efa1bc10de286f246a3835280d4c0d4f06a3035981b2c06d806e381bd01adc0dae06bd81b441b9cc6ca169c0568456b21120555411c1125e0a16058f8c5e514d4318f076bac67d634209064527812500f0cb17d04e707cc87d3c16780b2016d20802847043ed2c35c0f2c85260483216782180ab4702d6220a9097009974214821382b5411c109d0301e4f9903e9d62fa8b5a02d202d380ac287da44832c35c088207964779a292c60c41e1a08e090c0056b22498483411c114fe851613e2ac5b0120cb16d076ba13a03e640fa745a7105582c8316a8238216791ed410050fb4861e059b8c35c157c856143cb2107860cc20aa08e08c5b585521208144e05140515028ac1d2c079a079b01e8811ec08fa031c0c42461e48b1618908c4e41d8e96890ae3224ac142c059003d02c35c0f208bfb46efa1bc51a8e06a60358836580de80d7b030f30c38285024bc3e640f3e42c801e81621e079045fd2377d0de48d4706a781ac41b2c06d8037a01b440c3c15c64280a14010b5c146111ad0b6b4f990c4381d8e8bfa42850377d0de48d4706a78361c1b2c06d10ae3224ac0b2007a05866230ad61743cf917f495224379216b97c1c100516d689ce04e7813a00efc87724763a59f520140ddf43782351c1a940d87037403618135c84a604a7020a90b948977214f30ab449582858163e1f32079f22cdc618a8bfa46efa1bc50de48d4703530353c0d620d8706cb035ec1b9c05b042d1016900f40b0d0586a81e4118561db33dd50401425c827fd132e884f11ad0b6b4763a2b985c2a0790586301df95f1e046e4230aaa484bb09c785b5ac304b704c19811ac14060802854905fda377d0de086f246a3835281a9e0db606af836b81b760dce0563216c10b480572057ba15f1183e083a08c1162914ff0470462dac09d165c0b2f02cc03aa81ed408f7184f85fb02d84100560fa89ce04e7813a00f088eef43b4a59f520140ddf437821bc50de48d4706a501a981a9e0d8703740356c1b5c0d7b06e70158516cc84400537020a920c0896e04270132509ac271a142c0470462da24bc163e2fb342ca02cb8165e0598075503d9c11f61f3203e8ac0e41ddeb05803c22c18824021da60814846208f10401425c0265d109e281a0bcc17500baca32bc198c0676033c019f81a7e15f5608f0b6b45fd2377d0de48d4706a7835f81b0e06d806e7013386056056845b3246ed14dc0bbf138f08df462d25e0818948c4b4b0022958148e0524023c255050c6c843e04db9abc8200a59f51bbe86f046a3835281a8c06ae036c036b80ac2844004152473d08922b5a0f8407c403ce0becd162cab6e08b411e218b68c77031e017e950d098791bbf047046efa1bc91a8e0d4f06b301b441b9c301245b3a16d10928596a14fe85164ea70a7b51250aba157d3007458b0bde509d409d703c025d0c3ba4406455b6967d027523f6843d89a785b52bfd05fa295f5464d81a791a7e996e0655032bc130e8d16034886cb02bb4100116d48c5a46070182018160b7e468fa1a451a4c8caa0657832d80cc20cdb0338033ec1a2c0d360334834fc0cb4098644c3a5c882bea063657e1a3129191e04020423814d1129484d1113d0b6a4625a34d91a6e8d3a4655019580cb20d1f068b8339816fc857642e8098782002befc0814882e15dd040045b5210600ba057b616d48654068f8bebc5bf41ba9206886a6035a286897bcaadb8655011700cc8237a5f42100216d485cc4a07040045b5234d91a748caa032c819501a3e0ce605bf25878130c898742591b2685b5234d91a748caa032c8347c19cc0b7e4b0f2be08b54a292c5f0e86f2428b2f83850b98fb83322199919540659032a0347c19cc161e598b16a9452581bc94e2e0d4f03688a7f8330a331919540caf034f01a714bfc57d519541a7a16d68c5b56100b2e85b848b8a05c58175816fe15d60af38b7e85bfa2f2a038703cdc0f820f8b14490bd85139c04e817582bb84765cbd041d96892f14c4a2fe923500ddf43792351c1a9e0d6603688b81c0f80af4e450f0a1fd0a2c0a6a4a910c5b47c722b98166e0b6642d10325c5c2a0791428608ed453fc1430503412502d64316d5e760c7b437c2351c1bbe8fce17f48ddf437821bc91a8e0d4a06a781ab81acc0d7e06c381b501b5c0dce055d08fb95b04415611be8470462d2316d5dac88ef0289028980e1207a802390239c0f3ca892056d0bb985df20ec645fd2377d0de086f246a3835281a9e0d66036a01be01b5c0dce055d031ed5c0e0f3f42a608d205e040f5752852325d702430b8125e045142292223808780efb4294098616114316d125e206245fd246a01bbe8d4706b30b81c5c848f3f4282028780a180f57478fa2cdc2faa85a216cd0c5b44e7013a05d608ec646efa1bc11a8e0d4a08d4044a01acc06d4037c036b85d8431ee18b6ae9744e70273c09d02eb046efa1bc10de48d4706a50353c1acc0d87036a01be01b5c0dce063dabab908028470575da10e810ec070644b784e482382316d51240aba059b82d99169e0c9704832b820482e80222cfa16a940110470462da381c0ec08ebf544905aa51bbe86f043792351c1a940d4f06b301b500df00dae06e702ae818f68b3705b32b820805cba4d1c540e3b130a0711846fa316951242e554595016581f8e063103e822b685cd207e64497828585ceaae800228a8d210a98b46e18b68886044703c1d2d52896f06efa44a01a8e09cb437c1049862da1da12c641af152d6a32bc198c0451444703c1d2d52852841470c5b42c903eb9125e054c11a401145110c088e0783a5aa51bbe8d4706c381be018f6852804e5a96b412de1da216d4ae4e45b783ea95c9e0b261fcd06215aa9092f1722a141017f4ae4217238142476742b680a128cc25c7e862102c9245884bf8a1fd14d48da618b6ae3a40c505905c07293f18952a7a140d0470462da2fe91bbe86f043792351c1a940d4f06b301b500d720dae06e702ae85c0e2e03457302cdc3e640b6647cfa1688169e0c9704832241c5c1024170775a1e095c1a0ece570a83c990a1822d950ff0c2b0f752232c0cc88caa034481a300ae22c1a11be85e60b9406804340411e20882158608e0a2d745a5014a499bc3ee948c61f5a130c89874258012842054316d4c2028924a81040045b52316d0a820542054301c300f300f6607ad2a2484a800f5f456d015590d0086824655032bc199e0d0b0697033182e442dd4022925e5408780ee64b3ea377d0de08d4706a502cdc0da80dae055d0561862da1ff8139c04e8077f21d912d52896f06efa44a01a8e06f8063da32280a500bf304e5a2218565c316d5b7a8540038601d316d14100516d6ada6454382a296d5c577023c416403d94333d0cd28cd64655032bc196c0d36034881a802c265fce3e643dfa17f686f046a5036b8166e2afa18b6ad9a438481d28594a2892063da2fed0de48d4f06e708b2169fc316d164c206256c52169817f48ddf43792351c1a9e0d66036c0373820a8286820ab0956135f2d2b16c281c440ea0b4fe0882241a5ae80e9b03872d3f82382316d16b40c9705a781585120c844103ba21338426217cd0f011759465795418200a2dad5aca893b024f03ae81d7c9f3244e70273c59868e8b43a2229ac39ce59f608028470569fa10e810ec0e3b071fab55d139c04e803832381d0a50112813951d77130a2584d392c24bc142c17e002c808cd1403c3ede16d4ad4745bb03f991db4850a02f3248d96a181db9597a05901f75161313928156549048cc216d68bfb46efa1bc11a8e0d4a036a01ba01b5cb4ba1a6c8d3a4655019641a3e0d060b09855882c80ecf855d01729166eb1fe11be8c5a459502cac0b2c0e2a03aa03f1c18bc07c143f321f4151240ada07f5ab4680b203eba15fe054c04978b44d09d00768567aace785b5a2fe91bbe8d4706d301b501b6c06e8055382ae80ae405ca43fa23fa90fec8b9603fc23fc91fe687fa47fb23fdd0ff8acf8167381da10a14b3d20a082cf403b42143100941ff81ffe05e607f726bc51ff48caf07fd81a580bec3fbe179c8d274bef069485b5a2fed1bbe86f046a3835280da806e806ad836b80df80aba02e522dad50fe9ea9540e22ea80b3c2afa08028470421d021dc081c07114555056a83322199919540659032a0347c19cc1b7904c3a6cac4c3413a1447410010cc8953d465501110c15c75dc48c69b794e4b0401423822098104e08ab022b022b8115e047e072b0396c0e6c0e7e02060207808f4047c072faa5402bce2c4d59491a180df10b6b462da2fe91bbe86f043792351c1a940d4f06a301ab81acc0d7606c3836581b4c06d4036c01ba00de806f806ad836181b5c0dbb0368837380b948c7b45cb0b1f90a782c8220ab046408150b5a02d302ae80a922afa16d4ac4e1627a24ac0a7405ae05af0b09158c62c6442c9018600e6887284f752282c0cc886664bf0032a80cb20e664b6f0347c19cc2a3c0e49059058bf09ce02740393921f61c9216d6889a0555030fd0a9209ff456322af90afc8442455d2175023940ad744d7213844bdca13853fcb10462dc316d0bac0bfa46efa1bc91a8e0d4f037c037e81b9c0c7b561fa29b8192e4156585a22d7039a2918c1ccca5d1111e816980e4887414adf019310a1405e6039421844488e24043dd509ce0274039390e4896a948940377d53908d470d5d0a6e02d702fe92c84556e16d68c5b4637018f816762a9f0aed82fed1bbe86f04378a1bc91a8e0d4a03530353c1a8c0d5606b3035f81b0e06ce036a01ba01bb606f4037c0356c1adc06b906c301b201b360dae06dd81bf00d580d9a03688373856602b2c45c58175816fe2bdc424c014e80b5c28684322239581cb60736073f0397d15e4288d455d248040e488509060b2bdf85bf2251c4c3c1d050b202b9d0e69047045b32ae390a0805380322218a057682bbf15e6aad1c120c8b4e055d02bc9446c100511340af20415221a8511aa872055d22b3c183c0a1f425e0178113f4216e0802847042c802bc8511a8aba45a704285120c84ba15a3882a8200a11c111340e56072d81cd81cfc040c023d0397d0e828af21446a2b191574844242d201cd1573a07244850a25bc0988602609d005e60d328237d125e08de423723078119408c70727a565908b40caf033484788200a11c156ba8e56039b039f80818081e023d011f01cbeab80428b029a9383422680c888a7f45790a235158ca872055d211090b48073455b101c91125e050915b5a3138182e05e044ad85ba04d741d050bcc0c1e0d328256c3dd409ae43942292c4cf42268086809974838012e42954100508e0a3d90322229fd0928090655a3820a915e413cd5446a1104157485a415a32313820e489fb15a121325183c12ba260410060aa405e044bb812f0295410051134057a05790245d511aa872043f82b3c1054886a1599830f80a5489770bc104bc02f0213f842dc100516d68a870545288d85b5aac991cb6074c14340ab8c2e542dad56408e5603a50a1a055c8172a0802847045b5a226855ce893a049d81278127c0e4603aa03ae810340e9b4ad7aa1a009d00b6651ec81911135c0604057901d11511a8ac6455d22b3c08848b4e0272012241d16aaf84282018a01d7c85e60b9fa5e08cac429fd13d6052a43a3227c8141c04a005170586c36f2175e4338219c5195406560679033d8b0ac2dad0b94aadc157108f648474100508e088ab0457818380a9215fa0a74423a0802847045b5aa840553a863e059d87a3917f6892b024c0126414dc053a029e0377d0de086f246a3835281a9e0d6606cb01ba00df80dce0322216c1553e090644130209c08ac08ae072b0396c0e6c0e7e0392213a00a120e5f5557818382e542dad554485a4039a22c68182c074142f3069943dd4072844ffa2ef8280c41213e640c160e830401544b0470953aa14f00a7004705542886e91cac0e5b039b039f808f4047c03922397d2ff204e810ee8412115b41d770dbc884f01c9696232cfb07090386038a81c760e07438725a1d09d021dd153c07118dbc9bc3850b813b8503c75dc15b41b7942792a72470d01cb949aca9bd0e040e46526b2a5354fe8316d40c48bfa46efa1bc91a8e0d4f06b3037385436162a424c012640a7428924b43a1c240e180e2a071d8381d1c7ea61003872273c4e52412216d68c5b4af2a1a980dd40dee0bfc8172917f68ddf437821bc91a8e0d4a06a781b600df00dae03688373818f6aa394e39aa3185bf26de412cc261a18b68b67464b829fd0a2c27f743860396c80cc100508e08498024c814e854362892421c821dc0e12070c0715038ec1c0e8e3f4b43a1c390ac284e8139482d6c20a841221cac0e5b039b039f80e488741472fa13a03e640e6642d3114b8200a11c112fe298544130209c08fc0e56072d81cd81cfc040c040f011e808f815e704978a7e872fc25f8264c316d40c48c2e536d0b6b444d0a70c0e828a16058f8a6d1139c09cf07272392d2cfa8ddf4378a1bc91a8e06a606a781ab81acc0d87037401be00d580dce021a0a7653d1c853c02662265d129c096f0b950b6b462da31ed0a5029c802e5225380998853c02860452d530e072842d102d28209097d50e69089a04b78974513968ac7112f0b6b444d0287852a0043402662265d414215b846a381ba00b948bbe05fd25de062bc2dad11340a160f9902c7c1ccca98814c4a2cec3d1c8bfb429e0377d0de086f143792351c1a9406a606a781ba01ab60dae037e01ab01b9c043402d821331132e85a40b5e025780e6885ca425c825bc0e508e4e4465830ac3dd485212133206218b705a624030c5b50ed8bfb8200aa5f50a7821ba420881048b16c57d4623c2c69231ca23852f48e1a526b15e70b16a100508e0853a144925a1d08720877038481c301c540e3b040b81038139e15c214a801c3916d6889a021a01331132ea95a530802ef80e228bfa4f9901bc52da038fe16d68bfb46efa1bc11a8e0d4a0374036b80b948baa0ac115e60d590a6a4e2f042e14a5a21987ad481705268a51611be8c5a47ff816582ad421980e1ca4d61a8e06a606b30a1a0b53c312d16d48c5a46058303949b42da918b4a63f0303071105bf4a248af442c5851228504029e094dd12fe0a1b050f0143052500866079ba927843307c1878ba3e2c15cc0791420022da918b48c5b43ff03ffc125e0430042f010290ca88cab4657219610cb48caa032b032bc0cb20cb6033d033ec1a360d270695034d80d420d1a0351019a41a7e0cf30345034981f1c95f514752303c0c0c05f605bf218d951b28c2a0645029182cfa8c4a46efa1bc9175c0d4706a7819250df00dce02d1157985b5231690ffc0ffe07ff8311d18968baf061382f3d0c6c8b9705cd814600c8289e6422d0b368afa8164051a828d244e78774878ba28b83ba4237d16d48c5a43ff03ff81ffe05345458815c41e2ea8bd0623a312d191e0baf031b22f3d0c828b9b059b2242c4f342da918b48c0f030302df90c6c861205230192018948f2742ec0581862d2a2ad18160608031b229183c54237d16d48c5a43ff0311d18968baf064782f3d0c6c8b9b0320aa1a50a68852204ed813c43c54219d42ac10c87634351c1acca1a2087208772b8509ea12b7096e2b4f17f950d127ba1446210c82bc03a1a167657622bce08665113286f18b72865038705fe450d028554aeb0265d099896ce05fd2316d1bbe86f246a38353c0df006d1063da29fd0a520c9721ed0c7b42948906855f22d99159c2aea1bbe86f246a38353c0df006d12b97059908f10470424c01264483414580a740a6a138b81c3847b20bfa45b5a377d0de08d4706a501ba01b5c05ca542a010c8765c11c116d684cc5030a2ea8122c9a760802847045b5a3ffc104c08270455822bc08fc0e560398a1cd81cec0e77073f039fc0818081e023d0579c501c282a4217010c80e4884cc45fda377d0de08d4706a501ba01ab60dae037e0a0702e54397d17f48b6b46efa1bc10de48d4706a50353c0dd006f806dd837385032172a18b6a061464396bc940b82c983a0c7cc81ccc8c5b459b8152416cc857e42d30321863dc2268139c09cf0274039391c9687244b3ea377d0de086f143792351c1a9406a606a781ba00df00d5b06cd836b80d5806d122a9040142382316d1ffe279613e5a1158115c0731473b839fc08f4047c02b807a382bca86a60366037b8125e0bfb46efa1bc91a8e0d4f06b301be01b9c0c7b45b3a19280b4c0b4a02d10140418ae1048439a21ca10e828b1b05058397d10cc5f560802a7c54208810480e3427be440d0b6b462da9ef10b9005c9031c89c6509d004324f2127a213dca73284330f5b823822dad18b6a71845f5817e91bbe86f246a38353c1acc0d8706e7016d116ce891604832249c1394078644e709e4110cc1f121ffe057003e481f301f360e9e079d03d78438c980342740219d390c3ffc0be20719073b03f6c4e7a3e5e1ffe27894381039181d3c8759075da1ba82382316d1ffe2768472b01cc50e6c0e77073f039fc08f4047c02b807a382bca86a606f702fed1bbe86f246a38353c1acc06f806e7031ed16ce864a02d30315c209087414f990e5f8200a11c116d68fff13a9a104808720877070fa1c680e3c05700af2a1a980dd405ca45fda1bc11a940dae02a4856087ff89d044e8c274a13a4215c00f920f9b13908f7f82ff01f9139e43ffc4e889cba0f680f7a4e79271847df81fb939b43ffc1e748f4a03d4815c138c43ffc4e6c8f5e43dc83ded0dd45c0c63dc3ffc4e56273142b80f7f87ffa72e87ff89cb44e4407cc2f870fff0f4787ce9390a15c1391414282ea08486195e195618950ada0e3d02a682ac4588c2fd43ffc0f9807ce0be1a87190ad80adf10e40f8f90dd8edb880c8bfb823822dad18b68ffe07ff82e1c0b880b8a05c58175816fe2706459702cbc0fbc87ca42b810ef87ff03ffc44628b16131d83f3c0fd407160717039bc0e700eab07a303dac1f760f965379a13a041701daa1ffc1ee8134489a711f0c8ffe137422b780fa4a46302c887d8905126b582382316d1ffc07d8523181f4917f48ddf43782351c1a940d6606bf0361c1b160d96037c037e81b5c0c7b4617019310c548b5603020306c15e40578048321e3909dc0a3b0245075f40ef084ce055fa11b9159e066446652199913940caa032b019641e148cf2067b03398b8c411c118b68ffe02c881f6148c607d245fd2377d0de08d4706a5035980df00dfa06d7031ed185c064c431522d5815e405780483212285634316d1ffc0fd7534527cc80fa48ade05fd2377d0de28d47035301be01b8c0c7b4593a30dc0b50556e1ffc3e1a18b68ffe028f0321814740a3e03bc21e391f0c8ffe04978283c4cec8ade03e92918c3e6407d842c88fd78200a11c11ffc089a10510579c17f68ddf437821bc51a8e0d4a0353035181acc0d7e06c381b600df006b906c3036b80d580dc60483213384c86264e07eba2c9d3e64219103e921da90b5204cc4a82010d10834041c41a30b6b47ff018a9177c20bb42648271c0ed48f0a425005a8cd00c1005095c883b021020d18b09857d4181e050818970401423822dad1ffe26094435810e410ee0dfe038081c240e180e1f471501c641c7605700af3857084c200711530b89855085c04320703a265d177c0bfa46efa1bc11a8e0d4a0aada36b816b4158609d020981c0f070e5231838990b241f321c7f0c5b45fd2377d1a8e06d8037c0430482a410051ffe089a12e6a22980dfc0722072b0396c0e628736073b039f80818081e02b80579c43c6205c12ed21478147422fb05fda392d1c9e86f1435301ab01cbe8b2603a0a10d00a10092f026601c912e5a84a002f3032bc130e999c033f034fc0ce096144a4f25d71cbf0ddf46a38d96862da975047761cd218b6a46312a00e66862da399917f4a090240308df462d23ffc4af68b2a0595816581c4e0e6a075303d981f7c0fc7031881f250ae023d90aeb096d1139c09cf027403c1d1ddc9cec0ed107c14433024bc4b5807d052d688ed43b4414252d44316d4b160bfa51dd0fae856d0968d195e06910dbc9af1862da1ff8198c0d0e034c01145111c0f0745f985aa50ac88ddf42a60351c47703eba08008d1f4693232a8196c0664032d011b91194102a18b68bfa46efa351c0df00dfa063da16980c9895be030881e513dd488cb033225f3c58342dad18b68fff12a403e5c1f360e1e039801d381e7407ae12ae83e3d15be0bfa46efa1bc91a8e0d4f06b301b500db006f806fd037380ab82243063da1698225619324aae897f0274010c80a12092f36df0fff03b3295341efe8fff043307cc848c60f9e42c907c887ff82738139e07814e760eea82b80579c458e23d90aeb08ef018b6a53945fd2377d0de48d4706a781be01b9c8bf24a6e947608641d92086408661d970400420521951195c865a4655032bc196c0cfb069b019a41a7e0d260b9102da918b4961e0afa82df918968c4a429a23028191e18da11be8c5a5217a91084784a4f14289028981c1e072903a401e600f500472047381e7915b4250a05930f5782850179835e28caf032f03318125e940a173e261e08028fff12160114908a28771443f22218111c167d441583bed1bbe882a46a3825dc1b0e272e080088df45b523ffc499e854102a1038580e58040407afa2b680aac86804340a1a091a0c8caa032b032bc0cb20ccf065d833180ccc17220bca811491dcc887e4242028dc1e2c8a0e11bd0400446fa930449488406021b021b80e380710456d011414690854c02c8071282002237d101e0454073d81cc915b424ac03a0216481cce892f0284811b90a9806644333232a80cb20d1f068321c582850912c125e2417072521c992e5a888e4731244b120b891c90a1405e61240092341f540eeb43c125d402e5a97220657819f81a7e15f5029a2291c0a4815414cb7013704c342da918b48ada0ebb871e80ab2a48245ff02ffc0c48a44735bd0b6a4d962129820022da9126c0937074fa3a1d098286704339232a8195e0ccf066305c88bcac100116d4a465449b024dc1d3e8e8a456d02238125e05090228a55a4260c16400a12918616d48ada4615092f48bf05d0155f0b6a522c22dbc1f548fb74bf008078f4a42da948a08ada0ebb871e816fca32505930fba859307d683322680519540d1f36f30470462da28ec487259f614ce172246252333d195434da08e08c5b44e70273c09d00760475fa5aa514760ddf43792351c1a9e0d66037c03738120c8c7b45a790559216a13a0765c8ff11e141001133e172d4657833180cf02417077da22381374889e4258021ec08149006432d232a8196c0670069305878baf411c116d68c5b4b54a377d1a8e06ae06bf0361c0df00dfa0267031ed139497cd44e3a249c177c19320960102a0cc88cce4655032d81a3e069e069d85878ccf43d681f160e9a079b8386c1cbc8fd20f00a1310ee923ed0b54859f40f008774509882c987c74316d1bbe86f043792351c1a940d4f06b301b500df00dae06e702ae818f68470459b82d99169e0906424505618200a316d1134051e0643828f817f68ddf437821bc91a8e0d4a06a7835980da80d5b06d70373844860aba0ae122af9083c110a474e0ecb4aeb08ef546d48cfe2bac236a476b0bfa46efa351c0df022d718f70b4b120d0c5b45fd246a01bbe86f046a3835281acc06d4037c01ae41b5c0aba116b0c7b820022da9472e854102a101d914522236a077f23d7d15b4088e02ab224bc0d04956808a30400446fa2da91ffe2369449b812701bfe072003a40201c101405b903a128a441d14a36a074fa2b68111c092f0228a19850cc48cc6465501958195e0cc70667833b819fe0ccb0341026e914ae05210523811b911bc84784234222d80a9805480aad230318b70c5b519f2383c0e5207a8076328a441df6a35f1181879e820022da915b4088e0497811450cc28cc651a4232a8195e054c054d819501a3e0682079fa102916fc8592054783d5d2c26156616d486614663232a8195e0d1f034102df9460a155a466e10060802a2f6456382b68466095d6119127aa52d9c20f545f71e9407db87a503e643eea16d48eda0723838183aee1c7a05bf28c941d9e85920f55076e85b521530460a7a5216d48c5b45fd2377d0de086f246a3835281a9e0d4606b301b500df006b906d70373815740c7b516b88c1045ac0e47070303b3d3aee1c7a0f4a2153016fc8b9a0ab122d61db50bfa48d40377d1a8e0d66037c0890c459031ee0a3c0a3a05fda12b92c5c1bc20802889a05fd2377d0de086f246a3835281a9e0d4606b301b500df00d5b035c836b81b9c22dc428f028f844860aba0767257093d52883b08850c5b463da8b20157422d61d9d0b4a3bd70401423822cdc16cc8b4f0483228ec0914051c055fa1528105484ae025d150c82d3105585b52316918b68b7a05bd817c817cc0be702fa031a81c5e07390318089ac1dac95d6113f210b81f0e892f114883c2d139c229207d322fe9235011aa06efa1bc10de28d4706a501a981acc0d6f06bb0376c0de806f806fd01ae40d582243063da88f40b4c14dc4adf0556d29d01529106784c9856d228b8b54a25bc1bbe912808282351c6bf43ff8111c04514330a32a819dc0d0b068f026f9159685664523815305a3c1005132e84cc44af012e812de04b9049f820a91e168f2b4253027380a420ef244dda269919dc8caa19d504e8021903e1d08e08b6b462da88e41f4c8bfa46efa1bc91a8e0d4f06b30361c0db006f806fd0373844860c7b511e816981fbc95be0aada43000a1405e60795a1778177c0906456ba44a8110c0f0b44af826192e04137a08e08c5b4643828f816cc8b4e120d0c5b463da1698185c556e15b41c7a111a82c987ef417980ab0854c02c807d987ff886e544542226438c839d843743e5e1ffe0e2a039b086e83e4c100508e08b6a47ff8881110d60439043b037f80e02070903860387d1c760570105487a3843ba0e3f4388a881909d00432038722b680bcc1d771094a2df92c8204a20b750e0e8703a8274fdbc87d043fe8722072b039f90f8c3ffc43f8a1ba0e9d0fff10fc087c543743e6e1ffe21ba1e7509be4657867887ff8396c43741eba1ffe21c410e9a22980dfc073142b8082a43d1c074150ee839991cbe9f3244e70273c09d00e4e4725a73b03924316d17f48ddf43792351c1a9e06f806e7031ed0b4c2d9e1ffe21ba070f01cc02f86980342b602b7c1f1ea1c64274075dc36f271ca1ffe86f236f2156243808432039228238fdbc3ffc43740f7f443381d9940b67ede0ae057a21ffc0fff07e781fa80e2c0e2e073781ce01d560f4607b583eec1f2ca1300fdb83ff80ed484e805fb2377d0de086f146a3835280d4c0d4606b3035f81b0e06d8037c036181bdc214007eba1428432688671f0d0ffe07c32179808e08b6a462da3ff842e40778451b814781476078e463da241942fe07d2456d075dc302e84a608028b6b456f02d582ab685de05df02b5d2254044804cf020a9088026be16d48c5a43ff03ff81ffe17594ba806670195e1722033a019d80cfc0696069f85f902bea07d2429a285590c7c0a3a031b21e39191e164f4623217382fb411c118b48c5b47ff031ed1914063650a28556d0b500b5603ec224190b18051c0625a18183c743ff80c220c370625216303ec4316d0c588c5746431c2284978142437868caf0663019a4bcac3ff80944094703bc228dc3c741428ba1c3ff8127e210003b5213a00864212017ed050a0b8f86f0d130e97220657819c12f5470822e445f9208028c5b47ff0377d0de086f146a3835280d4c06e8037c01ae41b5c0dee102403f5d0a142102441d810801f0c85e60f9902c7c130e87d24cb722b78191420d118f7095b451b895a87ff082e03dd020c507eba3e191ffc20f405fd22b783e641f4a106e265e1bbe86f04378a351c1a9406a606a301b601bb606f8035c8366c1b5c0dbb06f381ab01af60401423823ff83e6407d2456f0833d0974082a441f012981076042004a788344147e8610048b0afe862da321c5634100518b6889a04cba5455106e04344214817810c9482ce1ffc092f105622b781f0c87d25058282e02fc01c5c47ff018640c347bb61ffc09ce04e783c2939d81de218f6851e051d04ae8e2d82dad0c5885d4406f0b6b505085b8118b6a0a203162315d190c0c2e40c5164318f715e61bdd0b6b42ea02fed2ef018b21ffe208e102da387d0e3c7a56139c09cf0383273b07054316d17f491aa056b2377d0b4c55420802847045b5a316d1ffe089a045301bf80e440e56072d81cc50e6c0e76073f039fc0818081e023d015c02bce1e8e0af2a1a980d5806ea06f70817040c205ca472fa10d0132e9ef104b7831ed409011a8072721d0516ce89ce02d307cc873347bc463dc253809500a3f45fda58ec6cdc219872fc3ffc402807c907cb83e6c0f9c0e1e039801d381e7407ae0be1a15b015be0f7f47c7a80fc10cc8102173c152216d68c5b43162315d190c05d4063da30b82e5424bd01b42dad1ffe09ce04e781e051dd49cec04a7073302e543ffc2fc01b780e3927cc81f3c9c6945b522dad1ffe0b1a0f4a22e6816fc85d60f7501e49403c8a0f03c6212a038ae85ca4c020deb820023ffc340608de4237220bc11940548420525ea867f415c0400a57a20fcc87d047d7280283ca41d791d1c8751474fa2858163e5f56139c09cf1dbd0ada3af30b6b462da17f80c040c060603838e80e7c075c03d481ef00fc80fdb0f9687f603fce07c645fda11c11bbe86f24b46a351c1a9e0d6606e702d9d0b6889160f9a09068200a2738139e0788477ba59f5094c0ddf4378a351c0d4c0d4606bd820a912dc265e0802898a041b81f19125e7f4a109c271a080296a446a3835181b2c0dbf041521400109e04290797a1620141607dc458d0232c08dc86644667232a8196c0d1f034f034ec17f6968d46159dac85b5a316d1ffc0fff0f96217f80c040c07071d01c780e7c0e7f03ae01ea40f7807e407ed817101fac87ce42b807cbc0f8c84014fa427d24099284280b528100508e08d4606b3035d81afc0d8706cb01b501054882b020d01070125e1f7d44e783bdd1476167d448321bc10de48d4a06a7836b81b9c056045b3a2d3855d411c13e9e0fab4fa883f9d142c0b1f0fb7228ec2cfa8906437922d381a9e0dce16cf0470477ba13383ec68bfa44e521bc908940d4f048323738b47c100112fc87884280a118408dc86644665a32a8195e0654034f019f8081495f50222014d1148e54f60c42168d17f50ada0e3d075dc3d5416704aed0dee8b558d7b8238213310d788d7b435f2351c0d4c0d4f06b301b980de20def05b3a16d12cfa1670448b03bdd120c89cf05a703ead15b41c7a0ebb9eaa82170576c266421983e343ff81ffe1e390f4c03f3c0fd407160717039bc0e700eab07a303dac1f760f9643bc2273c1f0c9ee80200a316d1ffc1ee64643832183dfa9f0403e922b782bac15e705fda13250de0842806a5020a91b5c041a020e0ac6856d071e83aee7c020a922eae1ffc1eaa0e2e8fd787ff013310d7c95e746a7815b015bc0def03e9218b038f41d773dd315d50df10ffe0617818600fb08f2a458d0282c9a947aa87ebc3ff810cc3e1a1ffc0f864f7001f4910cc7afa15342b2e0802847045b5a316d15bc100a0af382fed099284cc46efa1bc108500d4706a5020a91acc06e8037c0366c1b5c0dda020d0107018f68ac6448b02419147e8b560aada2ef80b948c1f17570ada0e3d02fd91bbe8d47037403ff8125e1b780f5503f5d39d48bf645b5a1bc50d4c0dee03162315d177c5ab62c26727e0802900a0af382fed099284cc46efa1bc108500d4706a5020a90da80dae020d01070157415821ffe1e91470fa15c0b16c71e815b4054c0aad1e8c42b80588c5fd42cec2ce816d218b68fff03e483e5c1f360e1e039801cc40e9c0f3a03d705f0d1dd4856c056f8273c1efe8f8f4f2ea321c190c08660e39271e8125e0fff0dbc0584c1f3c862c46f5a1bd91bdc8d4706a501a981acc0db606dd81b9838fc07c842b90153016340af742a3055687ff824bc10cc1b780e392584c1f3c9c2546a38776d1a8c0d7e06c381ba0099c1cea4200a2dad1ffe04280415210703c7c05ca4e4b02ef80f9097c80aada15300b445f1217ec86f046a5037680c182eae16d68a37028f028ec3bd485d605bf873b03bf48401423823ffc3c4e8439043b0387d135e85702c7b0b6a47ff875300f920f9707cd838780e60073103a703ce80f5c078c4be1a1e050ad80adf04e703dfd1f1e892f0507821982fc01b7804470114538e48b7e4330a19892c260b9b02e6032a80cac0f9e4679033d8392c04f143e42276d11960b1a08dd0470462da3ff81c5c073803c7276ad17ec8ddf46a3835980df00906463da16a8186e556e1ffc1d7307e781fa81c5c0738075583d181ed60fbb03c7276ad125e0a0f0eed07078266410b808028470462da3ff817ec8ddf437821bc51a8e0d4a0353035181acc0d6f06bb01be01b0c0d7b0483231ed09928f8642d5010a02ab6882a4308830e8185e041a04bf23f5d135e84e1058f824a908c2046e43322333919540cb6068f81a781a761613333d040142382316d1ffc07d844978283c17ec8ddf437821bc51a8e0d4a0353035180d620d6606b7835f80df00d8606bd837b8120c8c7b4264a13310850042e041523e1908340b1a04d7a2679096c04e107952235c125485a2032502d5818ae07d24bea8fd787ff01184119605011e551c434b09a1a4536f08caf033497228200a11c11ffe1d69421c821d81c3e857004d7a58f0b3ec75043a9817c3456f8709816d68c5b4357035981ade06e8037a01be01bf4104d42e5231ed169e040145fb219310de286a606bd837b8099284cc4214071ccab3c1005113405700af385795208084cc435301030103c06ac08690c5b4e9aa15c02cfa8ddf43792351c1a9e06f806e7031ed16942d9e08028b6b462da3ffc0f920f9707cd838780e60073103a703ce80f5c078c4be1a15b015be0f7f47c7a70951a8e0d4606b301ba00df00dfa0826a172918f68b4f05fb219310de086f14308830e8185e0d4a035301e491f3c8dda06bd824bc10cc0a0f058f813250998895e0214020a91056041c0e7aa2ead2c268604068fa6de119540a66069b0c47824204788200271c92b4c0a660296027dd189484640bd58d3684b7873a4383c132613560bf644e3a377d1a8e361e18b69cdd0e6ba14a018f69c260df1094e39a70b6b4e65873300b94894e0e69829fd0da28d4f03790bf68e0e21a981af604c9427002fd92c7826ba384c1ba208028fff044d025bc17ec8ddf437821bc50de48d4706a501a981a9e0d6606bf0361c1bb60d6e037e01ab01af606d10838a265d09928a4f041b8413508688b3e0553021380c8885e04272218100c220619026b03e79122e8b1f031221160a51c2da9125e0a16058f8714935bc1c3502aca2e78bf9c2dad18b69c8e03162315d190c0619061795e485b5a316d1bd68dee46a381a981acc06e8037c037e80dcc1c7e02e5231ed0c320b4a0c990c5b4643828f82f5216ca0d0086824655032bc0ca80ccf0b911c208306062c87ff8715538d88504050f071243b343ffc125e1c5a03e42716ce33454a820542dad18b6862c462ba1864185e060c02e5270903754716c3164315d383a37ba1634054c2fcf050938930c57430d176687ff83e79387a0b6a449782c7c36f00b7e454d015610d0097de0d051c1b4b91219a5195e0691378706120c6d058c0caaa15302e4485584bc80ccf849786b78386a15f5050b070b0163e312e151e102a0d3c8d3f4350232a8195e0cb60330832b819ac575216d48b9e060502c7c0ab2957a35db0d4706ef8bf68353037ccb38c30b863dc146423c433180cd257521af686a603788bf6846fa2da91ffe097f0db7a2c5831f4856c056f83dfd1f1e9ade0dbc06de437641bc34657833180cd2067e069f8114908a2959c0aea25e5408780446044701951195686584775211e119540656032c8275c090c0484043d0336c0ce0067a067f01a0019be0cf304c32261d127e1bde05bf225ad173e1be107cf26f38dec457d40a6889f3188d0b6a47ff816d8153409660dbe894a85b523ffc16fc896b44a3827c80f18850e060d86f283164632909b286e846a386c286f5a1bd91a8e0d4a06c581b2013bc13da08008b6a4657019c80d04098644c3a6edc16fc959642e80212c55741001153409670557210602054100116d48fff028b06e71195e0cae033902619130e9ba203c6228dc1dd484a202509b9e820022da9128c094702052259c5bf4237d16d48fff0663019a408a484514aea25e54088c0654432c23ba908f08caa032c828dc0908087a0338019e819fc0680067981e31130c898744a382df91534096605572276c0a90857409e517bd16d50d1f4348a349919540caf065b019840cd2065a2ba90fff0da203e7936248538029c814e814d416ee07ff83dfd36aa856c056f83e3d35bc1af14bf2032bc1dd48d3f0d76a28dc2bea078c43030c4b87ff863e933fc19c107c7a2fe918b68ddf4379267311a8e0d4f02d3035980df00dce0c910c7b8d928600d16d48fff0d89a15b015be0f8f4d78a32bc198c06690aea219510cb48caa065b019c00d000d2604c3a15610ab28a9a02e80b7e820022da9096204b005bf2129020542da91ffe180345e582f1c16fc8d1f4348a349919540caf065b019840cd2065a0aea03e3d15be0b2631f506210b1a8237d1ffe1ad80d6e215b015be0f7f47c7a5f9035bc1af14657833180cd20d3f0d76a114908a295d44afa811180ca88c4b423c232a818140606043d0336c0ce0094a130f068202ac22a681536565a11be8c5a4663019a40cfc0d3f0229211452bea0636422303129191e047842430534869b25f7834e43ffc31f49a544d5d9a6f846fa31691ffe04ea04eb86a590f028eea423881464087c17500baca5e08195e0cc6033b019e00cfc0d3f0aa0a57d418948c4b4b0021490136e0636463f84d485b52316d1ffe05a602d202d380f909a8a063da1be11bec8d4703548377c1ad6104d448386a58352e9a7b433221999199c9a65465501964196c064e068f833981a760c4a4625a261d0c280b9f16fd1a0717f508df47ff813a813ae0781477525e082ea01759423c232bc148e645e18b48fff031f0699434f61a7c42750275c0f028eea4bc105d65195e0d3f34bd1a0734e50fff046f211b934ba88cb022d01e49142e1e321a76312e1ffe063e0d3683e3d33823dfe1ffe05a405a701f2134ca1a5d448386864826c31690cc88cce4655032d80d3c0d3b0afa985382002237d11bc846e44650231c08f090264417171f87ff83dfd1ffe1a1d0ce083e3d34809a0745358402418b686d4036c01be01bf4055c063da19310ad08b0a32c3040145b5a316d2ff218000d15a29ac2b708d4706d301b500db006f806fd0157018f6864c42b422b59161405de32b315d502382316d0d5c06d4036c01be00ab80c7b45fd22b590de48d4f036899718d0b059d03432180031f90d6646a395e982a805688d03a14f0d09c2598c0bc3ffc33820f8f42ce02d9932220dca4c042351c0da806d802ae18788c3e83ffc33fc0b261f3d15344463846e833225e00333433984c34237d18b48c5b47ff824bc335e85160535066c832a810dd03b32673d1efe99c107c7a1698169c0c7b46fb21aa41ad6104d4483828ec0a380eea43c625d402eb284a0023c232bc130e8674033b019f81a7e0ce64afa819640a688d3a05250593d18968c7f0c6d0fff07bfa17f11bbe86f246a38353c1acc0da6036a01b600df00dfa06e719c087ff998182ae011c118b68fff05b32321c122c0c7b4826a16400f90995507c7a44c432643ffc09d010dd0ecd0c5b47ff86675139c04e803c0a1d99203686e843752351c0d4c0d9e06f9829fd0a50195418f715f518951954332b0b6a469b234e919540659068f83398b94c3ffc1efe8c5b4cc22663d0b4c605a18b68fff07c7a65540f908b4a05a5831ed1be48d4a0372190e87ff865fc1f1e995502c807c8862da605908e085fc46efa1bc91a8e0d4f035701b500db006d102ae02b5914fe8926029411cf85b5231690ce08ce64655019641a3e069e069d02df92bea063646050c4b8200a36980da806d802ae02b5930f00568442b8aaa86578312d1a7e57d615b45fa618b68fff0637017f11bbe86f043792351c1a940d4f06b301b500db00dc7037401be00df806d106e70157020360f7f43b3213a032440a7f449783ffc32520b66459f0413530ec0a4f029303e3d0f028792456d0223812be04514ab48986823822d68092806444826a241c321a643a18b68fff028f0321c147c0eea45b3241352ea00b4e0b91182c8663019e00cfc0d3f0afa8580062542d9930224e8a0cd8123a0b2016b21ffe05a403e4230780f189902046f211b9116e08c70465102683322333919540cb6034f034ecc3d416705b3428dc53fc3ffc300698f3428205ff9311e05090ecd17fe47ff81784305c188f03b3213a03124892b0533829682e448ccf4334219a519ac8caa032b032bc196c06700340034d80d440691035002619130e98d242750275c0f02975e1dd50fff0c5f2631c31940f9e4c50a5d400a3c3baa16d68bd602f405ca837421ba91a8e06a606e501ad01be60b674b2a85b485b5a3ffc31580f9e45eb017a00b9486e843752351c0d4c0d9e06e501ad01be60a7f45b3a60082da42da918b498a1431f018d921c40b6742d1062810bb40bb70c9317770bf9040045b523ffc2b2c8b7e442582e7c0ba00c4b45572163015b407c842d20f8f87ff8614431003e7a203684ec037421ba91a8e06a606cf037280d680df30c0002d9d0b6896550c010a7f8274061f114f610c23001182a0c3a05fc8afa985c86a38d6685b5a2ee82b4411c1124c2b5a1ffe04ea04eb81e051dd497e40baca3e3d195e0d3f0afa85f642f04185c05b3a37291a8e06ae036a01b600ab80ad648e7a2218b77c316918b68fff02d30169018f687c8431f016300c6c8c2618950b6b47ff82f6817ac05e803b32172909d006e843752351c0d4c0d9e06e501ad01be6180005b3a16d10b4416550c010606014fe8f8f427502b680f02888e0228a5f11198c8a9a054d832bcacb429dc0a7860522fc83e3e0ca8102a18b68fff06efa1bc91a8e0d4f06b301be01b9c0b6742da260601f1e8ada0bf481f2116960b4a2caf17eb18b7094716fd0c7b480486f88bfc05fc82da219111b968d4a0df906c20360980986a3835281afc0d8604cf09ae85b5a2f790b9486ee46a386e887ff8f7f82382596462dc1260093241362f868498024c829ec209a95d51acd06f246a7837380b68859c2eef15f5189708de4237222dc08b408c6023210268b250dce85a701698b2bc15300b181581422302d18be245d402f7c5d66163c08ba11bd06644665a32a8195e0654066783318aea45d402eb297a846578cda8465830ac0a98046e42c22199119541a3210cc3dfe0802889a04e52271d10ac225e1ffe08860447027283c0c3ffcbddc316d0bf48ddf437925df0bba455a0bcac2f1c17962dfa08a28661465501a101a16055a15950b6b46e521b991a8e06a60374037b80b94860a0c5906704205232a832a42d2c826c237d1ffe06f846fb2351c0d520dca06b582d9d0b4405a405a701f21209a8907023c2291c111608c7091d08df456d0114508a484462a7d0caa0d010400468fa1a451a4c8caa0657832d80cc8065a023721029108c04622a830d36469d232a80cb20d1f0673175e83792353c1b9c059c0b69154b0de30c5b46efa1bc91a8e0d4f06b301be01b9c0c7b45b3a16d1169e0b3a209b0c5746f721a980de217ea16d68c5b462ba18b10c300c17060d15e4860d05ca85b52261d130c84a202588b7e8200232b80ce406910b96a5878130e89864250974482002333d0cd297284b8fa32a8195e0bc60250819c0195c098644b3840a8b9fa32bc0cd217222e750672034885cb52c3c04b1130d0cc6033481a202e28888b0663019e00cfc0688069f855052bea0a472dff0b6a433901a442c3c15ab16fd0b6a4334a5c7d195e04a203488b7e846fa1258125c11e2199e86694655032bc0ce006910b0f09878250013c50982895f13b708df43ff03ff81ffe1541423c22238087c5aa21414052104af826190ce08caa0679033dc13b413ea2aae1be219dc8caa0ce116b318b708df462d21ff81ffc0fff029a214680a320636423c2222c113c8451426802b6d0bf026fa091855061ffe16351f3d0fe742f307c68705228dcb43c13804cf458c83f3454f826a4100111be843e043d856f023c417292baa1ba20b4c11ca23c9168d0bf50b6b462da17292d488d4706b301be020248c7b4373230b80d4c0dee18af040145b5a2cec17f68ddf43782351c1a9406e806ad836b80df816bc02e5212e81054883b02100ac685b5a2268095205d405d5025380c888ac6451f044285b3a16d1169c05a6059d8598463dc18302e5430b8b38c1a980dcc58aa09d42fea15b6114a0d6806e6205d0d4706e5162a820022da9178e0bcb043382df91a3e8d264655032d80cc20670067501968098284b00205221ec113c89b609a509160b690c160c8906f1480ca1a981bdc59c217f696720da30401423821ff808720876071ba382913ae0bfb4b1e04d884eb8bfb82382316d0ffc0b2e07e323bbd0b6889d706e722fed1a9e1bca182c31ee16d68c5b4300818b07f3c275c3b94351c6f5c316d1b948dcf46a381aa40df006d2063da147853fc11c10df08df646a381aa41b940d6b2c8b059e120d0494064b84135167c31ee08e08c5b46438245818f68b4f209b08df4250026992c9026aa0da28d4f03790bfa8b1d099b86b303738120c859e0b6906f846a38ddf849f812801c1489af45fda36191a941bc2148e54fa0ed285e60f850eca42f30f5b87ff81d990bcc3dfe0ed085e60f830ec642f30f3786a506b9859b846a02da4309831b42cdc2da42cdc0da485b443548dcf8afaa563869fc2cdc0de490ec0b690444137f04b408150b6a45e302f285bf4347d0d248caa032c819e819e609db09e30caa1a3f0b6a42f1017905bf4100111be8c5a4523829580a481541423c218d9088809b702cc810f8081484d24417090e846fa31690a688519028d011e10c6c888b03230227909a026fa2b3c316a1a8e1be208008b6a42f10179010be043105bf210291a4c8cb60cb50ddf17f7101917f50d7b435301bc45fd431ed0b948df3435306ea8200a2dad1274093b2a19088b113d0d7b435301bc45fdc2fed2b7e2afa1a8c8d472b710400446fa2b682b3804514229211180814887a08f1114a18f70400446fa10d810dc227a08e08c5b45138145053fc2cec17f685614a4e86f08527018703264222c08148a9e0467042686ef8bfa8266254b4264c100516d68fff054382a28157e3d7a1d0c84ec211706591a0d06591a7504a2130f063643270146829a412984154316919ee867c4655019581a6c0d3e06252326c851c1110acd42b68111411460ffc0674033c01a60ab04100116d48cae033901a440814898742520b7e8657869186a321a911a9c8d4706a50353c1b3c0d9706c7029fd13fe8a3709dd0ada02a6055e11114045142ac23319195e1a0a2ac431ee080088df456d015300ab086804341232a8195e065406678331808148478443d04528339232bc66342268187e89fe025b0113049542cec5b3417984c345504133409ba426f214905f94316d0df00dfa2a570b6746a38dca862da164816ce954e46e5230bc1a8e06f818f70b67462ba1b990d4c37ba18b686ec46ed2351c1a9406f8037b031ed0c3018aa11be8cc603349536821f0478846fa199119968caa06578333c198c0478421f089e82002237d11bc846e445b0117011944082085020aa089024aa0c9831ee08c811ba16d68bbe061fa25f90894092a45858ad782382316d0ffc14dc4513814500e140e5707a7a23d8235011aa059b95088200a2fe91bbe86f146a381a981a8c0d7b0922899785fd213250de286a61af70b6642d8214f021ba540a240e14610991040145b5a2fe91bbe86f04378a1bc91a8e0d4a03530353c1a8c06ae03740356c1b5c06ac06bd81b4429cc05ca4a74020a928b80997441b84c9825d0481c4cbc2dad113414e242549058844d0132509989461021a22a588584100508e08b6b43ff048040fe00e36071b81cf01cf4075a07a701ee80fc40fc603f604cf828ae9461059b851f4291c082a4a48851700b9484a9054b052cd0a78053805b3237291b968d4706a5035981adc0906443f8117848bc52812914847042f6051b0120c8d6646b3a351c1a940dca06d3837a81bf605b042c81467869da2379196c333a08e094764a4e148b86a50dae862da35991ad68d470354837281bee0df605b3231ed0a744e8a08e086ae499d8d5e82382351928f4352e28d8241a080284704a410241921808dca46a383518a3f410050d6886a606a5851d8415411c10dd086ea46a381a981b9406b4266f0401423822a5828d8090646b32351c0d7806d6099f84cc8860221fc1b968d4a06d70ac6844d02aa815ae88964271012d88f1c100510b4085615af0caf0cd309de13d70b6b444d025bc177e089615af141f092f22cdc080284704a23824191acc86b446a381a980d780dca06a582d990a78491e08028b6b424c843011b948dcb43732493d1a8e0d4a03530143014360a1e0535814e01a8c0d7e037401bd00df00dfa06b701ae41b0c06fc06bd850a8244e172a08028b6b462da2dfc2408082a4903813290ba8064408d08c7b8200a2dad0bc21336458b04e7d120e049902cf043011b948dcb43732373d1a8e0d4a035301aa41a8c06ae06bf0361c1b160d96036701ba00de806f806fd035b81b0c0dae037e035ec0da413ca09fb22e98268804c84903882a8200a2dad0ffc05ca42ee02ee80bd40f8a493fa2b5d0fe48a6a044304f2c105484220903810a8089204c8478724a15139c0a4e07972141810cc092f09e6a237d0ffc043c0220822790ef4866149c1832a808dc8ccf04630478848ba2bcc563421fc98a4100516d68c5b43ff022680a08050c050f029ac0a70098e0797224bc2742064c063da4e880b948bba07c522b5d10cc088609d6820a9112c887f04e3a136426741ff808440449078722678139c07fe04d701de90b20138326a712c916d70b6b42ee11a08238224191acc8d67435a235a91ad68d4706a501a981a9e06a9035e01b080dac0dca06fb835780d880d9706fd8352c0dd406c106fb04e110a78415626f641560cc88ccb4655032bc0ca80cc60822221ec44f4100516d68c5b43ff024ac14dc053a05af04d45240e04c845d3017290bb80bba02f503e290c980ad743f92219818f688860224810a8142c0f0e4503027381e5c87fe032222bc8158c843c044f23319195e0590066583ed9119611ba08028b6b444d020a9268805ca45dd02b5d112c89c7426721100094c136608028b6b45d3017480990841a158d0470436c21b651a8e0d4a06e50359c2180241a08e092ff498804cb8120c8d6646a3837288a5c2dad0932059e0860221fc20680dca46e5a1b991b9e8d4706a501a980d5206f806fd035b81b5c0d7b036904c5114d4127f42ee017290ba42b1a0802921d048ba20d82644100508e0853c029c02d9d1b948dcb46a3835281acc0d6e06d7024190b3c087f048ba20fc5634100508e08b6b43ff049ec120c849902cf0430120680dca46e5a1b991b9e8d4706a501a980d520d4606c5836580d9c0dbf037c037e81b5c0dbb037e035ec0da4082a490384ac10a08050c050d8287814d60538079723c790fe4892f0967a17700b9485d102e9120985b5a316d0c980c7b4964017290ba2191208028b6a45b5a1ff80bac0bba07c522b5d10cc0b1f0215016241f6c88cb0615811b90cc88cce4655032d81a3e0d3b05bf2303c3124100516d48b6b43ff01321174c05ca42eb01770177405ea07c522b5d0fe484490215016241f6c892f043302c7c142c127f4290029a8250a8a4e07972232c1856046e43322333919540cb60679033dc1a3e0d3b04fb22df90c488c0f13b50c5b463da14a90a0484ee427a0644862da29fd0c980a3e18f7040145b5a316d1acc8d67435a235ad1a8e0d4a035301aa40d780dca06fd8352c0dd40df602d822d9d10548b3b0537014f0240e0c7b426421931174c05dc0b95040142382490c249e10c00483235991ace86b446a3835280d4c06bc036c8352c923c10051b9486e646a381a981a8c06d806bd8265d09929207041b882a8200a11c116d68a1b029e014e016ce903406e52372d0dcc8d4706a501a981a8c0d6606bf01b601adc06b906c3036b81b760d7b04832167824268b7f091101329240e082a443f908c8200a487410548552090d0ad78200a21fc107c245e080288160224812b9133c044109b1057215ef0401423822dad0b94920404152481c09948baa02ea02b1909122bfa0802884e02148ad78200a12a410fe423608028470462da2268225011a80860046a820a811ca086e82fe91bbe86f146a381a981a8c06ae06b301ab01af611e402d822d9d165c053c04832265d0818474223c44156187e193208028a6e029e0265d0992883708eb21368139691494224839b84154100508e0889a08e7a2ad8120c881e08690401444d015a115ac8857112d0401423822dad18b691a24597016601cdc05b042b422b5910ae0bbf08dd846bc5fd4100516d68ddf43782351c1a940d460374036b8105485ca454b0abe880da1ba51a940da702c80aaa836c2449836cc37291b9c8d4706a781ba00de4448a21ba467a0c988590187f0cb61a770401423822dad18b6889a05fd2377d0de086f143792351c1a9406a606a781ab81aec0d9606d301b600dd006f4037c037e821ec8d5b06cd836b80df806ac06bd81b441b9c0456045701030103c047a08a5a45a816cc853a029e043ec086804cc444b0459415ae8c7b45df819110ba8172a18b68b5e059d831ed22b60b6b444d0225815ae8bbf0555225f91614050c05270501844d025bc096c052803262454d143c043420e1089a061fa2c2808680ad742b4241c1157642ae166e16c2149c29fe227c840145b5a151015140eff486da15a1225486da43548d8a888ca12602242100846a381ba020360bfa43792353c1b9c415615ae842c12550b6b456b215a1089005de05850aaa82ef056882250293c4e5c361d0d888d4706a50377c0dd2101b17f5040145b5a12781d16844a0527827292012361e22280e4e0745843d91a8e43e6080284704875843e51a8e06e8087b2406c0818081e023d02fe90de086f14379235280d4c0d4f06ad836b80d580d7b06e7043ec82ac25382e542268086841820dac0ddf086f8bfa8238235980dd00906480d812640b3c0bfa45b321bc91a9e373a08e08e4608042351c1acc0906424c8167816cc8dce46a781bc82fe4433421b6101b480486e88200a11c116d68544054501cb80ad090c2036c224191a8e049902cf037285b34100516d68b5a02fe2377d1a8e06e8080da2a1c15142afa218215a22012359a0b4c31ee0932059e16cd04014238210480874087702070406d0dd28d4a06d381b6420a8856a42d20aaa8200a133114fe841a05af0ac6829e02cdc16cc8acf157d0470462da14501456271e0c9c18da0882245e16d6850c08390183815e405ca455f22b382f04199113ee8caa19ef040145b5a12e4097005ca441522e9c10fe2b1a0c1c191209948836122f040145b5a22681274093b040d0207c0868132a08028b6b44b7025bc105485ca443f82a585634100516d684c944cba1750106e05ca4415215482f04313861f4414053fc2dad18b6889a04cba133112de05ca44a702ea809500442056322cec18f68a3f02940a7f85b5a22680a780b5e04cba133112de05ca44a702ea808842b1a166e2d9a08028470421d021dc56b41325138e89ab099d047047ff8387c0e62241a0a5031ee08e08f3e038883998483410010ffc075a03dd040a880c840d020362fee0ffc0fff04eb813b00ee28ec6426a21349094417da0dd086ea46a381a981b9406b406f9901282002237d1ffc0eab07a303dac1f764082080088df47ff81d381e7407ae023c210290cd28caf195d061416fd0b6b42f4900786efa1bc91a8e0d4f06b301be01b9c0470462da2d9d0b688b3b02cf031ed169e241a1a8c8d4706ef85fc85eb85ca82002237d0ca80ccf020521e601ecc11e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21523 25618 == neg 8 ||| neg 12 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| pos 118 ||| pos 119 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| pos 118 ||| pos 119) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21523 25618 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 10 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| pos 118 ||| pos 119)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b118 : f 118 = false) (b119 : f 119 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 152, 193, 200, 213, 236, 238] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| pos 118 ||| pos 119).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b76 b96 b100 b106 b118 b119
