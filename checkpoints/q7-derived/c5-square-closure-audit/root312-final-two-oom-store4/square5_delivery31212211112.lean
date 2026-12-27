import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 33538124849165))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 1433647))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987297813)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 57730333810761) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233316286277107722) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 113813212455051) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 130306960629901))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 132506252353741))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400518164) (leaf 119311307530389))) (.fork (leaf 134704470319253) (.fork (leaf 134705007239381) (leaf 134704738771141)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804250415315) (.fork (leaf 119311441748119) (leaf 135804250415303)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 135804653068499) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 142662397308512430458470552)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025179297))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 1941613))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 149916247450678124604948656))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 136905775456473) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 68727732084845))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 70927023825007))) (.fork (leaf 70927023824991) (.fork (leaf 69827243729007) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4276487) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (.fork (leaf 4292879) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4276581) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 117657945423896) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 117659287601196)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 131955220676686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5117b8c2d446ee31f8113b8c544c76e314f915b8c5a4466e3174311b8c7bd410693d7186008b5c62b2235718eea895c63faa39718ad085a4252e30c0118b8c21c442e31ead1f38c248c5ce339b11b38c5e344ce30c4d1d38c2cb454e31dd51938c7f5444e315a11e38c217458e324711a38c81c43af924718f568e1c63d7628718be58c1c63c763b409038c8c047f63093b17d8c20ac6f630b9b13d8c223415293bb18f2d8aec66122095a99d8c7f6c47630a3b1ed8c5f2c5b631e2b1ad8c78ec4b631dbb1b884e6c610e229b184918c6c65c6221b18e6e8fac62bba2eb191808dac63c7626b1849d8eac62a762ab18be58cac6105622b185158f2c63fb62cb186558d2c616d624b1848d8e2c6173628b184ad8c2c610f620b1847d8fcc62f562f318ebd8dcc6157a27318b318ecc650422b318b048ccc661a223319c988f4c62ed22d3184128d4c62a262531844685d0a72630c011498c21c462631d511098c2d447c631f811d684b8c6180236318438898c612463a318ebe8a8c63d7632318add888c63b763c318be58b0c6145634318f15890c6115638318eb58a0c63c3630318ecd880c63cb63fd18f1d8bf4612f637d1987089f462e563bd18fb58af46147633d18ea888f4616a23dd18ac08b7463f0235d198688974643a239d184568a74645c231d19d6889b0243a31ead1f68c248c5da30b4d1b68c598c4da327411d68c7ab455a315911968c5a4445a308351e68c217459a30a951a68c57a449a31ef51c68c741451a317c5057c4c346129a0b2c9068cd5447ea30c0117a8c7ab46ea30ae513a8c5b9476a3098f15a8cec8466a31dd511a8cd2447aa31d5b16a8c54ac17d535519b08895462d92395193888a5466f2231518be5885463c763e5191808b9463afa36518edd899463c563a51851d8ad0254a308351928c2e842e9122518f568f1463faa2c518eea8d146112224518bce8e1463dea0a949428c7ab460a308bd1028c79547f231eed17c8c5e743ba93791843889e4612463b918fed8ae463d763391845688e463afa3d9185a68b6463caa35918e6e8964646023991849d8a6462a76319184158864614563e9185cd8ba4612b63691847d89a463af63a918fea8aa463baa32918b3188a4611223c918aa48b2467a820a949a48c2a4449231fc50fec4e2462bd628918ef58c2462f96209184158fc463d762f11849d8dc4646021d7c9388c300476231ead1588c20a466231d571188c2a447a231fc51688c5f646a2315eb1288c2fac722317cb1488c54ac62231fdb1088c756c7c2308ad1708c79543fa936118600898463d5a3a119ff08a84612f632118ebd888462f963c1185158b0463d7634118a9d890463afa381191808a0461052301186138804660c21d569ff0caf845fc31d271bf0c755c4fc330e11df0c5f2c71c12be186008cf865ac223e19c708f7862f962de18f1d8d78661c225e191808e7862b0229e18fc08c7863afa21e18add8fb863b762ee185158db863c5626e18b958eb863ed62ae1851d8cb86568222e18ac88f3863ac23f409670c248c69c30abd1270c7af45e4138e18f5d8a38653421d7c9870c21c441c31dab1fb0c78ec5ec316091bb0c8c044ec31ec91db0c5d3456c31d7d19b0c22b446c31dbb1eb0c78ac14752d6186008d5863d5a256184918e5861052296186138c5864cc221618be58f9862bd62e618eec8d986104a26c09330c21c474c309231530c7f6c64c30abd1130c598c78c308251630c776468c31deb1230c20ac70c30bab1430ccd042c11306184388818612f63fa18abd8be862ef637a18be589e8610563ba18a958ae863fb633a18ef588e8610d63da18eec8b6862c1235a18ed28c0824b431d931cd0c734c172129a184388c686124621a19b108fa8676422ea191808da863c7626a1849d8ea862a762aa18be58ca86105622a185158f2863fb62ca18ef58d2862f5624a185758e286668228a18b048c286157a20a18f5e8fc863a4e2f218b318dc861532272184128776276430c011590c21c466431ead1190c2b947a4316e51690c769c6a431dd51290c988472431e5b1490c5824624317cb1090c7b247c43174d1710c7f6c1159362192108248a4c4309231d10c2eac5443086b1910c20ac4443152b1e10c256c5843177b1a10c775448430abd1c10c5f342cc528218f648c0862e9a08ac9010c30047f83087117e0c79046f831ce113e0c5b847783178115e0c8c046783093b11e0c20ac7b830b9b16e0c256c6b832d4112e0c5f54738315cd054a4a70610e231c18491887063b0a3ec18bc2877625d831d930ae94db062e2609a29360c2af42cc53ac1858c8ab062b8215889960c300445831ead1e60c7464598317191a60c5c7449831dc11c60c7bb451830b411860c7c5418b920c194a082d927e831ead17a0c59946e83171913a0c23a4768308bd0f764ad06129a08ac99a0c7b2446831d4d04564f5063dea151296a0c30046a83087112a0c7384728316e10fea4a5063a3231418eec8850614b20a989f20c21c45c831fff1b20c561c4c8308670b044e906104a16629520c21c4648309af1120c2e1c78830a670b044b10612ee34418f56891063dba38418aeb8a10615de1eec9820c200440830bff1fc0c32dc5f030b1f0b404de0617fe27818fff8ee0616722b818b9c8ce0617ee2381863b8f60610b22d8185cc8d60612520b3c92c0c78ec7303153b14c0c5f2c63030a2b10c0c7f6c7d0317ab1740c75ec7c013681840089a063f623a818bff8aa062a6e32818fd788a06143e3c81845f8dc0259031d3d1a40c7af44903085905fb4e206100228818fd88c2063ffe20818eeb8fc06155e2f018b778dc0611e227018b408ec0614662b01842987e4a66031e830ab648c063d5a3d018e6e8f0025a031ebb1a80c76ec4a0317cb1c80c78ac52031dab1880c25ec42030a3b1f00c21c45c0309231b00c32b44c030aad1d00c2d345403174d1900c598c4403082d0b044f0063dba1eec9600c200468031fb11200c564c700308331400c5a0460031d2f1000c5fbc11e1) (ReplayFast.packedGroup 6 0x871133cc582474f31dab153cc2eac64f317ab113cc7eac78f3086b163cc5f2c68f3082b123cc28ac70f31e2b143cc54ac60f3096b103cc5dac7f730c1b17dcc7f6c6f730cab13dcc77ac7773091b15dcc23ec67731feb11dcc54ec7b7316eb16dcc5dec6b7339b912dcc5994568139b99c5c8ad0253731ead18dcc56444373159d1f5cc76745d7315131b5cc20d44d7308250b484eae62ba62ab985e98cae63b2622b984298f2e62b262cb98b698d2e6608224b98af082e4271730c01145cc7ab461730923105cc2ffc7e731f49179cc76946e730865139cc5e5c767339d9159cc7a0466733b89119cc54647a73091d169cc7bb46a73159d129cc767472730add149cc297c62731513109cc20d47c7309ff171cc25846c731663131cc324474731ea1151cc24146473164f111cc7be478731e2f161cc2ae468730cc5121cc76f4707314e3141cc2ea4607316b9101cc59e47fb31f5117ecc5ec46fb3088d13ecc574c77b31d3f15ecc764c67b3153111ecc560c7bb31e7316ecc5dcc6bb31f390bbc497662a620bb09cecc7ab453b3092318ecc56446b3121d98b0e87ab27db30871176cc796c6db3095b136cc5f2c75b3082b156cc7f6c65b30bab116cca0842c113cd986008b36610e234d99d4c893663d0238d99c2c8a3666eb230d98b04883663b563f598be58bd663fb630d09bacc7ab44eb31ec91dacc5d3456b3282119acc7f8446b325811eacc7f6c5ab3083b1aacc30ec4ab3163b1cacc5f2c52b3082b18acc28ac42b3152b1f2cc25ec5cb31f7b1b2cc29ac4cb31f6b1d2cc266c54b33c59192cc7a9444b3281912d44f16618022c599f248d1662b1224598ae08546270b31ead142cc248c60b31591102cc59947f3309a517ccc32b46f33258113ccc7f6c773317cb15ccc22ac673314eb11ccc57ac7b33097b16ccc7dec6b33161d12ccc7bb47333159d14ccc76746333151310ccc20d47d331663174cc5a446d331dbd134cc2a643bb13a9986008aa6610e232998f5688a6617fe3c9990d48b2662c1234998f64892662e9a389994108a2664b0230998fed8826610763f19861d8bc662c7637198be589c6610563b1985158ac662a56331985e588c662fd63d198f0d8b4663e3635198b6d8946612f639198fbd8a46614d631198fb58846613363e1985a08b866771236199674898662bf23a198e828a8662e0a32198442888663c5e3c198b678b0662f2e341984ff8906615923819980c8a0662b3a3fe8980cc7ab440332fe91ff4c58743dd92fe986008dfa62d5a27e98f568efa617fe2be98f8e8cfa63b3a23e9852f8f7a6106a2de984b08d7a63e1a25e98f508e7a6181a29e98e9f8c7a62a6221e98ac18fba617622ee98ae98dba63fa626e98ec98eba63ca62ae98f458cba6159622e98ab68f3a62ffa1ec29674c300469d316ad1274c7ab471d30bff1474c546461d3091d1074c7bb47ed31f1d17b4c56746ed31d9d13b4c2b7476d30a5f15b4c20d466d31dd511b4c27fc7ad30c9116b4c7a846ad30c0d12b4c5e5c72d31d3f14b4c2b2462d3096110b4c7c347cd309051734c96a46cd308c51334c7a9474d333a91534c5f1464d31e2f1134c54c478d315831634c2ec468d315d31234c7f4c70d31d931434c794c60d31e731034c5dcc7f531e8b17d4c2b2c6f53177913d4c55b477531ec315d4c5ff43e7133a9851288ea62df23da9865c8b6a62f7235a984aa856224b5309231cd4c2d945353151318d4c5d142cc521a986008faa63d5a2ea984918daa63b5626a985d58eaa62f562aa984358caa62f9622a984158f2a614562ca98a958d2a62ed624a98fed8e2a611f628a986158c2a62a7620a98bbd8fca6165a2f2986568dca61682272985a68eca63b4a2b298b328cca6771223298b318f4a62a322d298a898d4a6123a25298ace87bb272530c011494c21c4625323c91094c90a47c5328211714c58246c531dab1314c2eac745317ab1514c5f2c6453082b1114c28ac7853176b1614c256c68530c2b13e4490a6180238298fed8a0a6187630298be5880a614563fc985e58bf263cb637c98fb589f262e323bc98e8c8af26771233c98ee082d0247930c011ee4c21c45b931ead1ae4c5c144b9308851ce4c5994539317a518e4c32b4439325811f64c7f6c5d93083b1b64c30ec4d9317cb1d64c20ac55930a2b1964c2f2c45931dab1e64c796c59930b5b1a64c5cec4993097b1c64c29ac5193156b1864c536c419317bb1fa4c7dac5e9316091ba4c5d344e9328491da4c75b45693354919a4c2c6446933b891ea4c2d045a931fe115604d526180225499f248e526168229498f8a8c5263baa21499324831727c930c011724c7f846c9308210ac44992618023a4984918a9263d02324985d4889263b7a3c498b2a8b1262cc634498f81891262c8638498b9a821d250930c011824c7ab440931eed1fc4c8e245f130b411bc4cee244f131d1d058c4ee2618022b8984508ce262d42083491c4c30047b1309a916c4c7f847581358986008962610e2398984918a6262b2231899c488862667623e8994108ba267762368996a089a2652e23a899c048aa263afa32898f5d88a262b763c898be58b2261456348985e589226115638898ed58a2262e5630898fb58822646123f0985968bc26195a37098bc689c262cca3b098b048ac262e3233098ac08902246132d0915a04f4262e8615129684c30046a131da51284c5994721317191484c746462131dc11084ca8247c131d591704c7f646c1320d11304c324474130b6705a04a826180232098438888262b223c099eb88b0263f2a34098b04890263f021d609c04c7374501315dd1804c8c044013093b1ff8c54ec5fe3082b1bf8c28ac4fe30cab1df8c246c57e3087b19f8c23ec47e317ab1ef8c2bac5be31d7b1af8c2af44be31ebd1cf8c2a6453e33ef118f8c2cb443e32af104564fbc610e22ef184918dbc62f1a26f18f2a8ebc659c23d709578c300465e308711178c248c79e315911678c769469e316651278c776471e33d711478c7e5461e316091078c598c7ee3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bb585d48ced62d7223b584468f6d63a862db58ed78d6d639f225b58ae78e6d6198a29b58a988c6d62b0621b585d88fad62ba62eb58ec98f7626d6b0c01135ac5644756b1e81155ac5a44656b27b1041a48ad618023cb58f568b2d63afa34b58f5d892d62b7638b58be58a2d6145630b585e5882d611563f358f1d8bcd63ed63735845e89cd63dda3b35969a8acd616823335965288cd62e323d358ee0874625a6b0ae91a9acee242e31253586008e4d610e229358f568c4d617fe21359ac48f8d62dfe2e358fa38d8d6118e26358b738e8d63dce2a35865b8c8d612de2235858f8f0d62b7e2c358edf8d0d62efe24359f6c8e0d6414a28358bd48c0d64d4a203584a68ff56542a2fd593ca8df56168227d59fca8ef56594a2bd58f768cf56135223d58ff28f75655aa2dd58b328d7562f4a25d584568e7563fb629d5841d8c7562f9621d584158fb563b562ed585358db562c1226d58ff08eb563ba21588956ac300465ab0871116ac7ab479ab0bff166acce5469ab21d9126acd95471ab1609146aca08461ab1fdb106ac20ec7eab0c3b17aac54746eab17cb13aac20ac76ab0a2b15aac766c66ab1fbb11aac7dec7aab14db16aac7dac6aab1f1912aac570472ab0a5f14aacf95462ab386510aac583463293e5594d28b956111a09749b2ac2ffc4cab1dab1d2ac2eac54ab17cb192ac20ac44ab1fdb1e2ac2e6c58ab087b1a2ac23ec48ab0b2d1c2ac583450ab0a5f182acc65440ab088d14d24fe5610e22f9584558de564db20caa93cac21c4772b0bcb15cacf05418553395843888e5612463d95904a8b6562c1235959410896563fb639958be58a65612f6271498cac3004432b08711f4ac2ffc5d2b38651b4ac2a344d2b1d3f1d4ac5e5c552b0ac9194ac2584452b3b151e4ac8254592b16091a4aca084492b1fdb1c4ac5f2c512b0bcb184acd3941681209584918fc5610d62f158a958dc562ef6271584de8598a762b0c01158ac21c4662b2915118ac58247a2b2821168ac7f6c6a2b17cb128ac2f2c722b1f7b1d0a4a4561802311585d5884562f563e1584158b85614563615847d8985618563a159c0a82d02542b0871190ac78ec442b153b1e0ac5f2c582b0a2b1a0ac7f6c482b17ab116c4e0561802281584388c0563d5a201585ff8ff9669ca2fe58b048df963b5627e585d58ef962f962be584158cf962ed623e5860d8f7963fb62de585cd8d7963e3225e584568e796152a29e58ae08c7963b4a21e584328fb96106a2ee58a898db962c2226e58ade8eb962a3a2ae58fc18cb962e1e22e584bc8f3963c5e2ce5851c8899269cb0c011272c2ffc71cb15911472c7b2461cb28211072c7f847ecb1fdb17b2c20ec6ecb0c3b13b2c5f2c76cb082b15b2c28ac66cb08ab11b2c766c7acb0a6b16b2c7dac6acb0a9512b2c7c6472cb083514b2c56f462cb15c110b2c58447ccb16911732c5c3c6ccb15891332c5da474cb0a391532c251464cb1e2f1132c5b3c78cb1df91632c54c468cb0bb11232cb6942ba538658f568a196165a30658fed8819618763fa58be58be96145637a5845589e963c763ba58b3d8ae96594a33a58f7688e9613ba3da58a8e8588a5b4b3ab91ad2c764c4b4b15151cd2c554c3e4129a58ac88c696152a21a5841a8fa962d222ea584ec8da962ed23d089352c3004754b17a11552c2684106932a58f5288a962f8a3ca5855c831e2594b1ead1a52c5644494b08e91c52c2174514b1691041a4c2963eaa0a209052cd5147e4b39291792c58346e4b094d1392c3004764b08711592cf894664b16091192c76ac7a4b17ab1692c5f2c6a4b0a2b1292c5dac724b1fdb1492c30ac624b08ad1092c59944f913e2586008b8963d5a362585ff898963d923a2594108a8963fb63225841d8889618763c2592148b0962f963425841589096145638258afc8a0963a0a30258b82880962f4a3fc585e58bf163c7637c584bd89f1614d63bc58ab58af163ed633c58f1788f162f2e3dc585648b7167a8a35c58f76897163e3a39c590e28a7163fc231c59f248eb02438b0c011f62c248c5d8b0bff1b62c2d044d8b3b891d62c7c54558b0b191962c20d4458b0ba91e62c5844598b0c911a62c7a64498b0c111c62c593c518b15891862c30e4418b0cc51fa2c7d445e8b1dbd1ba2c598c4e8b0a5f1da2c578c568b096119a2cd014468b2ec10bd84f51618022d459fc487ab26a8b0a5d12a2cf364728b160d14a2cd9e4628b1e0910a2c7b247c8b174d1722ca0846c8b1fdb1322c20ec748b0c3b1522c58ec648b17cb1122c20ac788b0a2b1622c54ac688b0bcb1222c22ac708b14eb1422c57ac608b17eb1022c786c7f0b1f1b17c2c78ec6f0b1fbb13c2c25ec770b1f7b15c2c29ac670b16bb11c2c7dac7b0b099b16c2cc7e46b0b21d912c2c3004730b1ead14c2c248c630b0bff10c2c7bb47d0b1f1d1742c56746d0b1d9d1342c2b74750b0a5f1542c96a4650b08351142c7754790b09ff1642c2314690b1ea51242c5844710b29f91442c2d04610b16211042cee247e0b1ea11782c32446e0b15191382c593c760b33a91582c30e4660b15e31182c568c7a0b17c51682c78bc6a0b1ff91282cc414720b3e051482c2b242f2d310585ff8841612c217969f02c2ffc5c0b3ff91b02c56244c0b1f511d02c2ef4540b1e991902cd014440b1d931e02c574c580b17b10bcb4d01617fe24058ed98e01618e628058f258c01611322005853e82b627ff31fb117fcc2ffc6ff31ee113fcc304477f30b9115fcc5c3c67f31cd311fcceae47bf3179716fcc764c6bf30bb112fcc20cc73f30a3104784a7e63fc23c5898fcc7ab443f309231f7cc2ffc5df315911b7cc57e44df31d051d7cc221455f309a5197cc5e9445f317971e7cc2b2459f33e791a7cc544c49f316631c7cc876451f31eed187cc767441f30a5f1fbcc20d45ef31dd51bbcc25844ef316111dbccba6456f30bff19bcc588446f30c911ebcc593c5af30c391abcc25544af31dbd1cbcc562452f3170f18bcc7d4442f33ab90bd84f9e63d5a2e798ace894c26cf3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab1e1ec25ec587b0a3b1a1ec5824487b16631c1ec20b41959283d84918c0f63d76203d8add8ff763b762fdd8be58df76145627dd8f158ef7612f62bdd8b3d8cf763d3623dd851d8f7762c462ddd85b28d776195a25dd85568e776122629dd8e718598a63bb355d1360487762b763edd96808bb76145636dd8b3d8d3724dbb1ebd0bfb4eb7617fe2add96ce8231a65bb0bff116ec76fc79bb1ebd0a874b376140616629a6ec7ab449bb09231c6ec53f451bb16230eff4c3763d5a20dd8a9e8248a7ebb17cb063d4bd761246375d8fed89d762c763b5d8be58ad762a56335d84bd88d7613363d5d8b318b576168a0b649aaec21c44abb097b1caec5dec52bb17cb18aec54ac42bb1fdb1f2ec21ac57392e5d8ba6858226cbb0b49132ec244c74bb3e41152ec7d342cc5325d84388897612463c5d84f18b1761312345d8b3189176105a3e409c2ec54ec3dd9285d8fd88c1762c52205d8bcc8fe76773a0c5897cec7a6c6f3b1e2b13cec76ec3af93b9d9ace83262573b160919cec5d341559239d84bd8f6762f961eba96cec7af4180d359d8f628d6324b3b1f771ccec5d742f3d299d8f3b8c6762eba0aee90cec7ffc7d3b1577174ec5d74133d369d8bbb89a762eba0b9e9d4ec31dc553b175d04574ca76129a229d99d882ab2793b1663164ec21ac693b152b0bbd49276129a0aac9c4ec21c4513b17ab184ec5c6c413b169b1f8ec58245e3b0b491b8ec7af44e3b1f4505b24ec76129a2b1d84cd8cc76155a231d8a95858ea7a3b094d168ec76ec6a3b3d61055649476122216d89c8ec5ab4523b1e5d188ec75742ad9211d8ec987a2a7c3b16ad170ec59746c3b155d0ab64987610023a1d8fd88a8763c46321d8f62888762c4a3c1d84e28b076471a341d8478890761346381d84888a0762eb2301d8526880763bc23fed8b408bfb6173237ed866087c224fdb1fb11df6c788c57db16a519f6c291447db16451ef6c23c45bdb09a31af6c74444bdb17e31cf6c2e4453db0999056c4c7b64a5a1e2290f6c5f2c12f53eed84008bbb62d5a36ed8b2e89bb62aba3aed86308abb62cc232ed8ab688bb62d023ced85c58b3b63ca616529a76cb4043af924ed8fb58e3b6145628ed8add875f261db16631076c7bb47edb1d7b17b6c28ac2a75376d983682e424edb0c011db6c7ab456db17c919b6c7f246fe9236d8e8882e427adb17cb16b6c25ec4d81356d85e5895b62f962dac9cb6c200452db1fb118b6c28d442db292d1f36c21445cdb0c511b36c2c444cdb16811d36c278411e12a6d99d68300264db08011136c7ec478db17611636c7d841721346d8438891b61246386d8ac28a1b63b0a0b649836c7b842b11206d8be28feb63c86151297d6c54743dd937ad8e8889eb62d023bad8a8a8aeb616621f2099d6c7c64475b17191ed6c5aa443592dad8f5d875f26b5b0c0112d6c7ab4735b1fc914d6c595c635b17390e8c486b629d20b409f56c30045d5b1ead1b56c7ffc4d5b1ce51d56c5b94555b08d50f774cab6525a392c9156c294c17e53cad84388b2b62ed634ad8fb5892b62f9638ad85158a2b63b5630ad861d88b62415b0929060c4fcb613462f2d8b898dcb62c8a16a49396c788c765b17731596c7dcc665b1d931196c5e4c7a5b174b1696c7b2c6a5b09c31296c2c4c6d81392d8488884b2525b0a351896c544410a1212d85ff8f8b617662e2d8b398d8b62a962e4c9316c2004745b16ad1516c7e4c645b1eb31116c562c785b16811616c3064685b0b290ab6490b61796382d8fe58a0b62c56302d8be5880b610563fcd8f158bf36193637cd848d89f3610363bcd85b28af3629f233cd8f22832e2479b0a351ee6c28545b9b21cd1ae6c54444b9b08511ce6c7654539b16d318e6c214c3be521cd84008fb363f622ecd851a8db36142a26cd8eca8eb3613e62acd8ef98cb363b2622cd84298f3362b262ccd84198d3362da624cd8b408e33611e228cd84f083142619b3d4d1066c21447e9b1eb317a6c214c2da5374d863e8268a4e9b15911da6c5d0c569b08f919a6c5da4469b09910ba44f5362eba081896a6c2ffc6a9b0ab312a6c7acc729b1d9314a6c214c629b1db310a6c31cc7c9b1e4b1726c8e346c9b08991326c2364749b1cd91526c271414f9324d84918893612f63c4d8fbd89232589b0cad1a26c5f2c3fb5244d84918e136151a284d86568c1364f1a204d8fed8fe362f062f8d8be58de3612f6166293c6c32b4771b0a2315c6c30ec671b0a2b0b3d48e363f623d8d8b698b6361466368c9ac6c778411e1258d8fd88e6362ba6298d85e98c6363b26218d84298fa3610662e8d8b698da3611e2268d8ef082e42751b08011546c7ec4651b17b11146c2ec4791b0ad11646c7b44691b09311b80492362a2616629c46c5d546149288d8f1882ec2611b1ead1046c7e747e1b17431786c57a46e1b0a911386c5d24761b1df5041a4ac3610e2330d849188c3617fe3d0d929a8b436190a350d8ec289436170a390d8e838a4362e0e310d8653884362d4e3e0d8a6b8b8362e5e360d8ab7898362ede3a0d8bd18a8367122320d99d88883677623c0d84a68cfd2581b0c011a06c75f4481b1ebb1c06c56ec501b17cb1806c28ac401b0bcb1ffac7dac5feb2bc90b8c4dfd63afa27f58e8c8efd62b762bf5851587daa67eb080111fac30047beb08ad16fac2cb46beb1f4912fac599473eb160d14fac2c5c63eb22b510fac73747deb15dd177ac7b746deb2301137ac32bc75eb14ef157ac78ec65eb093b117ac2cec79eb0961167ac241469eb17cb127ac20ac71eb152b147ac25ac61eb176b107ac32ac7eeb09ab17bac246c6eeb0b9b13bac21ec76eb092b15bac7af466eb2fb511bac81d47aeb0b4116bac5d046aeb287512bac5ea472eb088d14bac750c62eb1daf10bac7ac47ceb0a95173ac2be46ceb0835133ac573c74eb1611153ac54c464eb0bb1113ac574c78eb1d93163ac564c68eb1553123ac5a0470eb15150f904a1d62b22307594e08aad240eb3b891fdac9a942a312fb58b0c8ded6538227b58b478eed66d6a) (ReplayFast.packedGroup 6 0x22d3963e8f34e3b1e2cd392698d34e5b463c129269c7ffc71a73c131469c7ffc61a73b531069c7b7c7ea73fa317a9c59ec6ea70a2b13a9c30ec57253b538fff8ad4e192e3353856488d4e3cc23d539b218b54e2eba35538f868954e3c4639538fff8a54e7b06315394c18854e10a63e538b698b94e2ce636538e798994e13963a5398f68a94e134632538ebe8894e2a723c538ec78b14e138a345393f68914e138638538ba58a14e199630538ec98814e14a63f938f458be4e13662dc29bc9c76ec4f271e2b1dc9c28ec5727154d05564ce4e3ffe2393864b8f64e15922d9394c98d64e120a2593920987b7a7327338d0add4a64e124631938fff8864e74263e938f5d8ba4e2b7636938edd89a4e2f963a9385158aa4e3c5632938ed588a4e12f63c938b3d8b24e3d363493851d8924e2cc6389386568a24e155a309384898824e2c263f138be68bc4e64ba3713851189c4e2abe3b1385b28ac4e3dbe3313841c88c4e2e723d138a9c8b44e167235138abb8944e3b1e391385078a44e3cc231139ec18844e2e223e139b218b84e10a63613851a8984e2da608509d09c7ffc542724131909c7b7c44272c131e09c93f42aed2c138b1c8d04e3cc22be29209c248c70273d3d1409cfe8c60270c7b1009c29ec7fc717cb17f1c20ac6fc7097b13f1c5aec77c737230b314af8e124633e38fff88f8e7dc63de38b318b78e3afa35e38a9c8978e167239e38ec78a78e141e31e39b218878e2eba2ae29f71c25ec5dc717cb1b71c2aec4dc717bd1d71c2ce43af92ae38f118cb8e3ffe22e38af18f38e3afa2ce38a9c8d38e167224e38ec78e38e141e28e38bde8c38e7b0620e394c18fd8e2d762f6384298dd8e4d06276384158ed8e39e62b6384e58cd8e1076236398f68f58e13462d6386568d58e2c8a25638be68e58e3b9a29638b528c58e2abe21638eaf8f98e3d8a2e63848688f326cc709231331c7aec74c71dbb1531c5f2c64c71e2b1131c76ac78c7097b1631c28ec68c716631231c32b470c70aad1431c20b460c71d4d1f204818e2a9a16629fd1c288c5f4716231bd1c2e0c4f4709231dd1c538c5747166319d1c5ef44747097b1ed1c5f2c15752da38f568d68e124625a38fff8e68e3c0a29a384028c68e17f221a38f6f8fa8e3e9e2ea38be78da8e7a7a26a39d918ea8e3ada2aa386218ca8e144622a3863d8f28e14f62ca38b3d8d28e2f9624a384158e28e145628a384bd8c28e2d7620a3861d8fc8e155a2f2391e18dc8e124627238ad185ef2764708711591c7ab4664709231191c808c7a470c7b1691c29ec6a47167b1291c5f2c7247082b1491c28ac62471dab1091c78ec7c47097b1711c286c6c470c3b1311ca3b474471eed1511c32b464470aad1111c7e94784709031611cf70c684716631211c20b470473e411411c5a2460471d1d04bc4808e3d5a3fc384918bf0e144637c38b1189f0e3f063bc38b018af0e120630ec99e1c240c3dd923c38b318f70e2dc6092296e1c5ab46b870c1912e1c20647387092914e1c31a42ad931c384918870e2a723ec3855e8bb0e3afa36c38f5d89b0e3b763ac38be58ab0e3c5632c38af588b0e12f63cc3851d8b30e2fb234c38b318930e12260cac9c61c200451871f931861c7acc4187158b1fa1cf60c5e87391d1ba1c30644e8708191da1c78a45c852b4384008cd0e1066234385198f50e53062d4399418d50e3b26254384298e50e3cba29438f148c50e156621438fc98f90e10322e438f3485a026c8732431321c214c74870a331521c9a0c488532438f598890e2b163c439ec18b10e723a3443863482062488716d31c21c28cc5087150b1821cbc0c40871d111fc1c5b4c5f0716731bc1c73cc4f07150b1dc1c272c5707238d19c1cc7b447071ec519014f60e2d5a2d838f598d60e2b1625839c8e8e60e415a156c94c1c5ab463070a3310c1cca0c7d0708531741c24a46d07158b0ab649a0e3f623a8384648aa0e199208f09941c20cc45070a331e41c764c590708531a41c2acc4907158b1c41ce474183128838b148c20e137220838bf48fc0e3f5208b89781c7ec46e070bff1381c5ffc76071fff1581c8e34660708f11181c5c447a071de11a3e4b40e17f2350386628940e3f523903840c8a40e156631038ec98840e3ce63e038bb98b80e3e720b789b01cd13412f5260386398e80e3b260ab29501c95f4124532038fd88880e3c463c0385ff8b00e2ffe34038fff8900e2d4a38038b228a00e148a300384d18800e11e23ffd8e888bff6172237fd842889ff613323bfd8b1a8aff618fa0ad899fec7624471923fd8fff8f7f6433a1ede96fec77fc6bfb175d0f2f497f66d3a0c7e9cfecd63410b129fd84008c7f63f6221fd8ef08fbf62bc22efd9bd6823c26dfb0801137ec78a475fb0be9157ec5a0465fb0911117ec545479fb2bad19564b3f63dda34fd92b6878ea49fb17390ebe4e3f64b0228fd845e8c3f63d5a20fd84918fdf63dda2f7d983e8ddf62f96277d8ed58edf612f62b7d9f008cdf62cc6237d861d8f5f617062d7d85158d5f62cf60a2292bec32b472fb0aad14bec7f3462fb17cd10bec2d347cfb355d0b314b9f63c061eec9b3ec7bb44cfb0b83166e4e9f669ba2a7d8b3d8c9f61456227d861d8927278fb0c990bcc4b1f62a721d7c9a3ec58d418a1247d8bd58e1f618762e80943ec5f2c60fb1fdb124e481f63d5a3fbd85c18bef63afa37bd8a9c89ef6117a3bbd8f768aef62bf633bd84ab88ef63aae3dbd8b148b6f65d7a15d69adec20ec4b7b0c3b1cdec20ac537b0a2b18dec5aec437b167b1f5ecacf42c452ebd84008daf62d5a26bd84ae8eaf616ba2abd8ab08caf62ada22bd8f458f2f617162cbd8ec98d2f63ca624bd8e698e2f6156628bd8bd98c2f62ca620bd8bf48fcf610d22f3d8b408dcf62bc2273d85c88ecf616b20b98959ec7ab4667b151d0bde48cf613120aac9e9ec21c45a7b09231a9ec2ce44a7b28ed1c9ec28ac527b167b189ec588c427b1d7d1f1ec7aec5c7b1dbb1b1eca0f44c7b17cb1d1ec78ac547b1d45191ec2b8c447b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x923152dc7ffc64b717cd112dc573478b71663162dc757c68b71e63122dc243470b709a3142dc2a0c1385305b8fff8816e76960c969fcdc7ab45f371fff1bcdc57744f3716dd1dcdc53745737157719cdc7bb4473716391ecdc78ec5b37153b1acdc5f2c4b370a2b1ccdc326c53371fdb18cdc5eac43371d7b1f4dcc8ac5d370cad1b4dc2ab44d370acd1d4dcc97455373a2b194dcecac45370b651e4dc557c593715391a4dc28d449371d8f1c4dc5c4451370851184dc912c413716d31f8dc58545e371e151b8dc214c4c59271b8f568ec6e12462b1b8fff8cc6e14ca231b8b328f46e134a2d1b950d8d46e3dbe251b8b6e8e46e29ba291b8f768c46e3c76211b8a9d8f86e2f962e1b85158d86e3fb6261b8bd58e86e3af63e2a950dc248c64371fff110dc7d0c783721eb160dc55dc68372301120dc741470370c97140dc78ec6037153b100dc5f3c7fd70ac917f5c7c346fd717cb13f5c28ac77d71fdb15f5c5eac67d71d7b11f5c32b47bd70aad16f5c2b346bd73b2b12f5c557c73d72d4b14f5c757c63d71dcd1031487ae3d5a3eeb8fff8bbae3bd236eb8b1c89bae7a563aeb85ce8abae3b3a32eb8ace88bae56563ceb9db58b3ae195a34eb8fed893ae2f9638eb8bcd8a3ae3cb630eb9926883ae18aa3f6b8b5e8bdae3baa376b850789dae5996155e9db5c200456d71e2319b5c248c46d71fff1eb5c56445ad72eab1ab5c557c4ad71fcd1cb5c5f3452d715cd18b5c757c42d7090d1f35cfaac5cd71e631b35c5b8c4cd716bd1d35c2ab454d70a0f1935c7f6c44d738c31e35c5f2c58d708531a35c22ac48d714eb1c35c57ac50d7179b1835c796c40d716d31fd5c272c5f570a991bd5c31544f5731ed1dd5c268c57571dd919d5c5f5447570a831ed5c5a445b5716111ad5c270c4b5716211cd5c2e445357174b18d5c578456e521ab8ac985a027d5724ab04914baae124636ab8fff89aae146a3aab96658aaae639632ab850788aae3abe3cab8b5e8b2ae179a34ab8ee6892ae2cc638ab84bd8a2ae2ef630ab8be5882ae2a563f2b8fed8bcae10d6372b983182ab24e571fa90ec74ecae739609229595c7ffc66570ac9064b48cae3a52156c9e95c7ab45a57161d1a95c7ab44a5717dd1c95c7bb4525708bb1895c5f2c3c75212b8fff8267a7c570cad1715c2ab46c57154d1315ca18c2cc53a2b84388a8ae6cba09229915c5b2444571ec91f204f0ae40562c2b8b648d0ae3d92242b84b28e0ae7c82282b92b6876aa60570cbd0f76480ae70963fcb85328f72a5f9731ed0ae14df2e2f6227cb85d88ef2e2da22bcb86688cf2e146223cb8f188e2027b9726cb16e5c55346b970aad12e5cde74147539cb8fe68a72e2f9a3a5c98e5c28544397090d1f65c8f345d970b111b65c5b34489526cb9b31875f2759738c31565cd90c659708531165c2ecc799708731e3e4b32e568634cb93c58e30a4997170d1c65c27442f6128cb8ae98c32e17a620cb8ec98fd2e10a62f4b8ac98dd2e1066274b8b698e5b276972b4315a5ce30c66972cb311a5c214c3a653d4b98f685a925a9715311aa5c560c4a970a151ca5c2ec452971cf518a5c574c42971d9304454f92e192e2e4b84b08267a6c970c011325c5644749717d91525c7764649709a10f484892e3ffe3c4b8b088b12e2e22344b8bec8763a48971fff18854e12e1246284b94e98c12e4066204b9dc58fe2e3d762f8b8edd8de2e6f262a6293c5cbd3472653b8b8fff8ae2e49fa338b8abb88e2e2c723d8b96b98b62e141e358b97f98962e4fe6398b8f6f8a62e6416318b84cf8862e58fa3e8b8b568ba2e3ffe368b8ec789a2e61163a8b93418aa2e1066328b851988a2e3b263c8b84298b22e1566348b8ac58922e5b86388b84ae8a22e16ba156c9845c248c41171fff1f85ce82c5e1717cb1b85c25ec4e1716631d85cd6f456170cad1985c2b3446171dcd1e85c5f345a171d5f1a85c557c4a1717111c85c285452170a351885c214442171cd31f05c764c5c171ff31b05c282c4c171795056a4e82e15762a0b863d8faf264173c0b1105cf70c15593c0b8f568b02e3fb6340b861d8902e2f96380b85158a02e3c76300b8b3d8802e3dda3ff386018588a5fe71fff1bf9c7984192d27f384008efce3f622bf38f118cfce3ffe23f395a18f7ce71862df393418d7ce10a625f38b698e7ce2ce629f38e798c7ce139621f398f68fbce3afa2ef38a9c8dbce6ce626f38ec78ebce2eba2af391b98cbce3cc622f384d18f3ce138a2cf38b528d3ce148a24f384788e3ce3a2228f385c88c3ce2bc220f384cc8fdce3b322f73846c8ddce1832277384348edce15662b738b408cdce3b26159291b9c7ffc7ae73173064b4b5ce3d5a3573859c895ce51da397385158a5ce197a385c98b9c2b2442e722731f39cd9cc3af92e7385e68f9026ce71fff1339c54e474e70b391539c763c64e736430507489ce3c463c7384918b1ce3ffe34738ebe891ce2a723873859c8a1ce3b1e30738507881ce56863fb39c618bece10a637b38b6989ece3a663bb38e798aece139633b39c9988ece63da3db38aaf8b6ce596635b38b31896ce2bc639b38be68a6ce134631b38656886ce2c8a3eb38fed8bace2d4a36b38be589ace3d8a3ab38bcd8aace3cb632b391c688ace18aa3cb38b0887f5259671fb11a59c7ffc4967097b1c59c5dec516717cb1859c54ac41671fdb1f99c21ac5e670cad1b99c2b344e6715cd1d99c7f3456671d5f1999cf90446671e091e99c23c45a671ec51a99c74444a67163106244e4ce3f622933851a8c4ce10a2213386288f8ce1622358c9719c764c13e536338400898ce3d163a338ac58a8ce171632338ec9888ce10a63c338f298b0ce2ba634338b29890ce176238338b408a0ce3c423033861888e3240671fff1fe9cb68c5fa715771be9c5ce44fa728ed1de9c325c57a70a2b19e9c241447a717f91ee9c30145ba7167b1ae9c7b7c4ba717cf1ce9c808c3e9d29d38f568c74e3ffe21d38f8e8fb4e3ada2ed399c98db4e3cc626d39bc98eb4e2d7a2ad385078cb4e1472) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31978f568865e12463e9793738ba5e2a5a36979ef389a5e2f9a3a978fe68aa5e2cc6329784bd88a5e2af63c978ebd8b25e16f634978bbd8925e2f96389784158a25e145630978f158825e2a563f1786358bc5e19363717855d89c5e19563b17848d8ac5e1136331784ad88c5e18563d178ff58b45e18b6351784358945e16ca3917862a8a45e7c8231178b0e8845e6a563e178bde8b85e3e3a361785ce8985e3b3a3a178ace8a85e2faa32178b088885e18023c179c0b8b05e1922341785a08905e2fc23ad49c0bc3004502f1591180bc2894402f16911ff3c58845fcf1ea11bf3c98b44fcf16f91df3c214c57cf0cb919f3c5b4c47cf0bd11bb64f79e12462de78fff8d79e2abe25e796d38e79e3abe29e78ee68c79e179a21e78b318fb9e2af62ee784158db9e2fb638a69373c7ffc75cf3ce71573c557c65cf2da71173c22343abd3ce78f568b39e124634e795b38939e2cc638e78abd8a39e16f630e784158839e3c563f6784ad8bd9e18b63767862a89d9e2c3a3b67966d8d4aa56cf1ead19b3c578c46cf256716954f59e16ca2d678aa48d59e104a3d7092b3c7ab472cf1f1d14b3c567462cf3c6710b3cf5347ccf3a671733c2d946ccf324d1333c5f2c19353a678fff8a99e2f8a326784128899e4e5617ce9e33c5ab458cf1e231a33c2acc48cf09b31c33c764c50cf0a531833c7a2c40cf16cb1fd3c332c5f4f156d1bd3cc7b44f4f09a31dd3c27f42b852ba78ad082a52674f085311d3c570c7b4f09cb18f64b69e146a31ca9ad3c248c4b4f1fff1cd3c2d14534f09e318d3c5d14434f0a0f1f53c22b45d4f3e411b53cad0c4d4f1fcd1d53c9a0c4ed52aa78b698ca9e2ce622a78e798f29e13962ca798f68d29e4fda09c29253c54cc189138a78446824b2514f15d31853c7f4c414f1d931f93c794c5e4f16cb1b93c2b2c7bb527278aa6822b2764f1e4505b24ac9e3ffe29269993c7ffc464f212b1e93cf89c5a4f15f91a93cc49c4a4f2b071c93c55dc524f1605064b4c49e684e212797138e12a7c4f38271e154b89e5056322a9b13c7ab44c4f1fff1d13c798c544f16bd1913c7cf4444f0a0f1e13c7bb4584f1f1d12a94d09e12ca242785328e12a704f1fff1413c2974604f271b1013cac1c7f8f157717e3c58e46f8f370713e3c7d24778f0aa515e3c9a0c678f083311e3c28cc7b8f1d9316e3c214c6b8f0ab312e3c27cc738f174b14e3c562c638f081910e3c30647d8f2ac71763c54e46d8f0b391363c763c758f2dc305074ab1e3ffe32c796a388b1e7e8e3cc794638b31e3dbe34c79fc38931e568638c785a28283a518f1ead1863c5b74418f14dd0f764fd1e3c762f478a9d8dd1e2f96274785158ed1e3fb62b478bd58cd1e3af6234786568f51e64ba0aac96a3c7ab46a8f1fff12a3c911c728f1edf14a3c5b74628f14dd10a3c7bb47c8f1e3b1723c54ec6c8f17cb1323c28ac748f0c9b1523c7f6c648f17ab1123c75ec788f0b651623c32b4688f3a2b05564911e3ffe38478fa18a11e5686304785078811e2d7a3f878b568be1e3d5a37878fff89e1e6d0e3b8793168ae1e2ada33879d4388e1e14d23d8784348b61e13da358786568961e2f9e39878ec78a61e6a5631878fed8861e3b8a3e878ace8ba1e2f96324c9b43c7ab44d0f1f1d16954ea1e10022a878b568ca1e3ffe228793168f21e2ada2c878b908d21e103a2487860e8e21e2b86288784ca8c21e121a2087851a8fc1e3abe2f078ae68557a6e0f1fff1383cfe6c760f3a070f6f4ac1e460233078b9c88c1e3c763d078a9d8b41e2f96350785158941e193639078fed8a41e2f5631078ebd8841e64563e0786568b81e155a3607992e8981e74560b649d03c248c540f1fff1903c77a4440f16391e03cb5ec580f1da51a03c2594480f322b1c03c76ac500f0bab1803c7eac400f086b1ffdc5f2c5ff7082b1bfdc78ac4ff7152b1dfdc7f6c57f71deb19fdc23ec47f716eb1efdc5dec5bf720fb1afdc557c4bf731fb1cfdc598c53f717cd1fdd4c7ee3d5a21fb84918fbee3ffe2efb8b0e8dbee2d7a26fb8b718ebee6a562afb85078cbee153222fb85968f3ee173a2cfb9c618d3ee3bb224fb84298e3ee3b1e28fb84e58c3ee70a63dda907dc248c7ef71fff17bdc28d46ef72ccb13bdcc72c76f70a0f15bdc757c66f73d7b11bdc5af42cc53d7b8ee68feea5af709231abdc7ffc4af724db1cbdcd2ec52f7155f18bdc28d442f72ccb1f3dcc72c5cf70a0f1b3dc757c4cf73bbb1d3dc7a9454f70b45193dc751444f7247b1e3dc2f3458f71dcd1a3dcf2747c81247b86568e1ee3fb6287b97ae8c1ee2f96207b8fbd8feee3d5a2fbb8a898deee2c3a27bb8ace8d4aa7777092315ddc7ffc677722bb11ddc32b47b771fdb16ddc58ec6b7717cb12ddc54ac7377097b14ddc266c63770b6510ddc5af47d771663175dc20946d7717c5135dc763c757717cf155dc5c4465771fa9186648aee179a3cbb8ee68b2ee2d7a3eaa9a5dc248c49771fff1c5dcfb6c51770acd185dc7f34417717cd1f9dc57345e771d5f1b9dc92ac4e771fb11d9dc7ab456771fff199dcb76c46772bdb1e9dc5f2c5a771dab1a9dc5e6c4a771e5b1c9dc25ec52773e41189dc315442773b2b1f1dc78245c770aad1b1dc58ec4c77152b1d1dc266c547721d9191dc2d944477352b1e1dc231458771d9d1a1dc5f54487716bd1c1dc584450770a0f181dcad0c407738c31fedc23c45fb708531bedc74cc4fb70c491dedc58c4192d2bdb84918cf6e3fb623db8b7182ab27bb731ed132d4b76e124635db84f18976e2e8a39db85568a76e7c8231db8fed8876e2f961daa9f6dc7ab45db70cad1b6dc7f6c4db717cb1d6dc5e6c55b71e5b196dc78ec45b70c551e6dcffa459b71ead1a6dc76743ba924db8fff8e36e2a7228db859c8c36e3b1e20db85078fd6e59962f5b9c618dd6e2abe275b84298ed6e13962b5b98f68cd6e60b6235b9c298f56e4cb62d5b86568d56e3fb6255b8be58e56e1156295b8bcd8c56e3cb6215b862a8f96e3faa2e5b9eb88d96e2c2233fc932dc788c74b7) (ReplayFast.packedGroup 6 0x21ef198fc598c463f097b1e8fc5dec5a3f17cb1a8fc54ac4a3f1ebb1c8fc21ac523f3e41188fc7824423f27ef1f0fcdfbc5c3f30ef1b0fc574c4c3f17d31d0fc7f4c543f326f190fc764c443f0a531e0fc794c583f17131a0fc7a2c483f09b31c0fc2b2c503f09c3180fc570c403f0c191ff7c7a0c5fdf081d0ab64dfbe659e1d7c93f7c7ec477df1fff15f7c54e467df0b3911f7c763c7bdf0a0f16f7ce14c6bdf2b4312f7ce30c73df08f114f7c214c63df1ec51553487be3c463eef8fff8bbbe3cc636ef993789bbe61de3aef94778abbe2a7232ef859c88bbe3b1e3cef85078b3be70a634ef9c61893be10a638ef84e58a1ba51df32cf1eb74c3be3ffe20ef864b8fdbe2f622f6f85d88ddbe60de276f8a988edbe19a22b6f8be78cdbe2a0a1f4e91b7c2b2c2b853d6f8fff8b5be3cc6356f864b895be62de396f8aaf8a5be4bee099e98b7c7ffc42df15cd1f37c7f345cdf1d5f1b37cc9bc4cdf306f1d37c782454df342f1f204c9be3c46226f8ae98f1be3fa62c6f8ec98d1be3ca6246f8b658e1be1596286f98f68e16a60df08011037c7ec47f5f17b117d7c2ec46f5f093113d7c58c4775f08f115d7ce204675f0cc1194148ebe3ffe3daf84cf8b6be3d5a35af8491896be3ffe39af99178a6be4bee31af8aaf886be6d5e3eaf99678babe134a360e9b57c30044d5f1ead1d57c248c555f282b1957cc8ac455f232f1e57c2694595f2dad1a57c5f2c495f1d9b1c57c5e6c515f1e5b1857c25ec415f1f7b1f97c31545e5f16631b97c544c4e5f1dd51d97c7f54565f1ef51997c5e74574d232f92b68f4be10e22d2f84918d4be1156252f8bcd8e4be3cb6292f84bd8c4be18aa212f8b318f8be3afa2e2f8fea8d8be3b76262f8f158e8be3d363d669517c764c39a5322f91e7888be5f9e3c2f9a178b0be645627269a17c76ac485f17ab1c17c5f2c505f0a2b1817c7aec405f153b1b134ff3e162a1dd497e7c7f6c6f9f0a3b13e7c5f2c779f1e2b15e7c78ec679f1dbb1b1348f3e659e3dcf8b328d73a5b9f166911954d73e3ffe25cf92fb8e73e2abe29cf8aa68c73e115a21cf90ec8fb3e3fb62ecf9a958db3e2f9626cf8bcd8eb3e3cb62acf862a8b36a659f1ead1167c7ffc799f264f1667c7d24699f1da51267c74b4719f322b1467c2eac619f17ab1067c7eac7e9f086b17a7c20ac6e9f0a2b13a7c78ac769f152b15a7c256c669f08fb11a7c54ec7a9f0c5b16a7c5dec6a9f230112a7ca31c729f0c5514a7c267c629f157710a7c7b7c7c9f16391727c83ec6c9f3cdb0aaf4993e3ffe3a4f92278a93e2d1a1ede9927cea34449f163105d84f13e2ba62c4f982985f4a689f09b3040c4913e3f62384f8f118a13e1246304f8fff8813e3e863f8f95958be3e7d6e378f8fc289e3e3d4a3b8f933b8ae3e7eee338f9cfb88e3e2aee3d8f92878b63e133e358f92fb8963e2abe398f8be68a63e3f9a318f8b318863e2ef63e8f8a958ba3e10d6368f9f2089a3e3c123a8f8ea28aa3e128a328f850788a3e3e9e3c8f95a18b23e7186348f8b148923e11e2388f84298a23e1832308f85d98823e10e63f0f8e798bc3e1396370f84d989c3e63da3b0f85298ac3e2d4a330f866588c3e2b8a3d0f942e8b43e2b86350f8eb18268a4a1f1fff1c87c267c521f1ead1887c248c421f1fff1f07c97dc5c1f155f1b07c939c4c1f1ead1d07cffdc5a552a0f8f5d8c83e3b76220f8be58f03e3c562c0f8ed58d03e3b36240f8bcd8e03e3cb6280f84bd8c03e3ef6200f851d883da7fef1ead17fbc76746fef159d13fbc544c77ef08fb15fbc53ec67ef082b11fbc78ac7bef1f9b16fbc556c6bef0c550eea497de3ffe32e69cfbc7ffc53ef230118fbc7b7443ef1e3b1f7bc24ec5def153b1b7bc267c4def17cb1d7bc20ac55ef0a2b197bc7f6c45ef0abb1e7bc2e6c59ef095b1a7bc23ec49ef17ab1c7bc216c51ef1d7b187bcbddc41ef0c5519bb4fdde3dc6092297bbc248c6eef166313bbc20b476ef3e4115bbc75142f793377843888dde12463d778fff8b5de115a357784f1895de131239778b318a5de7c8231778446885de3abe3e7796d38b9de2abe367791288544a4cef09231d3bc7ffc54ef0c39193bc28e444ef16391e3bc763c58ef0a0f1a3bc55dc48ef0b451c3bc751450ef2301183bc737440ef093b1fdbc54ec5f6f082b1bdbc28ac4f6f1deb1ddbc21ec576f08fb19dbc5eac476f1d7b1edbcf9045b6f16631adbc20b44b6f15131cdbc7964536f088d18dbc7764436f17690ba14fade12462eb78fff8dade6e6e26b7861c8eade14722ab78b1c8cade3b1e22b785078f2de2aee2cb791808d2de3c7624b78a9d8e2de2f9628b785158c2de193620b78ebd8fcde16ca2f37841288dea6e6f0923139bc7ffc766f38d7159bc55dc666f2301119bc7b747a6f1e3b169bc24ec6a6f153b129bc74ec726f099f149bc5f2c626f082b109bc28ac7c6f1e2b171bc31ac6c6f0c9b131bc566c746f08db151bc7f6c646f17db111bc5eac786f1d7b161bc7d6c686f0b65121bcff5c706f1663141bc244c606f0c25101bcc18c11593fd784388bf5e124637d78ad189f5e29c63bd78b718af5e115a33d785a488f5e7c823dd79c538b75e2b9a35d794538975e2e6a29d69cebc5d2c3d8529d786008c75e3ffe21d7864b8fb5e2f622ed78fa88db5e3cea26d78ac48eb5e3f820814956bc20cc65af1e33116bc764c79af1e53166bc5d2c69af15cb126bcc7b4138538d78f568a35e3c4630d784918835e3ffe3f578ef48bd5e4b2e37578f3189d5e2d7a3b578b0e8ad5e2dc63357850788d5e56863d579c618b55e10a635578b698955e2ce639578e798a55e1396315798f68855e13463e5790958b95e726636579a958995e2abe3a578f8e8a95e772e325784e18895e10263c5785418b15e2d06345793f68915e3abe38578be78a15e3b1e30578ae68815e3b8a3f9784568be5e16ca37978b1d89e5e2a56099a9dcbc5ab4572f174b19cbc332c472f1d931ecbc294c5b2f1e8b1acbc26cc730525978fff8e65e632e099e94cbc9cb43ef1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16233c10c31ecb043167b3410c5f2c90430a2b3810c76aca043169b3010cc8ac80433e413fe0c7f1416c95fc18f569bf06110a4fc1b2209df063a3257c1847499f063dda47c18f1d9ef062a765bc18be59af0614564bc18f759cf06193653c18bd598f062ab243c199159f7063db20b64aee0c7ffcdb8317a926e0d4904eb834a412ae0c214ccb830cb322e0c5e2cf38369c12ce0c5774e38169c18fff92706c38271c18f6f947063e1a0c96b0e0c300483831ead3f60c248cbd8308853760d91049d8317193b60c7464ad831dc13360c28a48d8364c13d60c5884b5830b413560c2f2c95830c2b3960c24aca58317cb3160c28ac8583152b3e60c31ecb9831d7b3660c2cec99830a233a60cd9f42c4554c185c18598ac98308012260c7ec4f1831e232c60c7ffcd18316812460c75a4e18315692860c5794c18317112060c3314fe8308512fa0c734cde830ad327a0c7b4cee831d932ba0c5e4cce830a5323a0c20ccf6831db32da0c31ccd6831ff325a0c282ce68316cb29a0c292cc6830af321a0c5e54fa834e412ea0c5a94da83714126a0c2874ea830b632aa0c268cca830c7d22a0c7b54f2830ad92ca0c7b34d283089924a0c291411e171418f119450617fe61418fff905062ec67e418b9e979062b326e4195fe8268a9c831e233b20de904ac8309a33320c31f48c830be30f6a5e9063c465a418ab19a90612c60a1ca520c5b4ce4830a331cb6549062b26624185c9909063b267c418bc99710639a66c4184599310610a274419496951062e221568b220c7ab4888309233c20c5dacb08308eb3420c5f2c90831e2b3820c78eca083097b3020c79ec80831eed3fc0c288cbf03162337c0c2e0c9f0314e30b315de063f6257818b5699e063ffe47818ef49ee065afe5b818b069ae06664e4b81861a9ce062a6a538184cf98e062abe4381922f9f6067efe5d81907f9b606cc024d81aa809d60610a655818b6999606146645818e799e6061396598186289a60610a2498194969c60672da51819c9998606162241818b889fa062b265e8185c99ba0618a64e8184789da063b2656818bc999a0614a6468185849ea0612125a8184f09aa0616664a8185599ca062ae652818b7998a0613e6428184599f20612e65c81840c9b20618324c8185149d206c10254818ab69920616d24481840e9e206910258818f6f9a20612fa7700a440cc7b4e10316a52840c75e4158560818b56902063ffe7f0184d697c062c2a6f018b3493c0649fe08a8bb80c5ab4ae031fff3380c55b48e030b693d80c74a4b60315793580c7d3c96031f053980c540ca60316233180c31ec86030a7b3e80c5f2cba03082b3680c5fac9a030a1b3a80c2ae414f155018400994062d5a45018fc99e4063d6659018ef99a40610324901860c9c406bc0251018ab6984064c5a4101860e9f8062e420994af00c2004dc0316152700c79a4ec0309952b00c5b042d0166018400918062d5a7a018fff968063f0a6a01b8009280610a672018fc9948063d666201840c9080618327c01b200970063e9e6c018f2293006141e74018494950063c526800b200c2004880316ad3c00c54a4b0031d293400c5a0490031e690ab65c0063f6250018b56980063ffe40018b698fffe14662fff86288dffe10a227ff9cb68effe72662bff85888cffe2b2623ff86298f7fe141e2dff84788d7fe3b2625ff85298e7fe3c8a29ff84848c7fe13c221ff85598fbfe2ae62eff8b798dbfe13e626ff84b98ebfe3e9e2aff840c8cbfe183222ff8e948f3fe2ada2cff8b0a8d3fe2cd224ff84ca8e3fe117228ff8ef28c3fe196a15b8907fce22c2d593f7f8f458bdfe2b16377f85c589dfe3b263b7f84298adfe3ca6337f8e6988dfe14663d7f8b298e5b25aff1fff1abfceafc4aff1edf1cbfc8f7c52ff17a518bfc7e9442ff08651f3fc7a945cff23fd1b3fc7ffc4cff099f1d3fc9efc54ff0c35193fc54d444ff155f1e3fc917c58ff3d5f1a3fcb32c48ff08531c3fc283c50ff09cb183fce57c40ff1e451fdfcc7b45f7f1f4f1bdfc77f42b8527bf8fff8eefe664e2bbf92278cefe4bee23bf8aaf8f6fe3afa2dbf84918d6fe3d7625bf8edd8e6fe541e29bf8be58c6fe3c5621bf8be68fafe3b562ebf84bd8dafe147626bf9ad38598a757f3a3f155fc84ac657f16ad115fc7ffc797f33df165fc30d4697f1535125fc557c717f3d5f145fc214c617f16d3105fc28cc7e7f396d179fc564c6e7f1653139fc764c767f1e53159fc2acc667f09f3119fc2e2c7a7f0c19169fc76546a7f0b95129fc5854727f0c1d0ab64a4fe2d821594989fc2004427f16ad1f1fc31a45c7f08691b1fc55b44c7f0b290b404e8fe2d5a2a3f8fff8c8fe4256223f85ae8f0fe12ba2c3f8ab68d0fe3d16243f8ac58e0fe1716283f8ec98c0fe10a6203f8f298ff7e39a62fdf85198df7e2ca627df9cb68ef7e2abe2bdf8a9a8cf7e2d1a332691efc7d0c7bbf219d16efc7ec46bbf1fff12efcbe7c73bf285f14efc30d463bf153510efc267c7dbf155f176fcb32c6dbf245f136fcf57c75bf0853156fc5b4c65bf0a33116fc272c79bf395f166fc314469bf0851126fce5b471bf31ed146fc2c4461bf1593106fc570c7ebf08f117afc764c6ebf09fd13afc77f476bf09e115afc2ccc66bf0ab311afc22a418313d5f8ef98b57e3b2a355f8b0a8957e3c2a262c9cafc7ec452bf1e2318afc5b4c42bf0a331f2fc73cc5cbf09cb1b2fc31444cbf08511d2fcc7b454bf09a3192fc2c4444bf09c31e2fc204c58bf08f11a2fc2c242d49245f8ba58e17e419608ca942fc7ffc60bf3327102fc8ebc7f3f309f1cb74be7e3f62379f8f1189e7e3ffe3b9f8a9c8ae7e1672339f93f788e7e3b1e3d9f85078b67e18e2359f85228967e3bc2399f95a18a67e7186319f9c298867e10a63e9f8b698ba7e10e6369f8b3989a7e39e63a9f84e58aa7e471a329f98f688a7e13863c9f8ae18b27e4fda349f84e28927e2eb2389f84d18a27e3ac60858984fc5ab4413f09231f8fc7ffc5e3f17cd1b8fc57344e3f1fcd1d8fc757c563f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63d1860090f463f627dd18f569774612466dd18fff937463d7a75d1865e957463cb265d185af9174611be79d1856f96746130e69d18fd39274610ce71d18eeb94746155e61d18b77907463e9e7ed1a0c897b463dda6ed19c2593b463dbe76d18f1d95b46127666d18a9d91b4616767ad1861a96b462a6a6ad1850292b462f9672d1841594b46145662d18a9590b46192e7cd184cf973462abe6cd18bb5933463bd674d1847d953462f5664d18ebd91346125678d185649634612c268d18f8692346449670d18e8c943463e3260d19f20903462cc67f518bd497d4615426f518ec493d46105a77518a8995d4616826751844191d4612867b518ba096d462f9e6b51b2a892d467c3a73518f4594d462b1663518ec990d4610a67d518e69975462ba66d518519935462f2275518bd895546121208f0b2a8c20048aa353913ca8c9cb4b2a30ca534a8c249492a31f7938a8c270ca2a31e3130a8cadcc2e95415184749f94612b25e518e8c9b9462ed64e518be59d9462bd656518f2c87762cca30c012328c7ab4f4a309232d28c5644d4a316bd2528d7e44e4a308252928c598cc4a3097b2128c55ecf8a31d7b2e28c5f2cd8a3082b2628c28ace8a30b2b2a28c5dacc8a31deb2228c54ecf0a30cbd2c28c7bb4d0a308e92428c5c64e0a31d192828c2aa4c0a316592028c7584ff2308a105ec57e463d5a6f91849193e4616ca7791864d95e462f9667918f1d91e4612f67b918fbd96e462cc66b918ee692e462a2673918b218c0aaa7231fff31c8de444872317a53ec8c2194bb231ea536c8d0c449b2344913ac8c7b7cab230c9732c8c5ab48b230ac93cc8c2414b3231f0d34c8df1849323245f38c8db684a3230b9530c8c7fb45f9541918f569fa4612465e91a3489ba462c464e9185119da4615c65691842199a462f0630eca348c7ab4f52309232d48c31ecd523167b2548c5f2ce5230a2b2948c76acc5231e3b2148c25ecf9231f7b2e48c30ecd92347112648c7bb4e92316632a48c210cc9231dcd0a8951246124678918fff96246962268918eaf92246b7c27091863d942462cf660918be59024614567f118ed597c4612f66f11861d93c468e2277118b3195c463b9a67118bc18c9328e2309233d88c278cb62317453588cb9cc3e594b118fff9cc46142a53118eca98c462a1a0c96a188c27ccfa231df32e88c764cda2308532688c564cea2308332a88c9a0c948165118f018588a8a237a61064b5e4463ffe5911b9309a446c22249118afc9c446110a5111ac30855dac2231ead2088c7ffcfc230c972f08c2b24dc2328cb2708cfdfcec237a612b08c55dccc2366612308c757cf4235be12d08c31ecd4231e7b2508c5f2ce4231e2b2908c2f2cc4231dab2108c78ecf82308eb2e08cc8acd8236de12608c7c64e82317192a08c28a4c82317a92208c7474f02308012c08c3004d02316ad2408c7ab4e0231fff2808c7bb4c0231f1d2008c73a4ffc30ae92ff0c55b4dfc317cf27f0c2d04efc317f92bf0c5d04cfc3512123f0d3a84f7c3288d0b4056f863d5a6be1849192f862c4673e1851194f86108663e18bc190f863c067de18f76977868942153ab6f0c7ab49bc31dab3af0c75acabc317eb32f0c7c6c8bc31e3b3cf0c5cecb3c3097b34f0d738493c31eed38f0dbb84a3c3178330f0ddb8483c30a233f70c23acbdc31e2b0f3d5bb8612464ee18f9e8598aedc30c012b70c7ab4cdc317832370c288cf5c3167b2d70c28acd5c3169b2570c2d94e5c317c52970c2094c5c31d1d2170c7464f9c30aa10af4573862d5a6ce18f56933863e3a74e18eb695386108664e18ab691386c88278e185119638614f668e18b3d92386105670e18515943862ad660e1850d903862d367f61861d97d8616ca6f61a8b093d86e2c27761855c95d86b6c267618ee691d86184a7b61983187cb2b6c30c0135b0c248c96c3166339b0d5584a6c3154d31b0c7cb486c30bcd3eb0c5af4bac30a2536b0c23a49ac31d193ab0c7704175155618b01995862cf24561853c9e5863ea2596185149a5862f624961aee093a82e2c35e61060054586180261618fff905862ff27e618be79798639d26e618e8c939863b82766185a095986112a0c5cb330c54348cc30a151f655e9862c0a5860ad30c288cd4c30c4310115298615d20b40b930c7ffca4c31edf3130d5e8484c30c973e30c5ab4b8c30ac93630c7c3498c33f7f3a30c55b4a8c316153230c765488c309f33c30c832c3be55861bbc09a1864d06486185199c18610a650618ac595402c0c30c8304d150186121a7fa196d397e86142a6fa1934193e863b2a77a19719820caaf431fff33d0cccac8f43245f3dd0db684b74331ed25d05ae863c0a7780a5d0c7ffce74363a129d0c2414192d63a18fff90e8693427da1a8e08570abb4315e50b405b6862d964da184e59d6862b9655a18ec99968610a645a18f299e68639a659a18fc99a6863c66396ca4d0c5ab4e3431fff28d0c7fb4c34309fd20d0c325cfd431f0d2f50c2e54dd4331cd1caf53a86100276a18f5695a86110a66a1a89091a8694827aa1842996a8616a66aa18ef992a862f1672a1ac5094a862d0262a1b99090a863dfa7ca18b119728618f66ca18be593286179674a18f1d952862e7664a1b19087bb289430a2b3c50c75ec59b958a18fd89a2863c4648a18bff9c2863ffe50a19496982863c2a40a18a889fc863e425f218e699bc8648964f218bc49dc863aea57218ec999c863fe6472185059ec862d165b218bca9ac86139a4b21860985b52e64315e52990c74f414396321840090c8618027d218b56974863ffe6d218ff693486132a7521860a95486142a65218f0a914863abe79218b4096486108669218ba09248616827121857483172a2431fb13090c7ffc824315933f10c7e4cbc431d933710c214c9c431cd33b10c55ccac430a333310c31448c4308513d10ce4ccb4431ee13510c2c44944317113910c283ca44308f13110c763c84431e093e10c2c24b84309093610d7f0498430ca93a10c7d3ca8431db93210c7bf48843) (ReplayFast.packedGroup 6 0x9233f64c5ffcbd931fff3764dda249d930b7d3b64c53f4ad931cfd3364c5bf48d930ac73d64c7b1cb59315e73564c2f9c95931eb73964c2dbca593089f3164c5efc859308ff3e64c23b4b9931da33664c75fc999316df3a64c74d4a9936e893264c797c89930c013c64d6e24b1937b893464c746491930aa13864ca1f4a1930c013064c2f2c81931dab3fa4c75acbe9314eb37a4c57ac9e931e1b3ba4c5e6cae930b4133a4c215c8e9317413da4c2704b69315c135a4c2f0496930ac939a4d0d24a6930a3931a4c7af4111d4349aa249f526187e5d49a6249b5263bfe4d4984829d5263e1a55498f5e9952610e2454984479e52615325949af249a5263afa49498bec9c5263b7651498548985263c5641498b049f9261476233caf24c2004dc9315e92724c253cec930af92b24c20c4cc930bb12324c574cf4930bd32d24c764cd49308532524c564ce49316cb2924c73ccc49316812124cc7b4f89309112e24c5a94d8931ec512c6531263e86744990ee875f2a89308713224c535488930a353c24d0c44b09347313424c2954909372f13824c77fca09334dd3024c9e3480930a7b3fc4c59ecbf13082b37c4c28ac9f130a1b3bc4c596caf131e7933c4c23548f1309891c4e5ee2664fa1f6aadc4c21c4d7131f1925c4c5dace7131f6b29c4c23acc71317cb21c4c28acfb131e2b2ec4c76acdb130c3b26c4c79eceb130cad2ac4c2ab4cb131ebd22c4cd374f31309892cc4c223cd313160924c4c28e4e3131fcd28c4c30fcc3130a3520c4d0c44fd1347312f44dcbc410ad6e898f2f93a2612c20856bb44c5ffcad131fff3344d61c48d1352f13d44c59fcb513157f3544c791c951309473944c5d9ca5131f673144c54dc85131faf3e44c287cb91308bf3644c7d7c99131d0f3a44c28e4a9131f9f3244d6bc489130abd3c44c22f4b1130c013444c7ab4911309233844c5ffca1135a093044c2f7c811309353f84cd5b4be1324ed3784c74649e131f193b84c565cae1317a93384c2a848e130ac93d84c2d04b61317413584de824961316633984c75f4a6131ebb3184c56ec861317cb3e84c28acba1317eb3684c786c9a131e3b3a84c59ecaa131eed3284c23a48a131f9d3c84c73a4b2130c4f3484c288c9213324d3884c28bca2130ab93084c2dfc82130c2d3f04c5fe4bc130cc53704c7c349c13093f3b04cd8ccac1315833304d7cc48c133e1d14cb5e8264ada097aad04c7ab4d41309232504c5ffce4130a352904d0c44c41347312104ddbc4f81340092e04c598cd813097b2604c75ece81317cb2a04c28acc81315972204c5dacf0130c7b2c04c54ecd01372f12404c7464e0131eed2804c2dfcc0131f9d05115002610027ff1860097fc63d5a6ff18bff93fc62b2e77f1856495fc6e5e267f1946591fc616fe7bf1b22096fc63a326bf1855092fc6a3e273f1851194fc618f663f18be590fc617967df18f1d977c6649a6df185a0937c63dda75f18566957c62e8265f18474917c6189e79f18b88967c610a269f19225927c639a671f18f0a8adcaa3e317ff30f8c5e0c83e31f833f78c24fcbde30a2f3778c54349de317f912ec5dbc62ffe56f18f8c99bc6cce246f185bf9ebc6e5e21596ad78c5ffcd5e31f9f2578c25842b2d72f19f0e99642a5e31fff3178dd3c485e315873e78c74d465395cf1a1889b3c6146a4cf1850a87a52e9e344f12a78c74d4c9e33d1d0ebe513c63ffe78f185af963c611be68f1856f923c6130e70f18fd3943c610ce60f18eeb903c6155e7f718b7797dc670966f71850793dc6186a77718a9a95dc61472677184cf91dc6b6e2155ebdb8c2584192d5b7184919adc63ffe4b718f719cdc6192e5371856498dc612c243719fbf9f5c6a7225d719f0e9b5c63dbe4d719d059d5c62f96557185e5995c629d645718af59e5c612f65971854c9a5c62cc6497191259c5c62bc651718428985c639a641718ec99f9c62b265e718aa99b9c62d164e71b3389d9c63a325671b93887c62cce31ead2338c23acf4e364412d38c78acd4e3151d2538c79ec2c4572718400949c6180262718bff909c62f527c718550971c616826c718ba0931c62d0274718f0a951c63e4264719225911c612627871861882732b0e31ead3438c7ffc90e31e453838c2d14a0e31d453038d52c480e31f1d3fd8c75b4bf63415137d8db2c49f631ebd3bd8c2d7caf6308df33d8c2b7c8f6309873dd8c561cb7631fa735d8c219c97631dd739d8c2abca76316ef31d8c7d3c8763384b3ed8c763cbb630c3536d8c54d49b630c393ad8c267cab63155f32d8c5c448b630c973cd8c5ab4b3631fff34d8c2b2493630c0538d8c2584a363085130d8ca32c83633f7f3f58d4e44bd63156d3758c734c9d630ad33b58cf874ad630bed3358c57b48d631d933d58c5e4cb5631edf3558c79cc95631d733958d0644a56309b93158c757c856308b93e58c54c4b963150d05d85b2c62ffe4cb18fff9e2c2e96316431926552c62ffe64b18fff912c6966278b18f5e87d7ab16315d33458c7f4c91631d933858c794ca1631e8b3058c5b2c81630acb3f98cf87449ad5f318bff9bcc610624f318a989dcc615f20a2eab98d0184ce633e1d2398c562cf6633f7f2d98c214cd6630a33134152cc63ffe7331b19894cc6a7a21586b198c7ffc866363d13e98d4f44ba630b5f3698c237c9a630adf3a98c261caa631fa73298c219c8a631dd73c98c2abcb26316ef3498c7d3c92631d5f3898ce12ca26315353098c267c8263155f3f18c3004bc631ead3718c248c9c631fff3b18c325cac630ac93318c25848c630c053d18c5434b4630cbd3518c7bb494631e3b3918c24eca463153b3118c5f2c8463082b3e18c28acb863176b3618c32ac98631e6b3a18c21eca86308fb3218c5eac88631d7b3c18c7464b0631f193418cf904906316633818c5ea4a0630aa13018c20b4806315133fe8c220cbfa3274d37e8c7e0c9fa317cf3be8c54c4afa30bb133e8c574c8fa328cb3de8c764cb7a3092535e8c5dcc3ef14bd18e699cf463b260c72a9e8c74d45ae5))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e05346ccca0c91b35501386cc3064a1b32683306cc214c81b30ab33facccdcc94815f5993418b32adeb3092327acc5ffceeb31ebb2bacc56ecceb317cb23acc28acf6b31e3b2dacc25ecd6b3167b25acd6da4e6b30b7f29acc7814c6b3159721acc7e7cfab3175d2eacc7c34dab30c1926accf19ceab315e31360555662ffe6559a34c91566b5e27959a1cc9656616fe6959b8ac87e7a92b30ac90acb5c5662ffe5159b72c985663afa4159849a9f96617be5e59a4e48565adcb317ff272cc7aececb309bb2b2cc56ecccb317cb232cc20acf4b30a2b2d2cc2f2cd4b31e5b252cc5cece4b3097b292cc55acc4b30b1b212cc536cf8b317bb2e2cc5cacd8b31f6b262cc565ce8b30c012a2cc21c4c8b317ff222cd2724f0b30bdf2c2cc24d4d0b35799242cc2ba4e0b30b41282cc2084c0b30aa9202cc3084ff3316a92fccc2af4df331f4527ccc7c0cef33098904ba55e6618026799849191e662b227b998b8c96e66581a6b998ee092e663ac273998b5094e6618ba63998b099326287331ead3eccc5ffcbb33159736ccc2b249b3346193accc30d4ab33093532ccc7e7c8b330bdf3cccd0c64b3331d6d34ccd91049333469938ccca32ca3335e9930ccc288c83330c7b3f4cc5f2ced315e998bff9ba6610864e9986219fbc2ed330bcb2b4cc5ceccd33097b394c51a662ffe7a99861c96a6614726a99862792a6682a21d0eb94cc3004a53328cb314cda264853317193e4cc7704b9330b41364cc5a84c9314c998b319d266168a54998aa282ea2c9330923224cc3174f1331ee32c4cd47c42cc56899840092266180270998f5694266124660998bff9026615d27f19847497c663f3a6f1985a093c66189e77198ba095c662e2267198f7191c6610a27b19992696c6639a66b19856692c663b267319922594c662b2663198f0a85a0286331ead3e8cd1464ba330c7b368cc5f2c9a331e3b3a8cc74743dd955198b6c9946697a20850a28cc7ab4f23309232c8cc5ffcd2331623248cc288ce2330ae3288cc5c74c2331eed208cc54ecfc330a2b2f0cc75ecdc331663270cd47c4ec3328cb2b0cc28e4cc331ebd0e87518663d5a7a19ba749686659fa6a19849192866b83272198b11948661446621985719086617064ce8be0cc8e742cc55c199c76859ead83317ff260cc73a4e83308e92a0cc28bcc8330c4f220cc7fe4f0330cc50b52560663ffe6819bdf492066c9d270198ac3940663d8e7cf0b00cc30e480330a393ff4c581cbfd3415106035bfa612464fe98ebe9dfa6776257e98fea99fa63d7647e98be68be32f7d30c012df4c7ab4d7d3092325f4c7ffce7d3159129f4c2944c7d31cfb21f4c209cfbd30aa72ef4c569cdbd3086726f4c759cebd31ce72af4c779ccbd30be722f4c5604f3d31f812cf4c74d4d3d324ed24f4c2af4e3d328ed28f4c28acc3d3172b20f4c54ecfdd3167b2f74c2f1cddd354e92774dd3a4edd31eed2b74c5e9ccdd31d612374c5c64f5d37a092d74c23a4d5d316632574d6da4e5d333b12974c749cc5d31fe72174c32b4f9d30c392e74c5f34d9d349c90533533a6f4121662ba74c74743d5954e984b085e9ac9d31fff2274dc1a4f1d30b5f2c74c237cd1d30adf2474c5b7ce1d309872874c7e9cc1d31dd72074c2abcfed316ef2fb4ce12cded30c3527b4c54d4eed3099f2bb4c557cced3756923b4dedc496d17b698ff687792b6d31ead35b4d4da412454b698fff9cda69ad20c96a9b4c588cc6d30a2321b4c2b8cfad3171d2eb4c598cdad30b830f76535a615924568bab4c7ffcaad30a3932b4c2564141d45698f569e5a63ffe596994659a5a67efe4969a9c89c5a6939251698f6f985a6bcd241698eaf9f9a63a3a4190af34c5ab4dcd31ead2734c7ffcecd3150d2b34d73c4ccd31ded2334c55b4f4d31f1d2d34d3bc4d4d317cf2534db1a4e4d30c052934c7d3cc4d31ea92134d6984f8d31eed2e34cc4ac18f56c698400931a63ffe74699927951a62f62646985d8911a6158278698498961a63bca68698b40921a666e616f2b834c74d4a0d30abd3034d2ea469d940698edb9fea62eae5fa9841b9bea62fae4fa984829dea63e1a2d4aabd4c30e4cf530a390afb51ea618ae7ba9854b96ea62d2e6ba9851a95cc297531ead39d4c248ca7530b7d31d4c73f487530afd3ed4c5bf4bb530ac736d4c579c9b531eb73ad4c2dbcab53089f32d4c5efc8b5308ff3cd4c23b4b3536e8934d4d50a49353534938d4c797ca353087130d4c7af48353088f3f54c74f4bd5308573754c2b249d53307d3b54c5f2cad530bcb3354c76ac8d531d6b3d54c53acb55315eb3554c786c9553179b3954c5b6ca55370a93154c5c6485531f6b3e54c23acb9530a2b3654c78ac99530c3b3a54c79eca9530cad3254c2ab4895334dd3c54c2624b15349c93454c582491531fcd061f5c2a6180250a98438982a62f5240a9a0949fca616825f298ba09bca62f824f2986109dca62d5257298f6799ca6180a4729ba949eca613125b2985569aca610764b29861d9cca610565329851598ca62cb643298b3d9f4a611aa5d299a6e9b4a614aa4d298f8699522ea5308712a94c7d14ca5316092294c2c6cf253082b2c94c20ecd2530a7b2494c32b4e25334dd2894c7f34c25349c9061f504a618027e298fb4978a63b426e298bd0938a629d2762984a7958a6101a66298497918a62e7e7a298bfc968a62a1a6a298a98928a6176272298ae9948a63ba662298ec9908a62f267c298ac9970a62aa66c298419930a63f66742994fe83162a8530c013214c286488531dc13c14c797cb05308573414d4d24e0514829845085762e0531ebd2814c223cc0531d3d2014c2004ff930c012fe4c2b24df93307d27e4c5f2cef930bcb2be4c786ccf9316db23e4c2d04f7931cf92de4c5884d7930ca125e4c5a84e793092f29e4c2034c79317f921e4c5cfcfb93150d2ee4c54c4db930bb126e4c574ceb931dd32ae4c764ccb93179322e4c564cf3931fb32ce4c5a04d39315e1062c52726146a71c9a188947268e6272f0b0e4c7ab48393) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92336a2c598c9a8b56453aa2c2954aa8b45450ebb595163b9a74b0a2a2c3004f28b08712ca2c2534d28b08ad24a2c20b4e28b160928a2c7514c28b1e8920a2c2514fc8b08d52f22c5f94dc8b0b412722c2ea4ec8b0ae91bfa559162f9a2b40b322c5ab48c8b1e233d22c248cb48b166d3522c79b4948b0a3d3922c58f4a48b1e3d3122c24f4848b16a33e22c551cb88b08e73622c2c8c988b4f053a22c53dca88b356d3222df214888b1fa13c22c217cb08b1d973422c2b24908b51853822c293ca08b0c393022dc614808b17df3fc2c75f4bf0b33b137c2ceec49f0b1ebb3bc2c26ecaf0b15bb33c2c5f2c8f0b082b3dc2c28acb70b1dab35c2c59ac970b1d6b39c2c5ceca70b1fbb31c2c25ec870b1f7b3ec2c55acbb0b172b36c2dc8149b0b16633ac2db014ab0b17cd32c2c94d48b0b206d3cc2cc934b30b2d3534c2cc234930b57990e8c5c616146a4e84a8c2cb1f4c30b08e920c2c7aecfd0b38912f42ca504dd0b17cb0a7553a162ffe76858b8895a1610a266858e6991a163b267a85863996a1614166a858b4592a1615b272858b6a94a163daa62858f6290a16142a09ccbe42c3004b90b17193642c7c64990b17a93a42c2ba4a90b08e93242c73a4890b0a293c42c2d04b10b0a4f3442c58bc910b0aa93842c30e4a10b0cc53042c2c3c810b14d93f82c5e64be0b0c733782c764c2f654f058b1c9dc16ce0a57058f308765ace0b085f2382c21c4f60b1ead2d82c248cd60b64052582c5f7ce60b1d7d2982c7aecc60b1dbb2182c5f2cfa0b1e2b2e82c76acda0b15eb2682c796cea0b097b2a82c7decca0b0a3b2282dc814f20b16632c82db014d20b17cd2482c73fce20b206d2882cc934c20b28212082c7814fc0b175d2f02c58bcdc0b179d2702c7e74ec0b16092b02c20d4cc0b34912302c5844f40b0a4f2d02c7ea4d40b08192502c980c39b172058438948161246620584f1908162e8a7c058456970163f9a1608b602c248c980b16633a02c5f34a80b0b83192659016146a4405a1889e016d00a58058b46873fad00b175d2402c7654e00b0a152802c22342a7d60058fff90016ef727ff9abfc97fe6b7f26ff985a393fe639ce77f9a7dc8237aaff31fff33fcc291c8ff31d673dfcd3ee416bd5bf986009afe610e24bf98b569cfe63ffe53f9a17c98fe616c243f98e709f7e615c25df9857d9b7e63bf64df985839d7e6190e55f98ac3997e62d8e45f98e9a9e7e6d43259f9855e9a7e68af249f98ae39c7e6170e51f9b97c987e62c7241f98f029fbe695f25ef9bd7c9bbe6146a4ef98bae9dbe68e6256f9ac6c99be62ada46f984948eb72f5f32d9d2d7ccc70cd5f336430b0352be63cc21efab97cc7feca5f361c9317cc28a4b03142f9a07c9f3e6e9f25cf984139b3e6154e4cf98ef39bde2e9f31fff2a7cd13e4c9f34fb90eeb513e63ffe78f9a47c963e6def268f9a7dc82b7a91f31fff387cd3ee4155d50f9856c983e610a61672a07cc7ffcfef315a72fbcd3ee42ddd6f798fff93de688f27779af3c95de614a267798e7d91de610ce7b798e9a96de6d4326b79855e92de63fce737985e394de68af26379853390de62f4e7d79a4e4975e618726d79851c935e62c7275798e93955e6124e6579a0a88589a8af309233cbcc75f4b2f31ebb34bcc76ec92f317cb38bcc78aca2f3097b30bcc28ec82f316633f3cc5f3419595e798fff9b9e69f724e7984c39d9e63f4e56799c25999e642564679861a9e9e62a6a5a798aaf9a9e6c4f24a798b1c9c9e68e625279907f94e42c4f31fff3fdc509e641fe1d94be3cc2f3cb8f3158f363cc5a1c98f30ba73a3cc257ca8f30c0f323cc2fe46c854479b83c9e1e6178e58798f309a1e62c4e4879bdf498722e0f31fff283cd3ee4c0f3099f203cc5584ff7315772fdcd8724df730a29327453ee63a6a34ecbbdcc5ffcaf731fff33dcc59fc8f73157f3ddcc791cb773094735dcc5d9c97731f6739dcc54dca7731faf31dcc287c877308bf3edcc7d7cbb735bd936dcd87249b7317ff3adcc23dcab73163932dcd30e48b731ebb3cdcc56ecb37317cb34dcc28ac93731dab38dcc53aca37315eb30dcc25ec8373167b3f5cd08e4bd730b7f375cc78149d737bd93b5cc5ffcad7368b9335cc565c8d730ac93d5cc7af4b57317ff355cc743c95730a99395cce30ca5733643315cc214c85730c4f3e5cc73ccb97309cb365cc5f6499731dd93a5ccc7b4a9731611325cc5ba4897316a53c5cc8e34b1730ac505175a2e62eba48b98bff9c2e6cc3250b98b56982e63c4640b985ff9fce62ffe5f398fff9bce671864f3995a19dce6772e5739842999ce64d06473985d99ece610e65b398e799ace62c964b3984e59cce65996533998f698ce617be43398b529f4e6b2725d398f319b4e62a8a4d3984d19d4e6159e55398409994e650ba453985619e4e62fda0b3cac9cc21c4d2731e23249cc248ce27317ff289cc598cc27315e3209cc268cfc736a392f1ccc934dc730c2d271cc78b4ec73093f2b1cc5824cc73090d231cc2514f47315c32d1cc77f4159d6a398bff928e6110672398b21948e6138662398486824fa847309233e1cc588cb8730a23361cc2b8ca9814c398bff9d0e68fb25439abec990e63afa4439861a9e0e6126a583985ef9a0e68e624839907f9c0e63d7a50398e87980e62b2e403985649ff662c0a5fd9aa809bf6610a64fd98b699df6614663932abecc5ffc3f3d67d98f028d90a8fb317ff3decc55843f3d5bd98bff9af6614524bd9aaac9cf6611ee53d98b1c98f66fbb243d98f308565afbb317ff2eecdbd64dbb31d7d26ecc30d4ebb309352aecc7e7ccbb30bdf22ecd1cc4f3b320ff2cecd6364d3b30b7f24ecdb364e3b3087128ecc248cc3b317ff20ecc7af4fdb31ee32f6cc598cddb30b83276cc288cedb30c7b2b6cc29eccdb317cb236cc20acf5b31dab2d6ccc934d5b3156b256cc56a4e5b30945296cc5824c5b31597216cc58b4f9b30ac92e6cd9984127d6cd984bd933662f9674d984b59536618f664d98b119136610f278d98f5e856a2b1b3) (ReplayFast.packedGroup 6 0x7a558484969563c8a6a5585a792956100a72558bd885c5aa4ab0801312ac7ec484ab48553e2ada654b8ab1701362ac5d8498ab1f613a2ac331ca8ab1d87322ac28d488ab1f913c2ada094b0ab0a15342ac22342f0d485584009c1563f6250558440981563ca2405584f39fe5618ce5f95851a9be56bb2a4f958bf39de56151a57958ee399e562cce479585649ee562c0a5b9585d89ae56142a4b958ae99ce562fa653958ec998e5614a643958f459f65617e64278aecac7814db2b1ebd26cad5654eb2b0ac90ee355656a1ca65958f13916562a4e79959ec1966562e227aa4b4cac7af4932b50e538cadcc54a32b1e0530cac5d74832b60953f4ad7254bd2b083f374ac583c9d2b0b8f3b4acad0cad2b3d83334ac9a0c8d2b08533d4ac73ccb52b09cb354acc7b4952b16a5394ac7b14a52b09c5314ac8e34852b3c673e4ac7d6410315c958b569b2563c464c95851a9d2568e625495a18899256172a4495b84a9e2562efa58958fbe9a2563d864895a5f28917ae12b16ad284ace4fcb1b160958400902562d5a7f158ae497c563b926f158beb93c563cae77158bf495c56156667158f5991c563b267b15842996c5610666b158b6992c564d063932b98ac2004a62b16ad318ada454862b15c93e8ac7724ba2b17d7368ac555c9a2b0a353a8ac5c44aa2b0817328ac2b248a2b16053c8ac2144b22b3f4d0bf45a456111a4915b70a9c4562c0a51158fcb984562d2e4115854b9f8562d5a5e15851a93312dc2b6415270ac2004ec2b16ad2b0ac2b24cc2b2683230ac20ccf42b0a332d0ac764cd42b0853250ac2acce42b09f3290ac562cc42b1f97210ac55b4f82b20ff2e0ac98b4d82b0819260ac3064e82b17212a0ac30742b2964158b5691056c02a78158ed696056107e6815859f9205651967015ae7894056d8d21f96b00ac5ab4802b67e53ff2c28d4bfcb473137f2d0c449fcb156d3bf2de714afcb168d0f9f59f962d1a0a3ea3f2c574cf7cb3c4f2df2c764cd7cb1e8b107f52f96154a73e5934194f96138663e5841990f963b26174abef2c21c4bbcb092336f2c30e49bcb0a393af2c58e4abcb1fb732f2c5edc8bcb2c7d3cf2c7514b3cb1ebb34f2c76ec93cb17cb38f2c78aca3cb1dab30f2c25ec83cb0a3b3f72c5824bdcb16633772c20b456814ee5a3729db96147256e58b1c99b963d7a17b6a372de59480c97ae5840096b963d326ae59ec192b9610a672e58b6994b962ce662e5a87290b96151e7ce58b889739611b26ce585c89339610d274e58af0953962d0264e59600913962ca678e58ec9963963ca668e5855992396171670e59c8e8b70aa1cb08713072c7ab481cb09233fb2cb1f4becb1ebb37b2c5f2c9ecb08ab3bb2c53acaecb15eb33b2c25ec8ecb1f7b3db2c2a64b6cb166335b2c5f6496cb364b39b2c7764a6cb1d4931b2c7e742a254365843485a02facb15d32eb2c7f4cdacb1d9326b2c794ceacb1e8b2ab2c5b2ccacb0acb22b2ce47449ad79658e77965962cbe696584eb92596115e71658b4394596174e7e64b0b2c563c82cb67d906075f9968cca5e65963e9b9963d7a4e658ac79d996181e5665b3ec999962d1a095ea332c248cf4cb1ebb2d32c76ecd4cb17cb2532c78ace4cb1dab2932c25ecc4cb0a3b2132c598cf8cb168d2e32c257cd8cb1e052632c21c4e8cb095f2a32c2534c8cb08ad2232c20b4f0cb16092c32c7514d0cb09452432c303ce0cb174f2832c58a4c0cb1d3d1d6550196f34a7fa584bb97e96157a6fa59ab693e968a4a6ba4bbd2c75f4af4b1ebb33d2c5f2c8f4b097b3dd2d95142cc55ba585e685822d74b092325d2c75f4e74b33b129d2c7aecc74b09bb21d2c5f2cfb4b082b2ed2c76acdb4b179b26d2c25eceb4b156b2ad2c596ccb4b0a5522d2d15142cc579a58400966962d5a69a5ad52926963eca71a58472946962cee61a5a8c2906968a4a7ea58f4797a9613de6ea5851a93a962e2276a58b8b95a963d2a66a5856491a963be67aa597a682142b54b08013552c7ec4954b16ad3952c7ffca54b79253152c7724854b0bc93e52c27ecb94b17c73652c235c994b1e013a52c7404a94b17ad3252c295c894b51853c52c555cb14b45253452c5f5c914b0a353852c5c44a14b08173052c2b24814b08513f92c734cbe4b0ad33792c5b4c9e4b1d933b92c5e4cae4b08533392c274c8e4b08333d92c31ccb64b1ef33592c2f4c964b1df33992c2364a64b1e253192c3314864b1ec53e92c2ec4ba4b17b13692c23c49a4b1f313a92c2b44aa4b0a153292c77943d294525b4628248af24b09232c92d3f14d24b15072492c229ce24b1d6f2892c31dcc24b51852092c2a3cfc4b6e252f12da3143d5d6e258400938962d5a7625851a958962e2266258e8b9189615927a2584289689639a66a258b6992896d04a72258ec99489610a66225850a908963c2a7c258ac9970963d166c258ef9930962b5e74258b40950962ada64258546910962bca78258477960967c3a0b94b412c5ab4904b1cd33812c5b4ca04b1d933012c214c804b1e8b3fe2c77ccbf8b156d37e2de3143d294fc5b7a29df1629aa57c5851a99f16157a49c4a3e2d73c4f78b0b3f2de2d73c4d78b47a925e2d27243e7d73c58b5694f162dee63c5851390f162ff67dc5a3989771686226dc58ab693716f38a75c585bb95716151a65c584fb91716e5e20a16bce2c5ab4b38b0a1534e2de314b9e149c58b569c716124651c58ebe987163d7641c584dd9fb163b765ec58be59bb1610564ec58f159db16179656c58ed599b162f3646c584bd9eb162ad65ac58b2d9ab1614764ac5852a9cb162cc652c5b2a298b16b18a42c5a2a29f316144e5cc58bfd9b31616ee4cc5a3989d316862254c5ae7899316142a44c58ab69e3163bda1d94ac62d15142ded68c58ebe92316676270c58f5d943162f9660c58ed59031612f67f45b90297d16ac8a1662b7a2c75f49e8b1ebb3ba2c26ecae8b1dbb33a2c5f2c8e8b082b3da2c78acb68b0bcb35a2c76ac968b179b39a2c25eca68b156b31a2c596c868b0a3b3ea2c2af4ba8b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e472426c251ce09b17672826c7d9cc09b15372026c7ebcff1b0a1f2fc6c22fcdf1b1f5f27c6d9e34ef1b16392bc6d1a6411ed678d8bff91e36b5e27b8d855e96e36901a6b8d8fcf92e362ffe738d8acb94e361592638da6c690e36126a7d8d85ef97636fc2a6d8d8646824fa9b1b17ff3ac6d7064ab1b24ed32c6cd5b48b1b530d3cc6c23dcb31b160534c6c3234931b087138c6c248ca31b17ff30c6c24fc831b7e153f46c2f7cbd1b1d7d3746c7aec9d1b09bb3b46c5f2cad1b082b3346c76ac8d1b14eb3d46c57acb51b17eb3546c786c951b097b3946c7deca51b165b3146c598c851b0b833e46c544cb91b08233646c78b4991b1efd3a46c540ca91b1fb53246c5ed4891b16093c46c2b3cb11b0cb93446c7514911b1e893846d7cc4a11b1d0f3046c2a64811b08d53f86c2ec4be1b15d53786c574c9e1b1dd33b86c5f4cae1b17d93386c764c8e1b17933d86c294cb61b0c4f3586c79cc961b1d733986c26cc5105530d860098c3610e2430d8b569f43612465d0d8bff9b436a30a4d0d86279d436191a550d849f99436fc2a450d85ef9e4363afa590d8f5d9a4362f96490d8ed59c4363c76510d8b9d9843612f6410d8fbd9f8362cc65e0d85c19b8362a264e0d84119d8363c5a560d9960998362a06460d8b049e8362f525a0d85749a83639d24a0d85679c8363a8a520d85a098836145e420d86029f0363a1e5c0d8ba09b0369de24c0d9b199d0363a7a540d8ae9990363ba6440d8ab69e0363b26580d8bc99a0363e527c28a406c248ce01b17ff2806c2dfcc01b57d92006c565cffeb49c92ffac2f7cdfeb093527fac75f4efeb1ebb2bfac56eccfeb17cb23fac28acf7eb097b2dfac776cd7eb166325fac7a34e7eb164329fac30b4649963f59f0e90fd663da7df58bfe977d6140a15c2b6fac20049beb08713afac7ab4abeb092332fac7ffc8beb61753cfac2d84b3eb0afb34fac77ec93eb0b0738fac321ca3eb158730fac291c83eb0b473f7ac5b1cbdeb0af1377ac74d49deb24ed3b7ad7064adeb0abd337ad15d48deb0b873d7ad0dd4b5eb5d75357ac7e8495eb79d5397ac7feca5eb1f19317ac5c6485eb17a93e7ade824b9eb08e9367ac7e7499eb1ce93a7ac598ca9eb1607327ac75f489eb09073c7ac7aecb1eb09bb347ac331491eb17cb387ac20aca1eb6545307ac2c6c81eb1f873fbac7af4beeb1f4537bac21e49eeb08233bbac7becaeeb15c733bac24148eeb0a613dbac2184b6eb153135bac560c96eb168139bac7de4a6eb0b9331bac5e4c3ee543758b1c9f5d6c0321ffaaebac7a1cdaeb7e1526bac7e1ceaeb0a8d2abac571ccaeb49c90f7d515d6124679758ebe965d63d7669758be5925d63cb6717584bd945d670422d40b0bac7ffc82eb58753f3ac2944bceb1cfb373ac209c9ceb0aa73b3ac569caceb0867333ac759c8ceb1ce73d3ac779cb4eb1d35353ad75e494eb7875393ac2af4a4eb17a7313ac248c84eb5c753e3adde943ccd5c7584919b1d6fc2a4c75a5ea8299ae8eb09232a3ac299cc8eb1d7d223ad9fa46b117875aa7482f1ab0eb1fb1343ac788c90eb1fff383ad4cd4a0eb158d303ac763480eb0b8d3fdac211cbf6b096737dac28dc9f6b17ef3bdac2afcaf6b0bbf33dac5c8c8f6b0b5f3ddac74d4b76b0abd35dacd5b4976b6db539dac30e4a76b0a3931dac58e4876b1f8f3edac243cbb6b41510bbb5b6d6173e4db5aada9d6d612c21e96aadac7a5ccb6b0ac922dadc6d4f36b15df2cdad26d4d36b6ba50bbb526d62c0a7eb4b8dac248ca36b50b530dac75f4836b57a50b1f5fad6146a5eb5ab5a9bad610a64eb58ac59dad641fe3d5eab5ac248ccd6b0bff235ac5b4cf56b1e0b2d5ac552cd56b0851255ac5c44e56b1f8f295ac59f4c56b2c7d215ac7354f96b1ebb2e5ac2854d96b17cb265ad1e942c7d74b58400952d63d1664b585c5912d63b2678b58f29962d62ba668b58b29922d6176270b5849885a02a16b0923305ac75f4816b1ebb3f9ac5f2cbe6b097b379ac7dec9e6b16633b9ac5f34ae6b1513339ac81b48e6b08833d9ac30bcb66b4ef1359ac54c4966b15d3399ac852c11e953358f5698cd6124643358fff9f4d69faa5d35846f9b4d615be4d3584c39d4d63f4e55358eeb994d6155e45358b779e4d6946a59358aaf9a4d62a6a49358ebe9c4d63d7651358edd984d62f9641358f159f8d63b565e358bcd9b8d63cb64e3584bd9d8d63ef65635851d998d618aa4635b9029e8d62cc65a358be69a8d65f221512a51ac7ffce46b6c35291ac77a4c46b1639211ade754f86b2b272e1acccac5afd6c358fff930d62aee7435b01a950d6133e64358fff910d6192e78358fff960d612c26835a4e4920d6fc2a70358f6f940d6151a1d5eb01ac7ffc806b0c393feac28e4bfab1d8f37ead0544141d4fd58e9a9df5649da57d5b32299f56157a47d59ab69ef569f4a5bd584919af56dbaa4bd58ebe9cf563d7653d58edd98f562f9643d58f159f75612f65dd5851d97d12dbab55d5366a537562cee75d58f3085c5aabab79d532eac25dc8bab0961050b5e7562ac259d58f308225ad3ab080124eac5a04e3ab159328eac7e4cc3ab165320eac764cfdab08532f6ac794cddab14f3276ac5d2cedab0a332b6ac272ccdab0b8b236ac9a0cf5ab16ad2d6ac788cd5ab391d256acc7b4e5ab156d296ac570cc5ab09c3216ac5a94f9ab09fd2e6ac204c13456cd58fd8933563c4674d5a77295356fbca64d5a03291356d6aa78d58b4296356130a68d58a8392356114e70d5846b943563a5e60d58eb79035614e27f5584b897d563d5e6f55bbaa93d562d1a08eebbaac7814aeab7b5533aac2b243a2d4755840e83062f6ab7ae52daac7af417ed6b55840092d563f6273558b5694d563ffe6355a92a90d563eca7d558472975563e0e6d558f53935561202755584f795556146a65558f4a9155613e679558af9965563be6695585f9925563b2671558bc99455610a6615585299055610667e558fa9979562da66e558be9939564d0676559c999595618a266558ffb9195617c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x429ca0cec5f2cfd3b0a2b2f4ec76acdd3b5dad123e53a7612c2629cbb4ec570cad3b16ad334ec788c8d3b15fd3d4ec2ff4a5395a9d8b569aa763c464a9db1fa9ca763bfa529db030855b2c53b1efb214edd9b469d97c9d8b0697276acda6c9d8afc93276abaa749d8ef4952762e0a649d8442912763a0a789da84e96276e13a689d84b0922763a2e409cb84ec22bcb039509d8f4b9827612c20b9ea04ec2004fe3b16ad2f8ed6074de3b0961278ec5984ee3b0c612b8ec315cce3b0917238ec7e5cf63b15172d8ec5a04d63b3eed258ec564ce63b1f93298ec594cc63b1d93218ec214cfa3b1e532e8ec5d2cda3b09cb268ec2e2cea3b63f52a8ecc7b4ca3b156d228ec260c1385791d8ffe964761002691d8fd8924762d5a711d8f119447617fe611d8bff904763ffe7e1d85309787610c26e1d84e8938762d02761d8ac9958763f26661d8ec99187610a67a1d8ab9968762e166a1d8545928763f16721d8ba5948761396621d98f6908762d867c1d8ae197076193a6c1d846e930763bda741d85f6950762b6a641d8edc910763ec6781d8b8487932b03b0897340ec2004903b16ad380ec788ca03b0bff300ec2b24803b0a613ff6c2184bfdb168137f6c564c9fdb0b933bf6c7e4cafdb0c5333f6c594c8fdb1d933df6c5e4cb7db085335f6c294c97db1e5339f6c55cca7db14f331f6c2a2c87db1f8b3ef6c5d2cbbdb1dcb36f6c322c9bdb0a333af6c272cabdb097332f6c2c2c8bdb0b8b3cf6c257cb3db61ed34f6c5df493db1f7d38f6c76b4a3db086d2cd6587b63d7a41ed8e9e9fbb663da5eed84469bbb6adda4eeda3769dbb614720c0eab76c5d3ccddb0845060751bb63f627aed8b5696bb63c466aed85ff92bb62ffe72ed8fff94bb62d4a62edbdb690bb6166a7ced8ba7973b6e1da6ced8b61933b62b8674ed8409953b6193a64ed84d1913b611ba78ed8471963b617da68ed8b26923b63a121db8b876c5ab4a1db1e233076c5ff481db1dfd3fb6c55b4bedb09a337b6c320c9edb16c53bb6c284caedb09c333b6c20bc8edb0a9d0bba5edb63c465b6db1b69adb62bfa4b6d8ffe9cdb61346536d8b628753ac6db1fb121b6c5ab4fadb1e232eb6c2ffcdadb16c326b6c570ceadb0c9d2ab6c204ccadb08dd22b6c268cf2db0bed2cb6c238cd2db7dad24b6c5a94e2db0ac528b6c22e4c2db09b90ea7505b62ac25eacbf36c31dcbcdb1e610e8b5b9b62f964e6d8ed5976b2ecdb282b2ed6559b6f15a666dad36919b6be5a7a6d93b68595ab4db24ed3536d81b494db09613936c5584a4db0a173136c7bec84db0abd3e36dd1b4b8db282b3636d76b4ef594c6d845e9d6b2e8db1ead2a36c7e14c8db08652236c7a94f0db614d2c36c75f4d0db1ebb2436c5f2ce0db1e3b2836dbab43dd9606daad6901b63d0e7fad941597eb6bb5a6fadaf5693eb6157a77ad8ebe95eb6124667ad8f5d91eb63b767bad8be596eb63c566bad84bd92eb63d3673ad8b3194eb616ca63ad861290eb6122630e0bed6c293411e15dad84389b6b62d924dad8f6485822eb5b2cfd0f56556b63f0a65ad8432916b63d4a79adb0a69a6b2b35b08dd0f615a6b63afa49ad8f569c6b63d7651ad8be5986b63c7641ad8f769fab6dd5a5eadacea825dadd5b74e90f8c53ab62d1a1fe6bb56c28e4ad5b1ebd049359ab63d5a46ad84919eab6f95a5aad85769aab62dda4aad8fd19cab68a9a52ad8b1c98ab6ea5a42ad8f308215af95b7b2d2e56dbcb4d95b68ad2656d6734e95b1ebd2a56c203cc95b0a392256dd4b4f15b0aef2c56c25843e2d68ad8600922b63d5a70ad8be4942b649da60ad9ad6902b62c727f2dba9697cb63cc20c16b796c7ffc9e5b0b5f3b96c2b7cae5b0bd73396c2abc8e5b1eef3ae65ecb63ffe5b2d8e9a9acb616be4b2d8a6f9ccb615be532d85eb98cb6155e432d8f779f4b6c4f25d2d90959b4b62c724d2d8ab09a332ea5b1fff2a96d24b4ca5b0bfb2296c309cf25b0bd72c96c22dcd25b15b727dc524b61802712d8f56944b63ffe612da716904b62a827e2d8433978b615ce6e2d85f3928b29c5b0c013b16c7ab4ac5b1fff3316d08b48c5b1e413d16c561cb45b17473516c7b1c945b1d353916ca3b4a45b0a2b3116c54ec7681422d8fff9f0b6ef9a5c2da0169b0b6f05a4c2db4169d0b63a6a542d85af990b615be442db4668267af05b0b7d2c16c5efcd799682d8fff920b6bf9a702d85af940b629be602d856f8e12a805b081f3fe6c327cd7995fcdb8a69bf362d7e4fcd8a7f9f732ef9b1fff2be6c2cbccf9b0aaf23e6c29bcf79b0b6f2de6c74d4e2996bcd8fff92f36fb9a73cd8f7794f363a3e63cd854f93ee2879b36030b315f7363ffe5dcdb8e69b736ab9a4dcd8e9a8267aeb9b1fff3ce6557363ffe65cdb4e691736b39a79cd8a6f8e12ab39b30dd38a65a7363ffe49cdb27885b7ae39b68cd28e6c74d4c39b30dd20e6dc534fd9b454d2f66d3b34dd9b56cd37a653b3612ba76cdb16695b36959a66cd861f91b36c6927acd9d3e96b363c0a6acd95a197d62959b5ccd3966cd374a59b1f0d042b58b36899a434ca166c214cf99b3da704e15733618f66ccd8b3d933362f9674cd8515953363b5664cd861d9e532899b0a353c66d0c44b19b16150eca5a3363ffe48cd8a6f9c3362dbe50cd9c2598336c4f240cd861a9fd362a6a5f4db93c8557ade9b1ead27a6c248cee9b1d352ba6cc374ce9b714d23a6c73f4f69b454d2da6d2d34d69b2a7d051152d363bfe734d96fe94d363c0a634dae4a90d36187e7d4d8ebe975363d766d4d8edd935362f96754d8f15955363b56654d851d9e5328a9b5fb90f7b5e53610e2594d85569a536195a494d84c497012e29b1ead28a6c96047681614d8438905363d5a7e4d8491979362ffe6e4d8fff939363eda764d84769593629da664d8e76919363e3a7a4d8eb696936989a6a4d8bc6929363f1a724d865f949362ebe624d8e9a8ad82849b49c904cb5f136151a5c4d8bcf9b136fc2a1e3ea626c5ffce89b1fff2a26d8014c89b160d2226db7d4f09b167f2c26c55fcd09b) (ReplayFast.packedGroup 6 0x67038f1485a028e0709233d81d15d4b607766d25ea5ac0e10024b038b569cc0e124653038fb298c0e11ca43038a729f40e190e5d038e979b40e2fde4d038e779d40eecda5503a5ea9940e13de4503851a9e40e3d2a590384f99a40e3be649038ec99c40e10a6510384199840e141641038f259f80e2da65e0393419b80eac064e039c999d80e3d7a1ff6ab01c248ccc070bff2301c30e4f40716392d01c7a3cd40716772501cb1f4e40708e92901c7aecc40738912101c5f2cf807097b2e01c598cd80715e32601c2094e807167d2a01c7f64c80716110b6a5100ed00678038bb29600e3dae4c6cb401c300490071ead3801c248ca00760fd3001c2b94800716e53ffec2cbcbffb081f37fec327c9ffb0aef3bfed73f499d157fd8a6a9e3f2cffb0ac90f8b51ff646da08f0bdfec223417dd5bfd8fd89aff610e24bfd8ac89cff63e2e53fd84a698ff6115a43fd846a9f7f63f9a5dfd8f709b7f614224dfd85449d7f63c1255fd8f3a997f63dfa45fdb0fe9e7f611e259fd8f629a7f63a2249fdbd7e9c7f6172251fd9517854cac3fb083320fec28ccfdfb1e332f7ec764cddfb0853277ec794cedfb174b2b7ec562ccdfb15cb237ecf8745f957afd8fd896bf610e26afd8ac892bf62d2272fd8b0494bf617aa62fd8f0490bf6159a7cfd9a99823c2b9fb58fd367edd3f42bdd4cfd8b8895462e9fb1ebd2a7ec203cc9fb0a39227ec5a34f1fb617d0f4f563f62f9a68fd8ebe923f63baa70fd8f5d943f62f961e5ab07edbdf481fb1cd726365fdf610a25f7d8b0885d22defb092327bec5a34eefb4ce92bbed75f4cefb17cd23bec75f4f6fb1ebb2dbec76ecd6fb17cb25bec78ace6fb1dab29bec796cc6fb0a3b21becb504fafb5dad15a0575f6c0fa6d7dbabe935f63fae4c6cbabede5f4aafb15d72636595f67186457d842988e32f2fb4c6d2cbec26dcd2fb0bb724bed85f4e2fb0a3928bec7af412ad617da4e4905f6111a47a8bf3ec7e5cbcfb0ac9373ec24149cfb28cb3b3ec2234acfb47c5333edb1a4167d467d8b569e9f6c4fa5a7d84369a9f62bfe4a7d8b7b9c9f63c0a527d8bae97252c4fb6c7d213ec27dcf8fb49bd2e3ec22343e7d6c7d9f0e931f6899a747d85ca951f6e12a73c4b23ec5d2c88fb0ccb3c3ec764cb0fb0a53343ec7a2c90fb0bf3383ecf8743b29507d844682ddac0fb1e372636501f6111a163ebfdec2b243d2d5fbd8fae9bef63f164fbd90658212aef7b08250bec55ef6180267bd843891ef639c27bbd8b7096ef62f026bbd85c392ef6152a17d4b9dec574ca77b17d331dec764c877b0a533edec564cbb7b1e8b36dec26cc9b7b20ff3adec3064ab7b313f040c596f6100245bd8ae99e6f64b1a59bd8ec99a6f6122221aaa4ded1cc4e37b7e1528dec83fc899961bd8600906f610e27ebd84a097af62a826ebd85f893af6154e76bd8ad395af63ace66bd8ef391af63f027abd8f7896af62f4e6abda95e931b2957b1ead395ed48b43af552bd849198af63e3a42bd8ebe9f2f63d765cbd8edd9b2f62f964cbd8f159d2f612f654bd8fbd992f6147644bd8b319e2f6917a58bd8ed29a2f612262b40a45ed8cf4e17b6545285ec799cc17b7e15205ec299cfe7b74752f9edb014de7b17cd279ec589cee7b1fe72b9ec81b4ce7b1513239ec7814f67b175d2d9ec7c9cd67b0883259ed2f94e67b7d65299ed3bc4178d633d861c90cf62c727d3d8e93974f62c4e6d3d963e934f67122753d8f5d954f6c6ba653d8be5822aa8a7b1d7d3c9ecf6746499593d8ab69a4f63a520c18a49ec73a41449713dbc6e944f6157a7e3cb09ec53e4827b1f9d057c5f8f6b7ba5e3d8b329b8f610e24e3db21e9d8f69f72563d8553998f62b4e463d8eb39e8f63bce5a3d8e789a8f63de24a3d8b139c8f62f4e523d9415988f62c72423d85e39f0f68af25c3d95209b0f6146a4c3da3989d0f641fe543da01c95ab2c87b0b07221ec321cf07b0a472c1ec5b1cd07b1ffb241ec7a1ce07b3add281ec58e4c07b4579201ec2e1cffbb0a352feed1cc4dfbb7bdd0f7d53f7641fe5500bbeec5414afbb0cb904fc59f768e6247dd851a9ef7641fe4038adeedcf74d7bb0a8725eec769c853973dda1ee94f7617f663dd861390a7287bb4c6d3eeeded74bbbb092336eed33a49bbb1d7d3aeec7aecabbb1dbb32eec5f2c8bbb1e2b3ceec76acb3bb0a3b34eedcb7493bb249d38eec5b24a3bb1ec930eedd9b483bb3add3f6ec2c1cbdbb0c87376ec291c9dbb16c73b6ec7fecadbb15c7336ed15d48dbb1e873d6ec28e4b5bb5acd15205ab7641fe4add8b3482062e5bb0aa7296ec569cc5bb1d67216ec779cf9bb16272e6ec7f9cd9bb0bc7266ec5e9ce9bb16392a6ed2724c9bb0a67226ec5f3461a178dd86009637610e268dd8ef492376f4ba70dd84a0943762a8260dd8553903762b4e7f5d8eb397d763bce6f5d8ac093d763f02775d8f7895d7649da675d85e391d7696ba17a6bdaec248cb6bb4ce935aec2e0cfcb94b5da6ae9cd763fce535dbb569b972c6bb159121aec23a4fabb74752eaec7f64dabb14d50f48535763d5a755d8ac895576110a655db1ce915763ac2795d8f8c965762e32695dba74925765b5a715d8be5945763c76615d8f76905763f3a7e5d8ebe9797673260a22b72ed27249cbb0a673b2ed1974acbb0abd332ed33a41245465d8be68d622f4bb0c012d2ed0974d4bb1665252ed3ee4e4bb1641292ec79046539625d8a869f85284bb7a6d3e2edb174b8bb0a87214e5b17649da4c5da1ce9d176653a545d860099176ecda445d9d6e9e176160e585d86439a176148e485d8b639c1761302505d8bc0981761472405d855e9fe76c73a5f9d8f439be763d5a4f9d8ac89de763ac2579d8b8c99e7698da479da2ba9ee763f3a5b9d85c39ae763afa4b9da4e49ce762b76539d96be8571ac73b38ed0b9550e76653a7d9d8f7d9d9b2bb3b1ea530a65b6763f424d9db2ce9d6762e2e559d84b0873bacb3b787522cedf274a339799d8fd8966763c46699d8fff92676171a1794b8cec25843df5519da74e986763d0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56138f119984e70a6461384e19e84e2b865a1393f69a84e2c4a4a138f629c84e138a521384789884e471a421384d19f04e3bc25c138bac8a27ad827179f2609c317ce8270caf2a09dc58cc827160d389e5104e120a0896bc09c2d94b0271f8521165a04e12ca766ca409c2af471f97013a7f19404e2c1a6013b8319004e2a727fe3859c97f8e2b1e6fe39b218303a9fc7713d3bf1c7af4afc7153930b259f8e17fe47e38fff9ef8e2ebe5be38e6f9af8e17ae4be38f779ae82e7c715e10fcc54f8e2d5a63e3a4f190f8ec1c67de398f69778e16266de38b659378e139675e39e339578e3b2665e384299178e183279e38b859678e2b1669e39c9f87ad293c7080138f1c5ab4a3c71e2330f1c2ff483c71ffd3f71c57f4bdc7156d3771c7a2c9dc7158b3b71c2e2cadc71d933371c214c8dc71e533d71c734cb5c70b333571c2acc95c714f33971c5c2ca5c7174b3171c28cc85c709cb3e71c594cb9c708193671c306499c726833a71cc7b4a9c709a33271dcd8c89c709c33c71c204cb1c70a013471c248491c716a53871c22a4a1c71d9905c85838e2d5a40e38ae19fd8e2e965f638fa59bd8e19964f638ec99dd8e2f265763852999d8e3d1647638f859ed8e13665b638ab69ad8e3d6a4b63860e83062e6c7080129b1df58cc6c7168121b1c330413697d6384009758e2d5a6d638b609358e183a32ecbab1c5ab4aac7159332b1c7a2c8ac77e630ab65e58e2a76596392c09a58e145649638bd5976b2e2c77063389e5458e3b2661638f689058e2ba617b0bf31d398c10015e638b569b98e2bda4754a731c2064ecc70c192b31c29a44c7d6663963e9198e3b8a7a63ba319698e3b766a638fc29e18a94c715051d935c98e2ba652638be99898e3b26426385299f18e2b265c638f459b18e13664c639c8e9d6f2e8c72c7d2a31c7714c8c71dbb2231d8534f0c71e2b2c31c7a6c16c9686398f69218e3b2616cab831c7ab4a0c709233031c2af480c761bd3fd1d100cbf4714ed37d1c73b49f471f1d3bd1c75b4af47356d33d1c93b48f476b033dd1d1c0cb747572335d1c7a1c974708af39d1c2e7ca747165f31d1dd9b4874775a33ed1c30e4bb47163936d1d6f0c9b47662304bb5d68ea94655a384bb9968e112e45a385649e68eccba59a38ebe9a68e676249a38f5d9c68e3b7651a38be59868e3c5641a38ed59fa8e3d365ea3a8419ba8e3b3e4ea3bd519da8e110a56a3abd699a8e3f0a46a38f5293f52f54709232d51c257cd5471f352551c2534e54708ad2951c2b34c54709132151df20cf9470bcf2e51c7414d9476ba505b25328e3a0a1ef8ba51c2d24125954a384919928e914644a38b319e28e12f658a38be59a28e3d765e64a451c75f4e1471dbb2851c78acc1470a3b2051d9994fe472b412f91c248cde4709132791c7af4ee4750e530b255c8e12466723b91191c8e160e7b238eb796c8e3d5e6b23851a92c8ebc4673238ebe94c8e3d7663238edd90c8e2f967d238f159748e3b566d2384bd9348e147675238b319548ea10665238ad79148e142a7923b4129648e3a2e692385649248e10a271238b889448e151e612384129048e3d7a50e4bf11c58143a2d5e2384919b88e18724e238b1c9d88eb7865623863b9988e3d7646238be59e88e67625a239c489a88e12f64a23a4118598ae44709232911d2f0cc4470c392111c28e4f84716392e11d6f0cd8471ebb2611c76ece84717cb2a11c78acc84715eb2211c25ecf0470a3b2c11c598cd04766e52411c3004e04708712811dbf0cc0471ce12011c2b84ff8716072fe1c23a417b16fc3849193f0eecda77c384a695f0e115a67c3848991f0e3d7a7bc3a87295ea2b7871ebd35e1cb1f4af514bc3a1e19cf0e148e53c38b6398f0edaea0b86a1e1c7ec4fb871e232ee1dd9b4db87434326e1c5634eb870b8d2ae1c2efccb87172322e1c577cf3870a352ce1da30cd3870c7f24e1c7a5ce3870ac928e1c2414c38762c320e1d3b0cfd8708512f61da094dd870a15203e53b0e124676c38b0895b0e2e2266c38fc791b0e58fa7ac3847496b0e3d766ac39c4892b0e2f9672c38fec94b0e12f63a40b161c248c858717773e61cda74b9873d5f3661d26d4998708533a61c5b4ca98708513261c5c4489871f8f3c61cb1f4b18708253e0c5a30e124648c385469c30e3d2e50c38b1f9830e159240c3850a9fd0ed04a5f4384289bd0e2c224f438b889dd0e3f1e5743963e99d0e3d7647438be59ed0e2bd65b4384bd9ad0e2cc64b4384129cd0e3fb25343a4da98d0e11d21776a1a1c5ab4fa8765432ea1c76b4da87083f26a1d550cea87168d0aff5550e3e867e7cb2a1c5ab48a8772433ca1c2b24b2871f2534a1c9a0c9287083338a1c28cca2871d9330a1c214c828709f33f21c562cbc87156d3721de90c9c873e1d3b21d87f4ac871fed3321c2e548c870a35054b5e90e152e5a43bf0a9a90e2d2e4a4385468315ae48709232921dfe0cc48715f92121d33a4f8871d7d2e21c7aecd8871dbb2621c5f2ce8871e2b2a21c76acc8870a3b2221d3e0cf08750832c21dc10cd0871d772421c5814152d7043851a9410efc2a6043b9e29010e2c0a1696bfc1d9e0cbf071f4337c1c2a34c0294f838ef49de0eaf5a57838f529e492cf07092323c1d2e0c99d17b83844697c0ab707769d04e15ae0eefba1ef8a5c1c21c4e707092329c1c75f4c7071ebb21c1c26ecfb071dbb2ec1c5f2cdb07082b26c1c78aceb071dab2ac1c5e6ccb07156b22c1c596cf3070a3b2cc1d420cd3075f0324c1d1ea4e3071f3528c1c2534c30749c920c1c22b4fd0709df2f41c2b34dd07082d2741c244ced0716092b41c7824cd071ebd2341d4394f507160f2d41c2e3cd50778832541c75dce5077c832941c7f3cc5071d052141dd514af597c838ac19720e9de26c838a989320e2ba674838ec99520e3a16648384459120e166a08f4bc41c7ec4b107175d3441ca60c91073c4f3841c893c11e1508384389820eca8a40838ee69fc0e184a22d8af81c7cfcde077e15051f53c0e10327703860c95c0e10d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x400b9ab69ffcec73a5ff392769bfce5f3a4ff3beb99dfce3b4a57f3ae7999fce3a3247f38b8c9efce14525bf38fd09afcea3e64bf3bef99cfcedbe653f384b398fce117e43f3855f9504afbe717ff2ef9ddeb42a6d6df38bff937ce8be675f385d3957ce3f3e65f3842f9504a8be717ff3cf9da7ccb3e777ad0bb35a7ce2ffe49f3ad799c7ceef5a1faea8f9c2004c3e71fb120f9c5d84fde708e12f79c5becdde708072779c2b24ede70a392b79cc9b4cde71f992379c2b4cf5e717930fd956bce2ffe6af3bbd692bce143e72f38bff94bce2cfe62f38abf90bce3a1e7cf3851c9aecab9e70c013679c21c499e717ff3a79c23a4a9e70ae93279dbccc89e71d7d3c79d5ea4b1e70b413479c53c491e71fe13879c26eca1e757ad3079d0ccc81e7082b3fb9c59fcbee7157f37b9c791c9ee717673bb9c54dcaee71faf33b9c287c8ee708bf3db9c7e7cb6e70bdf35b9c29ac96e7537339b9d42ccc56553738fd098dce3e32437386668f922fae717ff2eb9c2d94dae71f4926b9dd9b4eae7167f2ab9c55fccae71e4722b9c5d9cf2e715372cb9c7ebcd2e70a1f24b9c22fce2e71d0f28b9c7e7cc2e70a3920b9d2bc4fce70c012f39c21c4dce71ead2739c248cece717ff2b39ddacccce708892339c3224f4e715972d39daeccd4e77a092539c73a4e4e71f9d2939c23a4c4e70ae92139c598cf8e70a2f2e39c75f4d8e7453d2639c313ce8e70b412a39c3314c8e71ebb2239c26ecf0e70acd2c39c5d04d0e717cb2439c20ace0e7179b2839c596cc0e74fb32039c24fcff670c2d2fd9c2954df6717e5046a53ece2a1a77b3a77895ece2a6267b38ae991ececb7a7bb38ec996ece3a2224a6b5d9c30049767092339d9c5ffca767159131d9c5c64876770b33ed9c7584bb6716a136d9d46cc9b670b7f3ad9c75f4ab673bb132d9c7aec8b6752333cd9c5f2cb367173b34d9c25ec93670c5d38d9c584c2cc551b38491986ce3afa41b38f5d9face2f965eb38b9d9bace12f64eb3aa6083172ed670c012b59c5ffccd6754b32359c5c64f56770b32d59c2d04d56715972559d72cce5670bdf2959d2724c5670b7f2159ded74f967160d2ec6572ce10e26cb38ebe932ce776274b3b4598ee22a96708713259c7ab489671f9d3c59c75f4b167453d3459c7aec91671e492d995c2ce466a0c00a859c3004c1671da52059d78ccfe670b412f99dacccde6708712799c248cee677a092b99c598cce671d7d2399c3094f6671ebb2d99c876c2c116b33843892cce2ffe73338a7894cce3fc26333bf2c90cce12467d338ac8974ce3afa6d339dd8934ce3d76753384dd954ce2f9665338415914ce1156793384bd964ce14d669338b31924ce104a71338489944ce2d2261338fea904ce594a7e338f2a8f162bc6709233719c5ffc9c670ae93b19c5c64ac6715973319d27248c670bdf3d19c75f4b4673bb13519cee2494671ebb3919c244c5f1952338bff988ce15d242338b8c9f0ce2b2e5c33a4e49b0ce77120bdea619c3004e8670ae92a19c3174c86716a10b8c510ce2eba78338fd4960ce7a9a68338559920ce136670339e33940ce3b2660338529900ce130677d2bfe9c7c342b2d5fd3865082d02dfa71d9327e9c294cefa716cb2be9c332c49ad67d38bff91f4e120a1596bde9d4f4cb7a70c8535e9c2ebc97a70a6f2a095cf4e2e220ad8a9e9d774cc7a7176f21e9c7efcfba714ff2a095774ed8266dd3986e9374e10e275d38f569574e124665d3b7499174e2b0a79d38ec29674e170a69d38bc29274e15ae71d38b979474e3e5e61d38bd79074e2be27ed38bd197b4ef8a66ed3ae2993b4e2c1a76d3aaa995b4ee1a666d3853b91b4ed1a67ad39a3696b4e3e926ad3858b92b4e120a72d3844694b4e3b5e62d3a9c990b4e2b9e7cd39da09734e3c766cd3849d9334e2f9674d384159534e2ed664d384d59134e123678d3843d9634e3a864192b469c7ab491a72871064d5c34e3c0a50d3858b9834e159240d3a4e49fd4e135e5f5384469bd4e3b5e4f53bd299dd4e2b9e57538ebe99d4e3d7647538edd9ed4e2f965b538f159ad4e3d564b538f0d9cd4e3cb653538fdd98d4e3d3643538ea19f54e68da5d53857c9b54e39f24d538e969d54e4d4a1eb0aaa9c7ab4caa76a5322a9d294cf2a70a772ca9c75f4d2a71e0524a9c7aece2a71dbb28a9c5f2cc2a71e2b20a9c57acfca71e1b2f29c7a6cdca7346d2729c7d24eca70b172b29c2234cca71daf2329de64cf4a715832d29df5949de16a538a6a985f294a709af3929c75f4a4a72b0d3129c76ec84a71d2d3c315f14e147226dcae29d7a4cd8a71f492629c2c5ce8a709052a29c7c34c8a749c92229c26bcf0a7094d2c29d31b4d0a71d7d2429c7aece0a715bb2829c76ecc0a717cb2029c28acff271e2b2fc9c7aacdf2715eb27c9c786cef271f6b2bc9c28eccf270b2d23c9c2b34f72715cd2dc9c76bcd727759325c9d0e4ce72715cf29c9c560cc72758b1277850e4e18027d938e749764e29f26d938b8c9364e19421eb0bac9c7ab4ab270a7732c9c7cd48b277c833cc9c573cb327619334c9c5a3c9327726338c9c2ec4a3270831309e5864e2dd21dd8a0c9d9c4cfd271eb1057c57a4e763a0b64b749c21c49d2709233b49d504cad27178d3349c7e348d270c1f3d49daa4cb52725cb05965aa4ee5264a93851c8f372e52762932949c2414f92562938b0690a4e132e7062be49c21c4b92709233649c2b2499271f0d3a49dc58ca927098d3249c5e3489271f8d3c49c3134b12709373449c7fbc91271df13849d2724a1271ddf3049c7af48127150f3f89dd44cbe27084f3789dac4c9e2735890fbb5dc4e2d0257138618823c2ce270c012389c53a4f62717192d89c32843df16b138bae92c4e568673139c6194c4e10a663138b6990c4e10e67d138b399744e39e66d1384e59344e63da7612ba89c7ab4aa271d7d3289c7aec8a271dbb3c89c5f2cb2271e2b3489c53ac922715eb3889c796ca2270a3b3089c2a6482271dd53f09c22b4bc2724713709c76949c27085d0eec5d84e3f62) (ReplayFast.packedGroup 6 0x55eb8f68997ae15a245eb9b199e7ae11e259eb8ab69a7ae41fe49eb86189c7ae125251eb9db983062c3d7081920f5c5fa4fdd720ff2f75c7a2cddd7098b2775c562cedd70b8b2b75c764ccdd717932375c214cf5d71e532d75c734cd5d71d532575c594c6df972eb967685a02a5d708333175c28cc85d71d933e75c214cb9d70ab33675c562c99d720ff16e15d3aed62654eb94c189a0ac9d746ab2275c248cf1d717ff2c75c744cd1d716932475c2e94e1d70c932875c7c4cc1d70b7f2075c598cfed7175d2fb5c55ecded70b7b27b5c20aceed71e2b2bb5c77acced71f3b23b5c5bacf6d71ebd2db5c743cd6d70a9925b5ca60ce6d73b9729b5c9a0cc6d709c321b5dac4cfad708832eb5c313cdad70c5d26b5d864cead717a92ab5c28bccad73d4d22b5dcaac78cd796bae95828bab2d717ff34b5d1aac92d76eab38b5d5eaca2d70b7f30b5c75f482d71ebb3f35c5f2cbcd714eb3735c57ac9cd7097b3b35ddeacacd70bdf3335c2af48cd709233d35c598cb4d715e33535c7af494d71e233935c5ffca4d71d0f3135c2a6484d729833e35ce30cb8d726833635c214c98d71cf33a35c272ca8d731ed3235c268c88d716453c35c5a94b0d708c53435dbeac90d7093f3835c565ca0d7090d3035d4e4c80d76b133fd5c28bcbf57619306275beae185a4fab8b21914f2ef5717ff2f2c55eae2ffe67abb35591eae134a7bab858296eae2b2e6bab851792eae159273aba69594eaebd3263abb77890eae127e7dab8491976ae2ffe6dab8ebe936ae3d7675ab8add956ae2f9665ab8515916ae12f679ab8b3d966ae3f8669ab8501926ae2cc671aba29e946ae185a61ab85ef906aecfba6618bf55c280c2c455eab864882d02dd5717ff2755c57e4ed571e052b55c2dfccd570abd3dae51aae2c1a7aab855e9d2aab5573c673555c3174955717a9040c5caae162652ab8b418270ac5571d932155c20cc4d057cab8fc2972ae2f4a6cab843297672995720ff040c5d2ae2ffe54ab97ce992ae2b2e44ab85649e2ae2c0a58ab84919a2ae2ffe48ab8ebe9c2ae3d7650ab8add982ae2f9640ab85159fcae2e765f2b84bd9bcae3bb64f2b8b3d9dcae2cc6572b8af199caed256472bab159ecae3e0a5b2b85829acae159e4b2b85179ccae9a56532b8bd898cae1762432b86689f4ae2da25d2b85189b4ae3c623680a695c574cea5717d32a95c764cca570a532295c7a2cf25709b32c95c83fceac5692b8bff924ae16fe712b8f46944ae9392612b8bae904ae78ce7e2b8b21978ae17be6e2b9ea6938ae162a762b8bd483172ac570b833315c208c8c574c2b3d15d14f4b4571ebd3515c5ffc94571d0f3915d9f74a4570bdf3115c30b4845715033e15c2b3cb85708453615d2634e0554c2b8bff9d0ae104a542b8be2990ae189e442b85179e0ae3d7a582b8e879a0ae8fca482ba7789b632e05708712815c248cc05717ff2015c2b24ff9716052fe5d9f74df970bdf27e5c75f4ef971ebb2be5c26eccf9715bb23e5c5f2cf797082b2de5c28acd79708ab25e5c76ace79714eb29e5c57acc79717eb21e5c786cfb971e5b2ee5c25ecdb970a6b26e5c596ceb971ddb2ae5c59eccb970a9922e5c598cf39770cb2ce5c2e0cd397082324e5d4b2ce3970b6528e5d14f4c3971e4920e5c30b4fd9716092f65c24fcdd9708892765c3224ed971fb52b65c540ccd9708d52365c32e4f59715d52d65d7cc4d59717d92565c2ec4e59747e5062754b2e10e262cb849190b2e2ffe7ccb8ed29732e184a6ccb84129332e122674cb8b049532e7ae264cb86279132e12aa78cb8f2a9632e8fca68cb8ac49232e3ea217b0b865c5ffca1970b7f3065c7a3481976b133fa5c590cbe970c2d37a5c313c9e970825229e5dd2e10a6574b8b2299d2e139609a2a3a5c5fecf6971e610b7d56d2eae0a14f6b5a5c777c969767dd04cb5cd2e2ada534b907f882b2c69753d30a7750d2e18027d4b84389752e3d5a6d4b84919352e2ffe754bb0459552e1412654b86429152e3b0a794b85c29652e3a0e694b86539252e29ae714b8b979452e2f5e614b84379052e2cde7e4b8bb79792e2de26e4b8af89392e2f46764bbe299592e2fee664bb8459192ea7167a4b8e749692e3f3a6a4b84749292e15d2724b8ae79492e3afa624b9dd89092e2d1e7c4b86629712e3d766c4b8add9312e3b76744b8be59512e1456644b8f159112e1796784b84559612e2cf6684b8f4d9212e1682704b9a369412e2e82604b8fa49012e162e7f8b865797e2eb7166f8b84d793e2e146a778ba39895e2e8622678bb97891e2e29de7b8bac458288ab7172ca535c5c2b34971715cd39c5d3ecc3b5d538b860098e2e2b22438b8ebe9f62e77625d8b9bfa9b62e3d764d8b84dd9d62e2b76558b8be59962e1056458b85159e62e3b56598b8f0d9a62e2e76498b8fdd9c62e2ad6518b8b959862e3ed6418b8b3d9fa2e2e325e8bb8599ba2e195e4e8b8eb09da2e1752568b858b99a2e9866468b86509ea2e11425a8b8b509aa2e29f24a8bb6459ca2e94a6528b952098a2e106a428b8ae69f22e16865c8b8a818588ad9170a352645d1cc4e91743112a45dcbc4c91714ef2245c210cf117625d0ed75622e2c1a688b85469222efc2a1daeb845c2c5ca117096106575822e10e2408b84919fc2e2ffe5f0bb0059bc2e131a4f0b8bc69dc2e3f1a570b842699c2e189a470b86239ec2e2ace5b0b8b1b9ac2e175e4b0b8ff79cc2e197e530b8f5f98c2e3f7e430b8ef89f42e2a1e5d0b851c9b42eaa164d0b8bcf9d42e12c20996aa85c5e7cca171ead2285ca3b4f2170a2b2c85c56acd2171f6b2485c276ce2176a0b2885c73a4c2171f9d2085c2174fc170ae92f05c5ac4dc173bb12705ccec4ec171dd52b05c2834cc170b2d2305c777cf4171e3f2d05c5834fc296a0b86009282e2b22720b8b8c9482ee166620ba6059082e16827c0b8eb09702e17966c0b8be582caa98170c013a05c5a84a81708a13205ceec4881733b13c05c20d4b0170b2d3405c777c9017160d3805d0934a0177c4d053f5802e2ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa33337dc594c8df726833d7dc5a04b5f77d5b357dc313c95f71539397dd31b4a5f70a5d317dca31c85f708193e7dc24ecb9f7153b367dc5ea499f7082b3a7dc28aca9f71deb327dc2bac89f71d7b16705e3ee2ffe58fba0bd9a3ee183248fb8bf49c3ee14ba50fb907f983ee2f5240fb8f459fdee13165f7b8ac59bdee17164f7ba3989ddee3b26577b8bc999dee10a6477b8f299edee39a65b7b8a799adee14e64b7b84a59cdee1466537b8b2998dee4d06437bbcbd9f5ee189e5d7b8a9c9b5ee3afa4d7ba55e9d5ee3d76557b8be5995ee29d6457b8af58b382f2f708012cbdc7ec4d2f77d5b24bdcbaf4e2f7168128bdc2914c2f715e123fe505ee10027e7b8b56979ee3d5a6e7b8f11939ee1246767b8559959ee2d66667b8f59919ee3b267a7b8bc9969ee10a66a7b8ac9929ee1066727b8ed9949ee18e6627b8f45909ee3c967c7b8b65971ee3f666c7b8b69931ee39e6747b9341951ee2ada647b9c99911ee13da787b8f76961ee2a76687b8515921ee3af6707b8e9e941ee157a607b8b31901ee2bc67fbb84d197eee2c8a6fbb8bcc93eee18b277bb864c95eee2bc242dab3ddc20048f771fb13dddc5ffcb7771fa535ddc29949777153939ddc313ca7777d5b31ddc5a04877717413eddc5784bb7715e536ddc7b049b771da93addc2e44ab771f5132ddc74448b7708f13cddc5744b3770acf34ddc540c12f149bb8b569c6ee3d5a51bb8bff986ee3e8641bb8bae9faee71865ebbba759baee772e4ebb84299daee189e56bb84e599aee2a7246bb98f69eaee2b865abbb31d9aaee18324abb85599caee3b2652bb8f4598aee2ada42bb84f69f2ee3dda5cbb9a958d3f2d9770801265dc7ec4e97716ad2a5dc788cc97717ff225dc7c74f17757db2c5dc2974d17714dd245dc2dfce1771f9f285ddc0ecc1772683205dd20ecfe7738c32f9dcee5cde7774eb279dc214cee771d332b9dc2eccce770873239dc73ccf67709cb2d9dc3264d67731ed259dc270ce67715c3299dd98ecc6770c19219dc2accfa7715b32e9dcf19cda771d93269dc794cea771fe32a9dc204cca771593229dc7a2cf27717f32c9dc5a94d277156d249dc2914e27717ed289dc7fb4c27708f1209dc7e64fc7773e32f1dc5654dc770b95271dc7644ec7716812b1dc2c841891663b8400918ee2d5a7a3b8fff968ee12526a3b8f14928ee2ada723b8f45948ee1716623b8ec9908ee3ca67c3b8559970ee2de66c3b84f9930ee2ca6743b840c950ee2d02643b8b90910ee2b2a783b8ef2960ee116a683b855a94f8a907717ff330c5c0ee2d5a503b8519980ee6506403bb0fe9ff6e10a65fdb840e8da0adfb71f2127edc30c42b2d77db8bff92562afb717ff33edc7e7c8fb71ebd3dedc743cb7b7529b35edd776c97b7268339edd726ca7b752eb31edc305487b70c4f3eedc54e4e6b55ddb84009b76e2d5a4ddb8bff9d76e9cb655dbb9ad9976e2aca45db85329e76e2a7259db86279a76ea5d649dbba759c76e16fe51dbbe6d9876e125241db8f149fb6e2ada5edb8f459bb6e13164edb8ac59db6e171656dba39899b6e3b2646db8bc99eb6e10a65adb8f299ab6e39a64adb8a799cb6e14e652db84a598b6e2ca642dbbead85a02f9b717ff2e6dd036cd9b70c19266dc5fa4e9b72ebd2a6dc5ea4c9b71fa9226dc2114f1b70a2f2c6dc2b3cd1b70c43246dd6984e1b70c5d286dc31ecc1b717cb0b9d5036e15667f5b8b5997d6e3d666f5b8ec993d6e2f26775b842995d6e2b26675b863991d6e3c967b5b8fd996d6e2da66b5b8e7992d6e9482535ab9add13acb2d5535b840098d6efab6435bb8ad85a02fab71e232eadc2ffcdab7086926adce4b4eab709112aadc7b14cab70b9122adc5b64f2b708d92cadc2664d2b70a7d24adc778c2d49715b8fd89456e2bc2615b85c89056e3a227e5b84789796e148a6e5b8e9e831629cb70c013b2dc21c4acb716ad332dc7ab48cb71e233d2dc248cb4b717ff352dc305494b7179d392ddec6ca4b70b7f312dc5a4c84b757ab3e2dc2594b8b715a5362dc7e9498b70a653a2dc54e4a8b70a23322dc313c88b70c7b3c2dc29ecb0b717cb342dc20ac90b70bcb382dc76aca0b7097b302dc29ac80b71d3d3fcdc2af4bf37166337cdcc9349f3715e33bcdd466caf370ab333cdc5acc8f371eb33dcdc764cb737179335cdc214c9737159339cdc7a2ca73716cb31cdc7ecc87374a413ecdc55b4bb3709a336cdc2f7c9b3709293acdc5914ab371f1532cdc78b48b370c593ccdc2d04b337160934cdc7b8493371dd138cdc33342b11519b84009866e2d5a419b8bff9fa6ee4365e9b84949ba6e3c524e9b8ab69da6e1716569ba39899a6e3ca6469b85ef9ea6e2ca65a9b858a9aa6e2d024a9b849f9ca6e10d261eaa94dd706cc5370c15384d50a6e19267c9b8f898598ab93716ad364dc20cc99370a333a4dc764ca9370853324dc2acc893709f33c4dc562cb137156d344dc83fc91375415060c5c26e2d5a509b8bff9826ef636409b85bf9fc6eac365f1b93419bc6e10664f1b85199dc6e3b26571b842999c6e1566471b8ac59cd2af63716ad2d8dc788cd63717ff258dc7ffce637175d298dd6b34c63738c3218dcee5cfa370bdf2e8dc214cda370b15268dc272cea37093f2a8dcc7b4ca3709c3228dc570cf2370a832c8dcf19cd23709a3248dc3064e2375e63288dc57f4c2371e29208dc55b4fc371e8b2f0dc764cdc3716f3270dc27ccec371de50aca5586e2ffe661b8b499186ed4367a1b86279686e2a72596ab50dd1f94943752eb300d5c86e3c46521b860c9886e41fe421b975e9f06eee96158aae0dc5ffcd83764eb260dc54e4e8370b392a0dc313cc8371d0f220dd1f94f03774eb2c0dc2dfcd03752eb240dc9a0cc035701b8bd89406edbd60bb0b00dc200480371fb13ff5c5ab4bfd717ff37f5c32349fd715973bf5c24fcafd717b133f5c2ec48fd716313df5c24c4b7d708f135f5c234497d7363339f5c5a04a7d7156d31f5c83fc87d715933ef5c24a4bbd73a03060c5b7ae10024deb8fd89d7ae2d5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7b2073dc2ccfecf17cb2fb3c2f2cdecf173b27b3d30cc16817767860095d9e124667678bff91d9e3c767b67849d96d9e2a766b67859d92d9e2f967367841594d9e145663678a9590d9e2ed67d67863d9759e3bd66d67848d9359e15d675678ebd9559e1256656795369159eb4c279678b069659ec8ce696786279259e2e22716784289459e39a661678ec99059e2b267e678aa99799e3e666e678ff99399e141676678b459599ef33a6667b6339199e10fa7a67863e9699efc2a6a67b9389299e157a7267849f9499ee16662678b319099e14867c6785a09719e2f8a6712b633d33f498cf16d53a33c5854a8cf1e150eb45919e180244678ee29e19e2ed258678e8c9a19ee166486786549c19e16825067854c920a2c0cf17112033c21f4ff4f5447042857e9e145e6fa78bfc8565a9f4f4c6d3bd3c7c74978d57a78bff99e9e11ee47a78b028565af74f7cab05b256e9e10026ba78eca92e9e172a73a78f0a97682a74f080131d3c564c874f0c733ed3c94742d015da784009b69e3f624da791c69d69e11e255a784889969e3bc245a78b409e69e3c520c58acd3c5ffcd34f77db24d3c7e7ce34f17ff28d3d5864c34f1fb120d3c5ab4fd4f1ead2f53c5ffcdd4f15972753d9f1ced4f08f72b53da89ccd4f45272353d31b4f54f0c352d53c24d4d54f0bdf2553d1cc4e54f43112953ca32cc54f4fdd2153d9f74f94f20ff2e53c214cd94f66612653c5b4ce94f0a332a53d2904c94f093f2253c3144f14f08512c53c564cd14f0c532453c3234e14f0b112853c764cc14f0a532053c23c4fe4f0b332f93c2accde4f15732793c5bccee4f09732b93c2784ce4f09092393c2c24f64f4cab2d93c3064d64f17b12593d8204e64f156d2993c27b4c64f1d292193c7bb4fa4f0acf2e93c7c14cc8d6d278be99349e9a56752785299549e12ba65278b348d13a8a4f17ff3c93c2994b24f15393493c2ce4924f0c4f3893c743ca24f47e53093d9f74824f52eb3f13c2f7cbc4f09353713de89c9c4f160d3b13d641cac4f095d3313c31a48c4f60472bc35e89efc8e1eacad13c300c2cc56a278f569289e2ffe72278f8e9489e3ada6227a7e39089e14ca7c278a9c9709e16726c2786279309e3a1e7427a3f29509ecfba6427a9759109ebd32782785ef9609e126a6827abed9209e2c1a7027bcc39409e14466027abc39009e14f67fc7841597f1e2ad66fc7850d91e1a9f8f17ff3be3d65acaf8f093530d559f1e2e7247c784429ef1e9a8e5bc7bee39af1e98da4bc7be559cf1e3a7a53c78f5e98f1e157a600aa1e3dbf142d597dc786009771e2d5a6dc78f569371e2ffe75c7861a9571e126a65c785ef9171e8e6279c794659671e2ada69c784f69271eb18e71c78bd89471e176261c7bf0a9071e3ea27ec7849f97b1e191a6ec7b32393b1ec88276c78f7695b1ebd3266c7851191b1e18f67ac7853d96b1e2f966ac7841592b1e179672c78b9d94b1e29b662c78aaa90b1e3aaa7cc784ba9731e98666cc78a819331e168274c785679531e2e8264c7b8599131e19a278c78e749e5aab18f08013463c3004918f1ead3863c5ffca18f160d3063d991c818f64413fa3c7bb4be8f5e9937a3c288c9e8f0c7b3ba3c5f2cae8f0bcb33a3c5cec8e8f1ebd3da3c743cb68f4c3335a3d791c968f0b4139a3d2904a68f174131a3dc2cc868f08533ea3c5a04ba8f17a936a3c2d4cb1414d478b569d51e3d5a55478bff9951e3e3a454784d69e51e98da5947861a9a51e126a494785ef9c51e8622514794659851e2c2a4147be239f91ecc8e3b40af23c564cdc8f1f932723c764cec8f08532b23c734cefb1664784919191e3c767a478a9d9691e2f966a4785159291e18f672478ebd9491e144662478b119091ea3e22cdcbe23c5ffcb88f160d3623c7a54988f0c8d3a23db1a4127d54478e699911e3b2644478ff99e11e14165847bcce85b52d08f1fb12423c788ce08f0bff2823c7ffce50d604785599011e3d667f878ec997e1e10a66f878ac993e1e2aa677878b699121aaf0f490733c3c78a4183147878b569ee1e15665b878b599ae1e3d664b878ec99ce1e2f265387842998e1e2b26438786399f61e3d165d878f259b61e12a64d878b699d61e39e65587a5209961e2ada4587849499eeaf30f08012cc3c83fcd30f169524c3c7a2ce30f098b28c3c562cc30f0b8b20c3d1cc4fd0f1d932f43c5e4cdd0f08532743c794ced0f1cd32b43c53cccd0f0a732343c252cf50f16532d43d5eec18a16a878af085a02950f62ab05595ca1e3c5252878af098a1e172242878e889f21e11e25c8785229b21e18b24c8785cc9d21e167a54878ab19921e2eb216a4a243c2004f10f17ff2c43d821cd10f16812443c7454e10f09112843dbf6c471960878fd89021e2ffe7f078af097c1e17226f078acb93c1e3a2277078bd895c1e11a208f0b383c2e2411e147078b6885ec2f60f0bff2d83c5ffcd60f1fff2583c2acce60f1eb32983c764cc60f08532183c20ccfa0f0c732e83c5b4cda0f150b2683cbc0cea0f1d112a83c7b14ca0f08512283c5b64f20f087d0b1a5641e2ffe6907af0387e7a920f08013883cb70ca20f08193083c2e2c820f086939755f81e85360922af03c5ffcdc0f6207330c5381e1002760784199581e14666607ae4d9181e3b267a0784299681e15666a078ac59281e41fe720793169481e2e420818b103de01cc7f542078e699f01e29e65c0785399b01e12964c078b299e5eae80f47312a03c28d4c80f20ff2203dbf647abd78078b569601e3d5a680784919201e2ffe70078e899401e2d26600786499001e3e267ffb85bf97fee2cc66ffb8bae93fee3af677fb9dcb95fee145667fb8ae191fee2a767bfbb31d96fee3dda6bfb860c92fee13da73fb855994fee423a156cb1fdc200487f716ad3efdc5ffcbbf749bb36fdc2dfc9bf778fb3afdc24a4abf71e2932fdc55b48bf71e8b3cfdc262cb3f7158b34fdc2e2c93f7473138fdc764ca3f7179330fdc214c83f71e533f7dc734cbdf70ab3377dc53cc9df70a733b7dc252cadf7) (ReplayFast.packedGroup 6 0xa2f26bbc9fb45c0575778400955de180265778fd8915de2ffe7977b859965de168269778acb925de2c4271778f86945de2d0261778bd8905de2bc27e77846891ff2bcef0c01373bc5ffc9cef6c193b3bc2ba4acef0845333bc2d048cef16a905675e9de10025a778fd89a9de2d5a4a778bff9c9debd6e5277841c989de2e7242778a9c9f1de16725c77847b9b1de189e4c778e879d1de3c0a5477bf5b991decfb24477ad669e1de7186587795a19a1de2eba487784299c1de4d065077abc3981de2da6407784399fede2ce65fb78e799bede2c964fb78aa59dede139657b7855999ede63da47b78ec99eede2b265bb78f459aedecb6e4bb784d69cede125253b7bead98ede2d0243b78af09f6de17225db78e889b6de11e24db785229d6de2d4a55b78bac82e62cb6f16ad22dbc788cf36f68472cdbc55b4d36f6eb724dbc31a4e36f162528dbc5914c36f53a720dbc7ef413457eb78bff90f62bd6f7bd72c5b5bade10024eb7abc39dade718656b795a199ade156646b784299eade4d065ab78ec99aade2da64ab784399cade39e652b78b2598ade139642b7b4239f2de2b265cb798f69b2de2d024cb78b529d2de122254b78f62995f2c96f17ff285b512de126a78b7abeb87e7ab16f17ff345bd90dc916f08f7385bc7814de6d50b7849a982de3f3e40b785ef9fcde2ac25f378bae938dade6f17ff279bc7e7cee6f17ff2b9bc5584ce6f175d239bdc4dcf66f63372d9bc7af4d66f1d0f259bd6b34e66f0bdf299bc24d43af963378f5690cde2ffe7d378f5d974de2f966d378f1d934de3dda75378f8e954deb2d66537861a914de126a793785ef964de8e626937aa80924deb6625316b89bc7ab4a26f17ff309bc75b4826f09ed3f1bd38dcbc6f0bdf371bc24d498d94e3784009d8de2d5a56378fff998de146a4637a3989e8de86225a37aa809a8deb1b24a378ab69c8de10a652378b0a988de899a423785199f0de132a5c3785869b0de4d064c378b609d0de94825437a43487792c86f1ead221bc5ffcf06f1f9f2c1bc565cd06f47d7241bc2f7ce06f0935281bc75f4c06f1ebb201bc5f2cffaf1e3b2febd3f5cdfaf1d6d263653f5e3d5a77d7bbd387bb2afaf0bdf33ebc565c8faf096124e45ef5e2ffe5618adebc5a4cd7af5af131eb52f5e100273d78b3094f5e18c21680b1ebc5ffc87af51e73eebc2974bbaf14dd36ebca31c9baf16dd3aebc5774abaf1f9f32ebc78ec8baf093b3cebc54ecb3af0b3b34ebc23dc93af17cb38ebc20aca3af0a2b30ebc54ac83af16393f6bc25acbdaf0c1b376bc31ec9daf0b6b3b6bc77acadaf091b336bc23ec8daf0aeb3d6bc75ecb5af092b356bd256495af17ff396bd135ca5af15f9316bc299485af0b053e6bc28bcb9af4617366bd4c5c99af0bdf3a6bc24d4a9af77e7326bdaa5c189d44d78bff9e35eee2e58d7b72b9a35e2b4a48d78a9c9c35e167250d786279835e3a1e40d7afab9fd5e8f4e7e16afabc5ab4deaf17ff27abc26b4eeaf0c692babd1e9cceaf080123abc5ffcf6af52eb2dabd5e1cd6af0ab325abc5acce6af1eb329abc764cc6af179321abc214cfaaf15932eabc554cdaaf1fb326abc292ceaaf16d32aabc73cccaaf684722abc5a04f2af16212cabc2444d2af1d1524abc7c84e2af1ee928abc8e34c2af083120abc2cc4fcaf1ef92f2bc290c127d6e578b569395eb92e765784d69595e2ffe6657b24b9195ea62e7a5785ef9695ee72e6a5786279295e18d27257840c9495e156662578b599095e3d667c578ec99715e2f266c5784299315e2b2674578aa99515e106664578fd99115e149678578b699615e39e6685784009215e124670578bff9415e3d7a6057855e9015e3a1e7f978b3197e5ed08e6f978fc193e5e2f8a77978b4095e5e2a266797848891e5e3a2a7b978f9096e5e185a6b9791c692e5e1662093eb9cbc2004a72f0c0131cbc248c872f17ff3ecbc7714bb2f4de736cbc58449b2f0c913acbc7af4ab2f0abd32cbcb3848b2f0b413ccbc743cb32f166334cbc5ea4932f174138cbc7e0ca32f081930cbc544c832f0ab33f4bc7accbd2f0c2d374bc764c9d2f08533b4bc24fcad2f1593334bc554c8d2f238d3d4bc2454b52f2bad0b405aa5e2d5a4a978bff9ca5e3d7a52978e8798a5ef1f64297abc39f25e125273faae4bc5ffcd92f6497264bd4c5ce92f44972a4bc24d417bd64978bff91e9a892f09233c4bc5ffcb12f5e07344bc5834912f1ebd384bc2af4a12f1d0f304bde3ec812f16633f8bc58a4be2f1f83378bc2b3c9e2f150306115dc5e2ffe5717851799c5e17f24717a30b9ec5efc2e5b17aa8b9ac5e189e4b17a98b9cc5eefce0bdea98bc5ffcc62f0a35218bd1cc4fa2f55012e8bc214cda2f16d3268bc28ccea2f3933330c5545e2d5a65178bff9145e3f527917840c9645e156669178ec99245e3d1671178ab69445e3d7a61178e879045e1252417abf0bc5ffcbc2f1539370bc2ce49c2f0c4f3b0bc743cac2f52eb330bd1e1caf0d46178b569e85e2ffe5a1784d69a85e2cd24a17840c9c85e156652178b599885e3d6642178ec99f05e2f265c1784299b05e2b264c1784199d05e2ee654178fd99905e149644178b699e05e39e65817a5209a05e17be4817aff39c05e2a725017859c9805e189e40178e879ff9e198a6be6aff3c5ffcdfcf47e727f3c313cefcf4de72bf3c3244cfcf09e9167051f9e2ffe7be7866296f9ecc326be7840092f9e2d5a73e7b42394f9ea74e63e78b4090f9e2d3a7de784889779e3ef26de78e9888e329bcf09233af3c7af4abcf0abd32f3c2a648bcf77bd0b315e79e100259e78eca9a79e172a49e78a909c79e11821680a8f3c5ffcc3cf59a720f3c57e4fdcf17252f73c7c94ddcf1e252773d5e9cedcf1de92b73c5ce4cdcf1f9f2373d3e9cf5cf0c352d73c24d4d5cf0bdf2573c22f4e5cf5fa72973c5ffcc5cf15792173c565cf9cf1ead2e73c5ffcd9cf0c052673c2b3ce9cf77672a73c7bb4c9cf1f1d2273c310cf1cf1ce92c73c5ffcd1cf7cb32473c3004e1cf5a612873d9104c1cf)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c32337c220cf4df5a9d2d37d52bcd4df0acf2537c24fce4df0bd12937c5824c4df486f2137c2f7cf8df09352e37de2bcd8df16db2637c7b6ce8df17cb2a37c20acc8df1ebb2237c24ecf0df157b2c37c8c04d0df7e070ebe521bead5e16acb837c3004a0df08713037c5ab480df17ff3fd7c7e7cbf5f1f0d37d7dc2bc9f5f17b13bd7c2d04af5f15d333d7c5f4c8f5f1fd33dd7c764cb75f0a5335d7c794c975f159339d7c7a2ca75f16cb31d7c2fcc875f0acb3ed7cf874bb5f31ed36d7c270c9b5f15c33ad7c220cab5f5a9d32d7c2b3c8b5f0bd13cd7c5824b35f54af34d7c24fc935f0cb138d7d6abca35f7e0730d7de9dc835f23013f57c24ecbd5f082b3757c7b6c9d5f78af3b57c2f7cad5f0a353357c76548d5f5ba73d57c7a742ad95aaf8bff9aabe12f64aaf8ebd9cabe2f9652af851598abe2ed642af8a9d9f2be46025cafa6979b2be2e324caf861c9d2be3ed20c4eaa57c5ab4c95f326f2257c7a0cda5d78af8b8a962be145a68af8606922be3b6a0a0cb857c5ffca15f1f0d3057c5ec4815f15d33f97c7f4cbe5f1d933797c794c9e5f1e8b3b97c5b2cae5f0acb3397cf8748e5f31ed3d97c270cb65f15c33597d6a74965f17d105675ccbe1022532f8bf282882c65f1d931ceb50cbe15224de6be97d58649a5d5d2f84d19b4be13fa156ca697de33cea5f5af12a97c5ffcca5f49592297c5ffcf25f57cf2c97c7994d25f44b72497c5ffce25f442f2897c7e7cc25f17ff2097dff4cfc5f17ff2f17d58bcdc5f08f72717c75f4ec5f08bd319b558be3c46662f8bff918be2e0a7a2f8e82968be2b2e6a2f8567928be145e722fb467948bea656622f8a92908be2d8a7c2f8ae9970be3fa66c2f8ec9930be3ca6742f8b65950be1596642f9bdf8268a885f17ff3c17d5f64b05f175d3417cf874905f08f73817c7a2ca05f17053017c7414805f1d933fe7c565cbf9f0acf37e7c28bc9f9f15d33be7c7c34a65557cfbd3b99f3e3a2647cf85d29ef3efc0e5bcf8abd9af3e3af64bcf85bd9cf3e105653cf851598f3e3c5643cf8ef59f73e2a765dcf8b759b73eb39e4dcfabec9d73e2ffe55cf8bae9973e11ee45cfbe679e73ec81e0c4eace7c5ab4d39f17ff24e7d933ce39f7acf28e7c30d4c39f093520e7c7e7cfd9f0bdf2f67d1cc4dd9f43112767c917ced9f44cd2b67c2e54cd9f15c32367c7fb42ad97acf8f5696b3e2ffe6acfa96792b3e11ee72cfb65d8ed02a59f7ccf3167c5ffc859f6b4f06275f33e3d5a5ccf8f5e9b33e117a4ccf854c9d33e3dda54cf847487762c99f17ff2267dff4c3f3d78cf8ab29633e14ca7a76b467c788c919f532b3867c574ca19f0bd33067c7f4c819f1d933fa7c214cbe9f1e5337a7c5b2c9e9f1cf33ba7c2b2cae9f31ed33a7dcaac8e9f16a53da7c311413455b4fba2785a92d69f7a7725a7c744ce69f0ba529a7c3194c69f7e0721a7c25ecfa9f157b2ea7c75ecda9f17cb26a7c20acea9f0a2b2aa7c5dacca9f0c1b22a7c246cf29f1f3b2ca7c30acd29f1feb24a7c54ece29f17ff28a7c7e7cc29f495920a7c5ffcfc9f15972f27c7c34dc9f47d72727c2f7cec9f66192b27c7ab4cc9f17ff2327d813cf49f0acf2d27c32e4d49f08452527dd13ce49f16a52927c3314c49f0a2f2127d413cf89f0c012e27c5c64d89f70b32627d7f4c29f1744f8a799513e39e6644f8ec99113e10a6784f8f459613e2d96684f84659213e2b86704fad4e8270aa09f6c191da05813e871e404fb9879fe3e831e5f8f8b659be3e2b964f8f8ec99de3e3ca6578f8e6999e3e2ba6478f8ba59ee3e3c665b8fbabb9ae3e2f624b8f8ae19ce3e821e538f8fa898e3e3dfa0978a1c7c564cfb1f1d932ec7c574cdb1f174b26c7c5ec4eb1f0bb12ac7c570ccb1f09c322c7c7d44f31f08312cc7c7bf4d31f088324c7c25e4e31f167928c7dd83cc31f4ca3055c5063e10027e8f860097a3ee61e6e8faa4793a3e3e32768f8e8c95a3e1542668f85a091a3e2e827a8f8ae096a3e2d026a8f84bc92a3e1222728f8f7e94a3e2b86628f846590a3e15967c8f84299723e3ca66c8f91c69323e3fa6748f861882ec2a91f0c013247c7ab4891f16a93c47c7aa4b11f410f3447c2d04911f1eed3847c7c54a11f0c5d3047c220c811f09c33f87c9cb4be1f174b3787c232c9e1f0acb3b87c764cae1f08533387c794c8e1f08333d87c31ccb61f1e733587c5b4c961f1fd333bb5cc3e29e6530f8e7998c3e15e6430f8ec99f43e10a65d0f85299b43e10664d0f85e99d43e1196550f8f699943e2f62450f8ae19e43eeaee590f8fa89a43e3dfa490f84bc9c43e2cf2510f850c9843e54da0ab8a087c3004fc1f1ead2f07c5ffcdc1f5e772707d03dc3dd9760f8f569583e2ffe660f8ac99183e3f267a0f8b299683e3b266a0f84299283e3ca6720f8a799483e2e96620f84e59083e17167c0faf3b9703e2b866c0f84e19303e3dda740fad4e9503e3d520aceb207c5ffc881f580f3c07cfbb43f3d580f8bff9a03ec3ee480faf5b9c03e2e0a500f8e829803e159e400f85179ffde2b2e5ff786629bfde15924ff78f5e9dfde3a1e57f7842299fded7ee47f784299efde39e65bf784e58f52ad7ef080125fbc7e4ce7ef0bd329fbc2dccc7ef08f321fbd97dcfbef17b12efbc26c4dbef0cc326fbc78c4ebef1db92afbc5ca42d0165f78400917de19a279f78b68967de2d0269f7ae95927de12d271f785d8947de11861f78b0fbc5ffc83ef1d133f7bc7994bdef7e07377bc25ec9def1d7b3b7bc5f2cadef0a2b337bc5dac8def0c2b3d7bc54ecb5ef1f9f357bcf87495ef1e8b397bc262ca5ef158b317bc762c85ef0b8b3e7bc764cb9ef1793367bc214c99ef0a533a7bc794ca9ef1cd3327bc574c89ef14f33c7bc29ccb1ef1f73347bc28cc91ef09cb387bc25cca1ef1653307bc9a0cceed40f784d49fdde3d525f7785a09bdde159e4f778a749ddde108a5777bc0c828baceef1ead23bbc5ffcf6ef1ebd2dbbc22f4d6ef1d0f25bbc7bb4e6ef757729bbc5ea4c6ef6c1921bbc73a4faef16252ebbc2114daef) (ReplayFast.packedGroup 6 0xa2f343fc582490ff1e75383fc7824a0ff1efd303fd87f480ff1ec33fdfc23c4bf7f0acb37dfc28c49f7f1e533bdfc7f4c176157bf860099efe10e247bf8bff9eefe159e5bbf865c9aefe17524bbfac779cefe3d0253bf851798efe29f243bf8e7c9f6fe14925dbf84a187ac2db7f0c0126dfc248ceb7f17ff2adfc2af4cb7f166322dfd2afcf37f0b652cdfdeafcd37f0acf24dfc32e4e37f1f0328dfc2ea4c37f1f4520dfd63bcfd7f0c212f5fc7824dd7f0ccd275fc28bced7f1e752b5fdd7bccd7f0975235fc5bd429f17abf860096afe2d526abfa65f82d02957f0871395fc248ca57f1ea5315fc3094857f09133e5fc5824b97f3ef1365fcd6a47ae14cbf86009d2fe10e254bf85b2992fe128a44bf8b049e2fe112258bf8f168a942d17f1619319f522fe2ffe70bf8e82942fe2e0a60bf8517902fe159e7f3fa99597cfe2ba66f3f8fe993cfe3b26773f8f2995cfe3d16673f8b6591cfe15967b3f9f0e9213ab67f1513359fc7af4967f162d399fc2a646c95533f8ba588e9ac67f0c01219fc5ffcfa7f703f2e9fd1f5cda7f0bdf269fd04fcea7f0acf2a9fddf7cca7f093f229fc7a34f27f17352c9fd4e4cd27f0a2f249fc53a4e27f0b41289fc5f94c27f388d063a504fe18027e3f8bff978fe8c7e6e3f85a0938fe3ed2763f8a74958fe189e663fac77828ba8c7f1fb13d1fc21c4b47f17ff351fc5d04947f17e5391fc2884a47f1ee1311fc2044847f1fe13e1fc743cb87f1609361fc7624987f432f3a1fc313ca87f65bd321fc5ec4887f0cd13c1fc23c4b07f3681341fc20cc907f091112d05c0fe1802503f8bff980fe1872403f851c9ff7e189e5fdf8e879bf7e3ed24fdfb99782d02efbf09232befc5ffccfbf0abd23efc598cf7bf32a52defdb77cd7bf0bdf25efd1f5ce7bf0c3929efc28e4c7bf0c4f21efc743cfbbf17692eefc791479496ddf84389377e126a75dfb5f79577e185a65df8b049177e4d4a79df8a899677e865e69df84a1857a293bf0c0138efc21c4a3bf17ff30efc7e7c83bf1f0d3f6fd0d7cbdbf655f376fc20c49dbf0ca13b6fc2ec4adbf0b41336fc574c8dbf17d33d6fc7f4cb5bf1dc1356fc764c95bf0a53396fc794ca5bf709f316fc564c85bf1e8b3e6fc5b2cb9bf0bf3366fc2b2c99bf7a773a6fcc7b4a9bf2301326fc570c89bf09c33c6fc78ecb1bf093b346fc54ec91bf1d3b386fc7bf4a1bf486f306fd6a7481bf54af3fafc5f2cbebf082b37afc28ac9ebf1e2b3bafc2f7caebf0acf33afc24fc8ebf0c1b3dafc23ecb6bf1d7b35afc206c96bf6bef39afc79e4a6bf160931afc2ac41571435f852e9f57ee13e7a76aeafc5884dabf47070b405357e3f62755fba5a9557e2c625706b2afc30048abf08713cafc248cb2bf17ff34afdbc7c92bf0b4138afc5d04a2bf1dc130afc2f0482bf709f3f2fde9dcbcbf2301372fc73749cbf1edd3b2fc7864acbf1e3b332fc24ec8cbf153b3d2fc74ecb4bf17cb352fc20ac94bf0a2b392fc78aca4bf0c1b312fc326c84bf08db3e2fc576cb8bf0bbb362fc77ac98bf091b3a2fc2e6ca8bf095b322fc23ec88bf0aeb3c2fc75ecb0bf081b342fc7d6c90bf659f382fc24fca0bf1e8d302fc5cd480bf0a953fcfd4e4cbf3f0c7537cfc59d49f3f0a2f3bcfc3334af3f08cd33cfc58248f3f16633dcfc7c0cb73f0c2535cfc7af4973f14f939cfd328ca73f1d0f31cfc2ee4873f16133ecfc28e4bb3f0b6536cfd1f5c9b3f16493acfc2f7cab3f4cef041a5967e2ffe459fab0c9e67e1246599f8bff9a67e8fae499f85ef9c67e3d7a519f855e9867e3a1e419f8b319fa7e59c25e9f86169ba7e189e4e9fad4f9da7e159e569f865c99a7eb1de469f85179ea7e2f8a14f8ad4fc2004d53f0871254fc5ffce53f6bef294fcca94c53f1609214fc544cf93f1d892e4fc220cd93f0943264fd96f4e93f0a2f2a4fc2ae4c93f0bb1224fc78c4f13f1e792c4fc5a04d13f1efd244fd8cbc2b25709f8bff9427efc0e609f8ebd9027e14567f1f8a9d97c7e46027d2eb78fc30049e3f17ff3b8fc2a84ae3f08a1338fc5a848e3f751f3d8fc2e94b63f7e07358fc55ec963f1d7b398fc20aca63f0a2b318fc77ac863f153b3e8fc8c04ba3f4d2f368fc30e49a3f1fd906275d47ef4ee551f91809947e39ba451f848c9e47e3c76591f849d9a47e2a76491f8e9d9c47e2f96511f84159847e1456411f8f159f87e18365e1f846d9b87e2bb64e1f8ef59d87e1236561f84ad9987e10f6461f847d9e87e15d65a1f8ebd9a87e10364a1f8fad9d07ae43f15d3290fc7f4cc43f1d93210fc794cf83f1e8b2e0fc5b2cd83f0acb260fcc7b4b705741f84389507e1246641f8bff9107e9dde781f8b049607e3c12681f86669207eebde701f8f5e9407e3a1e601f851c9007e8fae7fef85ef97fbe9bce6fef862793fbed7de77ef856795fbe197267efac7791fbe145e7bef8b7c96fbe128626c0b5f7c248c97df094539f7c31e4a7df097931f7c2ae487df0b033ef7c598cbbdf094336f7c5f149bdf0c2d0a895d7be3f6255ef8bff997be127e45ef8f469e7be2e6a59ef853a9a7be3dfa49efb0fe9c7be11e251ef8b18987be176241ef8fe99fbbe64de5eef8f299bbbe2e26236ea777c248ceddf17ff2b77d33bccddf68ef2377c24fcf5df53932d77c28bcd5df0bc52577d328ce5df1d432977c584cc5df08352177c7f64f9df0bdf2e77c7af4d9df57a923eb533be2ffe74ef849a953be17be64efa3eb913be187278ef92488313ab1df0cc534675a3be2ffe48efb0779c3be17be50efbdeb91f5ac1df0a2d1dc4503be3ea2636ebfb7c30acbedf092b37b7c28ac9edf152b3bb7c75ecaedf0b3b39b759dbe2f56476f84359edbe14565b6f8a959adbe2a764b6f8bbd9cdbe4602536fbf039e9dac6df0c0121b7c21c4fadf17ff2eb7dc1bcdadf15c126b7c7e7ceadf0b412ab7c7c34cadf0ca122b7c5ec4f2df15d32cb7c5f4cd2df1fd324b7c764ce2df0a5328b7c794cc2df159320b7c7a2cfcdf16cb2f37c2fccdcdf0acb2737cf874ecdf31ed2b37c270cccdf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8353a0c2a0d8e831e8b43a0c5b2cba5dfb4184fe8268b768344cd39e276d0612ee9b418b9cbad064602ab418a9db2d0614568b418ebdbcd068826d680d9a0c75dda683097749a0c28d5c683541351a0c20e58683431141a0d1cc4d8f9fd41bcb1af5076a82dd4184bda75062ef6ed418be5ab5062a56cd418feda350610d6f541aed6892736a83be816aa0ed9052a83713d72a0c25954a8315a562a0c5ce50a8316577ca0c285d72830ac96ca0c241532830abd74a0c7ab55283092364a0c598d128308bd78a0c7bb56283097768a0d1f5d22831f0d70a0c75dd42832a0360a0c5f3502831fdb7f20c5f2d7c831f7b6f20e39053c83206d7720c2ddd5c835393043b739062cc68e418f56bd906ca8a3b40db20c248dac830a5d4b20c7af5cc8308bd5320c2af58c83157d4320eba05f48316635d20f1e05b483247d4d20c28add483172b5520c7dad948309db4520eb605e4830c015920c7ab5a48317cd4920ca80dc4831fdb5120c5f2d848308ab4120c57adf8831e5b5e20c7dedb883a8414e20c8c05d8831eed5620c25dd98833fbb4620c5675e8831d9d5a20c81b5a8830c254a20c20d5c88308775220ca6e588831ff94220c7a85f0830c0d5c20c285db0830b774c20c2b25d0831f0d29c96a1061802c8418f56a21062f92f0418fe4ac1061052d0418ec0a41061082e0418e76a81062caec0419620a01061002ff818ac8afe06182edf818eb0a7e061592ef818482abe063e1acf818a8ca3e06134af7818b82ade063a0ad7818eeca5e0616aee7818faba9e07b3021d56e3c0c30050f031ead7dc0c769577035dad6dc0c5b2537031dab75c0c2ead570317cb65c0c20ad17031fdb79c0c32ad67031deb69c0c256d270308fb71c0eb605470317cd61c0c2cb5070315137ec0c79557b0328516ec0cf5c53b031fc976c0c20a43bb1ad818f56b36074b028d81cac0bd60639dab581860bb56068fae2c40cac0c8c05cb03fe8104bb696063aeec5818feb88c030b030b2b7cc0c5dad73031d610a8c76606108a99818662ba606b69ea98198f6b26062d96898184e5bc6063b26b1818429b46062ba691818fc9b86068e0e7be0d0c0c2af46499c1818f5085a4303030905050b7fa076d021d76df40c20e5bd030a394f40dc4f5dd031ebd5740c5edd9d030957118063a063d76f681b7368b4036d0347d7050b75a063e6a968184a6b9a0615dea681ff80b1a0775028681b89ebea06f2c6dc00dd40c3005b50308714d40c248dd503160d5540c2235950354134540c25dde50308975940c767da50323014940c2b25c5031e3b5140c24ed8503153b4140c74edf90317cb5e40c20adb9030a2b4e40c78add9030c9b5640c7f6d990309ab4640c246de90317ab5a40c206da9035dad4a40c22b5c9030acd5240df20d89030bcf4240c7415f1031ebd5c40c2af5b1030c0f4c40c598dd1030a395440e4805910316134440c20b5e1030b655840c5825a10309454840c32e5c1030af95040c73e581031da10f586020619721cf8ff80c77a57e0316396f80d504d3e03159f7780c225d5e030ac96780c7ab51e031ebd7b80c22f56e03ab016b80c303d2e03352b7380c24ed4e03153b6380d9f650e030b9d7d80c20ad76030a2b6d80c563d36031deb7580c2bac59c1ab018400b2c063f628b018b56bcc063d5ab3018f11b4c061246930185ffb8c063a7aa3018f5eb0c06117a8301855ebf406181ebd018f76b74062cc69d01b3ecbb4067186ad0195a1b34063e3a8d018af1bd40610a6b50185d9b540610e695018e79b94061016a5018f05b14062a96850184e5be4061932b901bcceb64062cfa990198f6ba4061346a9018b22b24062d4a89019d65bc40610b2b1018f14b4406125291018ef0b84062adaa1018478b04063d16810185c5bf8061622be018424b78063b269e018f29bb80613aaae018559b38062ca68e01840cbd8062e421680db00c296dac03165b4b00c5f2dcc03082b5300c76ad8c03083b4300d76b47c01fa018ac9ae8063f26da018b29a68063b26ea018429aa8063ca6ca018ba5a28061396f20185c59307b64031d936900c214ca67d92018491b88062f8aa2018412b0806184a82018489bf006f8f2bc01950ab700646020976ce00c5ffdd803167f5600c55fd98031e474600c5d9de80315375a00c7ebda8030a1f4a00c587dc80308bf5200d6f5d88030b7f4200d6bc5f00367d35c00d933db0037bd74c00d34bdd0030a5d5400d6ffd900308f74400e0005e00316ad5800c5ffda00309354800d92ddc0031f9f5000c2f7d800309ad2e4a60006d9767fff845e8d4aabfff0ab337ffc26cc9fff1d933bffc294cafff1e8b33ffc5b2c8fff0ccb3dffcc7b4909d5bff8bff9affe46024bff8e6e9cffe3dba53ff8acb98ffe3c7643ff849d9f7fe2a765dff8e9d9b7fe16764dff8fcf9d7fe159255ffa3eb997fe2f9645ff84159e7fe145659ff8f159a7fe2a5649ffab179c7fe17be51ff8e95987fe18d641ff84b59fbfe2ed65eff860d9bbfe3a364eff864d9dbfe11b656ff8aed99bfe177646ff86559ebfe13565aff8f359abfe16d64aff8ef59cbfe123652ff84ad98bfe11f642ff8bd59f3fe15d65cff840d9b3fe3eb64cff84959d3fe81de54ff849a993fe93be44ffb45f9e3fe2a3258ff96709a3fe2ffe48ff86279c3fe3d7a50ff8600983fe10e240ff84919fdfe2ffe5f7f855e9bdfedb7e4f7f8b319ddfe3b4a577fabdf99dfe2d52477f85a09edfed4fe5b7fb4bf9adfe127e4b7f8b9a9cdfea726537f851798dfe9afe437f8baa9f5feebde5d7f853a9b5fe3c12457ea6bfc21c4eaff0c752abfc59d4caff0ccd22bfc7ee4f2ff16092cbfc22c429f1697f8fd8925fe10e2717f8bff945fe185a617f8b8a905fe2a267e7f841a979fe3baa6e7f8441939fe1286767f8448959fe2caa667f8f2a919fe145e7a7f8b04969fee0fe0974b53fc7ec494ff0871393fc5ffca4ff1e8d313fc30b484ff17153e3fc544cb8ff0835363fc775498ff08833a3fc250ca8ff0af5323fc224488ff16553c3fc7954b0ff) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab6ab0c30ed2ac35dad54b07958772c2a5618be5b15877cc28561ca30be58612c2fe60dcb0c78edb2c323014cb0e5185d2c30961060b6a5863caa08ace4b0f398512c3096178b0c558562c3ae6168b0c737522c39e6170b0ff98542c317cb60b0c78ed02c30c1711807f986182ebe619180b798768427962cf30c3005dcc3164110106b9863ff6a460e730c30051cc308717b30c7ab56cc3dc616b30c59052cc30b617330c2bed4cc309f16330cb5050cc335897d30c256d74c3155b6d30c7fed34c3082b7530c78ad54c316396530c781514c3093b7930c53ed64c31ebd6930c22f524c3c4617130c301d44c31eed6130cfeed04c31f1d7e30c209578c374eb0b03771863d5a9c61d230bb18639baac618f6eb318728c28c618f76bd1863c76b461bcb1b51862f96b420ca30c57edc8c31fc748306918760c2c4618491a1186117af861855eae1862cc6d86184bda61862af6e8618be5aa1861056c861845da218612b6f061966d85f7360c309236830c568d40c190618ef4b81873342fd40d030f3e8580c308bd4030ece85ff4317cb5fd0c76adbf431e5b4fd0d76b5df432cdb57d0f1e8448f9cfa1845ea3e876742f7a1fdd0ade862f96d7a19410a5e863cb6e7a1861da9e8659b6c7a18515a1e86197617dcfdd0c21c57743b3a16dd0c5f2d37431dab75d0c766d57431e5b65d0c582517430c2579d0c89446499b3a18f56b4e86117693a18beeb8e8639daa3a1966db0e862ab683a19f6cbf6863c56bda18612b768629f63fbaced0c3005db431ead56d0c248d9b430ae546d0c5b95eb430b6d5ad0c53b5ab431e774ad0c5f75cb43163952d0c22ed8b4357fd42d0c5f2df34315ef5cd0c796db343097b1a10666861802e9a18f56aa6863bd2c9a18b9ca2687a782f1a18a6aac687c842d1a1e850a468639cae1a18572a86862dcac1a18f72a0686150efea18ed3afa863e5edea1860fa7a861702eea18620aba86cffacea1d450a3a861246f6a18f8bada86120ad6a184a6a5a86111ae6a1ca50a9a8617dec6a18e96a1a862f9afaa1a9c9aea863b9edaa19eb6a6a8610e2eaa18491aaa862b22caa18f95a2a861936f2a1852daca8611b6d2a18feda4a867d5ae2a18f5ea8a86157ac2a18508a0a862cc6fca19310af2863d12dca18abda728616caeca18415ab2863b8acca18655a328612b6f4a1adfe8263b694308016a50fb3043f6194a18ac8b9287d142a4a18be5b12863e5684a1852dbe2863fb6b8a19f56b6286504298a18f5e82843d1431e5b0eea6a2862bf2c8a18e82a22863e2ef0a18ee7ac286a7267bfce850c21c5214309237050ffc8541431f8d45e070286460280a1989587f6bfe430c015f90c7ab5be43d4214f90e1885de4317c95790c7f259e4308294790c30a5ee430c275b90c2b5dae431d814b90c2105ce431ced5390dc18d8e430a5d4390f7485f6431fcd5d90c5735b64317cd4d90c30ddd6430c175590c2b25964309054590d4e4de6431f575990c7415a643c3214990c5f2dc6431eab5190c7ac50641c3218ac8a160306431e1b7e90c7eed7a431d430b7c774870f829d218eacbb487b242ad218b64b3486129a8d21fb10bd486115ab5218fedb5486187695218be5b94861456a5218af5b14863c7685218fb5be4863d7ab921c020aba03b24315914c90ca855d2433cad5490cfb6592433f954490cf5c5e2431e555890fd885a2431ebd4890eba05c243be215090c5f2d82431fdb4090c22b5fc4316655cc06f8862bd68040ef10c7aed3c431dbb7710c5f2d5c431e2b6710c76ad1c430a3b63107d8861656b6218b95b58862f9696218515b98863b56a621861db1886bb5a08acc310c21c5f443bc215d10c5a9db44315f14d10cac35d4431d2d5510c573594431daf4510f8885e4437bd35910cd1b5a44323014910cc4ac1935e2218afca88863a0ac221858ba08862b9efc21856494e4b784370636e10c8c0538431e3b7610c54ed584317cb6610c28ad18431d7b7a10cd8856843cbc115867508618029421cc10821c3c84308715210c248d88430c394210c28e5f043c0215c10c7e35b04380214410660862c82e8218404aa086e0c6c8218e6e880831043517d7810df14d604370636810c8c052043153b7010c28ad40431d7b1b1070087ff8280218f5e8203bff830c015fe0c21c5bf838bc14fe0f3f05df83164157e0c27c45619cfc18438a3f07af82f7c1856badf062be22b0cebe0c21c52f83706373e0e1f054f83dbc163e0c7bc4561987c18600bef063d5abbc18fe488343b78323014de0c78edd7832a1555e0c5f2d978316c91bc862f0610e2f3c1849bacf063be22b0ce9e0ff7052783edc171e0c777d478383c161e0c22343c7d83c1a5499aea3fb8309af5ee0c2235bb831daf4ee0df14cd751edc1b831ab70614bacdc1d2e0a37062bdef5c1abfead706146ad5c18652a57062e4ae5c1cfa09eff34b83a8c162e0c22350b83d9c17ce0c24148f51b9c184a282d93b3830c014ce0c21c5d383092354e0c2535938398c144e0d85f5e38347a958e0c8c05a3830a6748e0c2e1dc38309df50e0c2b258383539340e0c78edfd83093b5f60c54edbd831d3b4f60c2ceddd831fcf5760c5f2d9d83082b4760c28aded831e2b5b60c54adad831d054b60c326dcd830a5b5360c7f6d8d83091b4360c5eadf583085b5d60c75edb583081b4d60c24add5835dad5560c2955958308ad4560c2af5e58316635960c5f15a583082d4960c584dc5830b655160c582585831e894160c2515f98308d55e60c32e5b98317e54e60c86b439f1ecc1fd00ab306e43eccc185d8a33062f62f4c18f68ad30615a2d4c18b40a53061642e4c18618a930611e2c4c18419a1306c3faf8c18ec9ae3062d6ad8c184f98565331831fd77460d1f5c182da8c1851cb2306194a88c18b92bc306111ab0c18f5eb43062c1e90c18f07b8306146a9f40d060c75dd81830a354060eed05fe830ca55fa0c5c95be83507d4fa0c5ab5de831e2357a0c28559e831d9547a0d91f5ee8309f35ba0c270dae8315c34ba0c764dce83) (ReplayFast.packedGroup 6 0x8e51fbc8bd9462f62b6518fa8b594744a296519501b99463fb6a651841db19462f9686518415be9461156ba518ed5b69463cb69a5184bdba94614d6aa518b31b29462f068a519926bc9463d4ab2518612b4946104a925184a6b8946d97e1608d128c769584a35dad4128c5b25f8a31dd95e28c76adb8a33ed94e28cfe55d8a33d715628c5f2d98a31e554628c7f6c1659f4518abaad14710a2d4518ed2a51462ccae451aed6a91462d92c45185d5a11461056f85184d5ae1463bd6d851848da61463d62e851fbc8aa14629f2c851a77887d5b10a309237828ca80d60a3247d6828c7f6d20a30a2b7028c5f2d40a3151b6028c57ad00a3097b7fc8c598d7f23f7916fc8d3bc53f230bb177c8c7d5d5f23083167c8c2c151f231f8314687de46789eb791b693b5e463aae9791cff087d5bcf23fd91049169e47f722ab90e3c8c5bed0f231dc758f07ee4616c2bb91857db6e462b8e9b918ffdbae462bbab1e0d5c8e4e4597231d7d45c8e3a05e723168d59c8c271da72317e758f064e461246e391d2c8a8e4613eec3918b2ba0e46518efd91849daf6462a76dd91bcb1a76461056ed918515ab6461786cd91847da36463af6f591855ead6462cc6d5918be6a5646542ae59186128544b4b231ead62c8c57750b231cdd7cc8c7b7573230bb76cc8c7bb53323d02174c8c78ed532317cb5f307264614ba89918ebebc647a322b191f0c8ac783a3230b6148c8f0644138de191857da86462fcec1918b46a3a0303231f437f48e7b857d230acd6f48c7f353d2315cd7748c5f355d23e9e16748fb7851d23b0917b48f1a456d230a5d6b48c5d752d23eee17348c289d4d2317fb1f7671a47e9c29a90c348c788df52309c35d48c570db5230a837da066a461002ea918fd8aaa474e22ca91c448a2a462a02f2918f38aca462ff6d2918bc3a4a462c72e2918f02a8a47f922c291c848a0a463d7a0806fe48c7a0d792309156e48ee2453923326d7648c2b2559230aa56648c270d1923174b7a48c332d69231d936a48c294d292309d37248c222d492309b36248c73d509233d4d7c48c59a42e61b8918e69b62462da698918ec9ba24610a6a8918b65b2246119624d6c448ec785e123dd6156886c2461246d0919eb6822eb212308017048c7ec541231e236048fdf8501233d837f88f77857e230a836f88c214d3e233c677788c21cd5e2309cb6788c30651e2309a37b88d98ed6e2316456b88c758d2e2317617388c238410b1a7118400b1c463f6287118f28bec4612a2bb118513b6c462cce9b118b1cbac463c0aab11c988b2c463d068b11d988bcc463d7a1e26d988f7785a62375956e8864c4611eae3118445a8c461916c3118ec9a0c462f26fd118ba5af4463d9624d6ee88fdf853a239be17688c2ec43b8dad118438b34463d5a8d118491bd446157ab5118b31b544612f695118abdb94463af6a51185bdb14462ef685118be5be4461056b9118515b64463c5699118a95ba44618d6a911846db24463bd689118badbc4462a76b1118b75b444610d691118b9ab84462c12a111aed6b04463a7a81118f5ebf846117abe118f04b78462e9a9e11854cbb8463ddaae118f8eb3846173a8e11eb08bd847cc22b6118f02a0603ac230a394b08c58e55d01e6118fd8a9847d022c61185bba18462f6efa11ce08ae84697cada11850ba68475422ea11956b823c354231e236508ff045142316317908c2ec564230bd36908cc9bd242308537108c548d44231e236108c73cd042309cb1f967f046118abc118f62b70463bb21fb6ce08c7ec5d8230a175608c2b25982398114608c7bf5e8239be15a08c5ec5a8230bb14a08c7d45c82316315208c2dd588231e754208c23c5f02309e55c08c20cdb0232e330aca6604693de1fb0f408c7ec55023703b6408c9a0d102308f17808fbf856023d7e16808f7785202316177008c783d402353936008c58c500231df77ff0c2ec57fc372636ff0c57dd3fc31dc50eec7bf86facaafe1fbf0b3f862c2e8fe191278783befc33b975bf0d0b347b05d7e1c3f0a5f867b06e7e18429a9f861766c7e18439aaf830fc316177df0c783d77c316316df0c2ec537c315d375f0c8474a95dabe1b589b2f86cc768be1864cbcf861832b3e18bccb4f863f3293e19e33b8f86bffea3e18fc2b0f863dc283e18541bf7862b12bde185e88333bbbc33b974ef0cce9c7b05ede18600ab78610e2cde18491a378616c2f5e18e70ad7862dc2d5e1857da578763c2e5e1c2f0a97861056c5e18abd89b030bc31ead7cf0c2e6d73c3095b6cf0d5ef533c31d9d0bea7a787a3c2a9e185b0b278615f689e1d8f0bc78639ba9e60d8f0db674e2c5d1e1df70a47863f42e1e184b0a8786182ec1e1e810a07863b8efee18b7d996737dc394616f70f4084acb99ee1e77091df3ddc30a275770c5feca825cee18f56a3b861246f6e1852eadb8792c2d6e1842aa5b86157ae6e1f2b0a9b875ac2c6e1e170a1b862f96fae18fedaeb86117adae18f2aa6b862fbaeae18456aab862b3acae18ed2a2b86bb5af2e185d5acb8610d6d2e18415a4b862a56e2e1847da8b862ef6248ce170c248d05c308ab7e70c76ad79c31e5b6e70c78ed39c3097b7670c7ded59c316636670c578d19c3d4e17a70c258569c31561050b7538610e294e18f56b938706c2a4e18f8eb13863b3a84e18acebe38640dab8e1841ab6386649a98e18b08ba386118aa8e18612b2386104a88e18b04bc3865372b0e18f04b43862c4290e18f5eb8386af52a0e1c9b0b0387bec280e18bfdbfd86140ebf61e1b08781bbec3b7614fb0ed505dec3087757b0c7fe59ec3088d47b0c285deec3fc2105bb6dd861002d7618fffa5d863c0ae7619316a9d8678cec761b81da1d8610a6fb61860caed864d06db618469a6d862da6eb618e79aad861396cb6185c8a2d8663daf3618fa0acd8617c2d3618ecc85a9326c30a2771b0c5c9d46c3152761b0c781488658361845e85f73fac30ac95eb0c24156941dd618f56a75862edaed618e7685f735ac308bb66b0c32ed1ac317cb7ab0c28ad6ac3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38536138d5e1d04e30bb17e38c5ec578e308536e38c2acd38e315b37638c24c558e308736638c764d18e31e537a38cb00568e31e8b6a38c5fcd28e315e17238c78a548e30ac16238c565508e309157c38c2dd570e3156d6c38c7b0d30e309c37438c5fb550e30b25062c721c70b6288718f5ebc1c61002b0718fd8b41c62d5a90718f11b81c617fea071d5d8b01c6150a80718b42bfec6130abfb18eb7b7ec612e29fb18f91bbec617eeafb18547b3ec6af0e8fb1ccd8bdec75c62b7b18559b5ec6135a97b18494b9ec610a6a7b18ec9b1ec610e687b18aa5beec62b26bbb185ccb6ec614fa9bb18af0baec686ca53a6d5d8c2005976316ad45d8c788de763fab159d8c5df5a7631f7d49d8c76b5c763086d51d8c57fd87631e4f41d8c7c3dfb631ec35ed8d2f95bb63ae314ed8c5d2ddb63085356d8c764d9b6316d346d8c28cdeb6308735ad8c59cdab631cf34ad8c592dcb63154b52d8c564d8b636847216d616c6fc46f9b18f02ae6c612bed9b18affa6f4333631fb174d8c788d53630bff64d8c7ffd1363fab178d8c2a156363168568d8c261523630a7170d8c748d43630bf760d8c2a3d0363ae317f58d5e1d7d6308536f58c2acd3d6308737758c59cd5d63164b6758c764d1d630b3d7b58c564d6d631e8b6b58c21652d6317997358c57854d63313f6358cb0050d630911046c7eac74062bab18ac7b6ac6dfc6095ecd58cd4a43d59eab18b56aaac63c46cab18536a2ac6147af2b18b1eacac6127ad2b18551a4ac62d46e2b18fd6a8ac7f962c2b18f5ea0ac779620b0efe58c58143b2dbcb1ac02b72c63e869cb1ed98bb2c76962acb18429b32c75c628cb18527bd2c6129af8b0da58e78c43f61d4b18fd8a52c62ba6e4b185e9a92c63b26c4b18429a12c61066ee30fc58c7ab57163be316c58ec2c53163de217458cb1f551639ed16458c2e751163a4617858cd245aa61b0b18491b42c6159a90b18ae6b82c62f9aa0b18a9fb02c63e6a80b18ecbbfcc61592bf31be41b7cc62c5e9f318ee2bbcc70e62af318be5b3cc63d768f31963ebdcc6157ab731cf68b5cc62cc69731b0c9b9cc616f6a731854cb1cc63c5616eac398c53adf66315eb5d98c2a64c325db318ec4a6cc61192eb31e998aacc71662cb31fe988293b1663ae317998c7b1566631d11287c74cc610e293318ba6b8cc62a5aa3318f2ab0cc62c128331d2308a0abfa631ead5e98ef8c5ba63085f4e98e94c5da63de215698cfb659a632c7d4698e7b45ea630b9d5a98cb36daa63cb514a98c2a65ca6330611670694c6159ac5318ae6a14c62a7ef9318f9aae4c63b2ed9318b18a64c61762e931be41aa4c62ba6c9318be9a24c63b26f1318529ac4c63e66d1318e85a44c61116e13184d9a84c6166ac131840ca04c63eeafe318a8a82da37c6308bd6f18cd4ac98d99e318519bb8c69282f630d718c20059c631f934718c7acc9e05f6318fd8ad8c61466d63184398e7f32c6308017318c7ec54c6316ad6318c57250c631dc97d18c2f25746309fb6d18c5f1d346308d77518c28dd54631e576518c7fa514630ab37918c5acd64631d936918c5e4d246308337118c7ecd446308f16118c778504630a4505cc7f0c63f62bc318f11b70c617fe9c318fffbb0c6a5d6ac31abc3b30c64d068c318478bd0c61566b4318b59b50c63d6694318522b90c63b26a4318bc9b10c610a684318ac9be0c62d96b8318499b60c63f6698318525ba0c639e6a831930eb20c6bb4e88318b52bc0c62ac60b3cd818c58a5a0635fff060c640c62b2ae031859085a0340630c016018c21c5006381917fe8f26457fa3a7916fe8c77a53fa3163977e8c55855fa39bd167e8c59051fa30b617be8c73856fa316e16be8c2bed2fa315c773e8ec7854fa328c763e8c24ed0fa3082b7de8c256d77a385e16de8c57345a819bd1e5c8baf47c6a2abd185dbb2f46138e8bd18bf3bcf473da2b3d1c9e8b4f462c0a0c56c9e8c7ab5c7a3092351e8e9b4587a31ebd41e8c22f5fba30abd5ee8c323dbba3352b4ee8c7c75dba31d9d56e8c56759ba30b9d46e8d381deba326835ae8ee745aba31fcd4ae8c5f35cba3166352e8c5ded8ba3355d42e8c54adf3a3086b2ed66e7461246d9d1d230a674796a2e9d1eba8aa7462f96c9d18f2da274612f6f1d19926ac746106ad1d19670a47462cc6e1d18be2a87462c22c1d18aa7a07462a5efed1abc3afb478da2ded18fd48b5333da309237768c57ad5da31deb6768c5f2d1da3082b7b68c55ed6da30abd6b68c598d2da317cd7368f5d4560c1a6d1f1688315b8da308014368d5e1df5a31d115d68c2acdb5a31eb34d68c764dd5a308535568c564d95a30c734568c792de5a316d35968c73cda5a37d5b4968daa1c1721e2d18fd8a8b4610e2c2d18f56a0b461246fcd18564af3463d7adcd18647a7346111aecd18f9fab3476ea2ccd18a97a3347fea2f4d18fe6ad3462f9ad4d1d848a5346117ae4d18beea93463e3ac4d185cea13469c0ef8d1855eae3462cc6d8d185bda63462ef6e8d18f15aa3462a56c8d18b75a234610d6f0d1854cac3462c12d0d18f04a434611e2e0d18b18a83461762c0d19e27a03473fc2154effa8c248d7ea30abd6fa8e91853ea3d75177a8c5f2d5ea3097b67a8c7ded1ea316637ba8c5f147f75b751b6939bbc3aea309234ba8ead45cea31da553a8d76b58ea30bab43a8c21adf6a3082b5da8c54adb6a308fb4da8c5dedd6a33fbb0b316ad463fb6a960e5a8c53ad16a316eb79a8c5f2d66a31e2b69a8c7f6d26a31fab4ab078d461802a3518f56b0d47cf2283519463bf5463f92bd518414b754618529d518afdbb5463f8ead518420b35463d7a8d51855ebd54612aeb5518b46b554782a29551d2a8b95462c0a0c16d2a8c248d8aa3b15142a8ca80df2a31fdb5ca8c5f2db2a3097b4ca8c598dd2a317cd54a8c305d92a30ac944a8fd145e2a3ae51061b6c5463e92d151d128a4546182ee1518ae6a8547e8a20c36e0a8c57ad02a31deb7f28c5f2d7ca3082b6f28c7f6d3ca30bab7728d76b45405ae518438b39461246) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6d6424c59dd10931cef7824c58156093168d6824c5a7d2093175d7024c5655409309f36024c77cd009317f37fc4e2a257f131d936fc4c214d3f131e5377c4c20cd5f131f3367c4c31cd1f1316cb7bc4c5b4d6f131cf36bc4c56cd2f1331ed758479e278f12a789ab32825db8f13b28943c4c5a35f71309f75dc4c2415b713e3894dc4cf875d7131e8b55c4c562d97131d9345c4c214de71315d359c4c28cda7130bb149c4d357c2f61e3898400a8e262d5ac389cb44a0e27fd12fd8985d8af6262f62dd898b18a76261262ed89c8c4ab6263b26cd8984f9a36262e96f589fcc4ad6266c66d5898b40a56262adae5898fc9a962610a6c58984e5a162663da8690fcc4c200573131fb16cc4c2b05331308d174c4c5655531308f164c4c2dd513131e3378c4c270d63131e5368c4c572c63d991898400b86263f62a1898ac9b062610668189ab8385a03fd1316ad5f44c574dbd131fd34f44cc9bddd131d935744c794d9d1317134744c7a2ded1316cb5b44c2b2dad1386910ab665a262d5ae68984d6a9a26122ac6898f41a1a271512fa898acaaea26d8d2da898fe9a6a2664deea898f29aaa262e26ca8985658270b151309f37944dbf4c17e5b2898400b4a263f6292898b02b8a26a5d6a289a3f2b0a26176282898bd8bf2262c62bc898498b72269abe9c898478bb22641feac898468b322676e65786c644c563de9131fb75a44c7a3da91316054a44c5a35c913088d5244c553d8913178f4244c5d75f11338c35c44e4245b11308534c44c7a0dd11314d35444df59591130bb14444c58c5e11309315844c7c444719d08985468257b211308017044c5ab54113a7096044e5c25011316057f84d1f957e1352eb6f84dc06d3e130bb17784c5ec55e1309ad6784c25751e131ed17b84ff0c56e1349076b84c30c476e5970985bbb9c26151a09f6d384c24158e13fd614384cf875f6131e8b5d84d458c6c65db09850ba6c262e2eab08f584e67c41031ab09f184b2c263c0a8b098f0bbcc262c2eb30995a1b4c26cfb2930993419ac4bc613168d062b68c263c0ac3098bae9c04b0613f9097e84f54257a13474b6e84d6d2d3a137e6d7684fd4255a13dc096684d05b51a13177740047d42614aeb5098f308205baa13c5094a84f0825ca1308175284c258413adc5098ecba142612c2085efc84c2005721316ad6c84ec825321315c97484c772552130bc96484c235d12130a377884c2cdd621316b76884fd02522130a577084c58e5421309d76084c5a3502131e237f04c76dd7c131e056f04c5d753c133d4d7704c2acd5c1316b36704c26cd1c131d937b04c5e4d6c130a536b04c5b2d2c131fb37304c332d4c1331ed6304c570d0c1309c37d04e682574130a836d04fa82413459a098446820dbd4131e235504c758d94130b634504c5e65e4131ebd0f2b6c8275812d209851ca48262c72e209b372a8827d812c2098400a08263f62fc09ee04af0276012cff0ee04c20053813e8090fd87b0263d7a0b0ed604edfc59813f8094604c53dde8138ff15a04c248da8131d7d4a04c7aedc81317cb5204c25ed8813094d4204c9085bc41f8098400ae0263f62d809c404a6027c012e8098640aa0263ae2c80985b8b3bc3101308017804c7ec560131f016804c5dc520131f717f78780279fe2a0098bbbb002618ee8009d7f8bffc763c2bff1e7f8b7fc727229ff18b7bbbfc703220976d7f8c59dd9fe3b1e147f8f4085efe3e99111806dfc61002d7f18b56a5fc63bd2e7f1e8f8a9fc63ecac7f18472a1fc63e0efbf18f53aefc63a5edbf18bf7a6fc63c3eebf18f8faafc61602cbf18636a2fc7ece2f3f18b4facfc63c0ad3f1d8f0a4fc639dee3f1852ea8fc62b2ac3f184f9a0fc63be6fdf185f9af7c62fe6ddf18ec9a77c610a6edf18529ab7c63ca6cdf18419a37c63e66f5f18639ad7c62d96d5f18b69a57c639e6e5f18665a97c62b66c5f19341a17c663daf9f19ea6ae7c61386d9f1bb01a67c7e3e2e9f185b4aa7c64fdac9f18f62a27c63eb2238cf8f8c5a0d63e31d795108747c63f6291f1ef78b87c7ede2a1f18bb8b07c63ee281f18aa3bfbc6198ebef1d01885a1bbde31fb14f78c75c5dde30b715778c239d9de309e74778e80c4174df6f1e378adbc614bad6f18b46a5bc763c2e6f18e7fa9bc62eba085ee378faac50de3f6717d78f59c575e3b5716d78c7af535e385b17578c200555e316ad6578c788d15e3b1e17978e7b4565e3f0f16978fe3c525e3177d7178c7df545e308fd6178c57fd05e3165f7e78c7c3d79e30b3f6e78c7b0d39e3174b7678c332d59e31d936678c294d19e315937a78c222d69e309b36a78c306529e308197278c78a549e316816278c545509e31d210a7a7e3c7cee2b8f18457b63c6ceaadf70cc78e9185d1e3ab515478f2d4591e317cb4478c25ec59c1f0f18491ac3c62b9ad0f1855ea43c748c2e0f1eba8a83c62f96c0f184bda03c62cc6ff718412afdc6ca8abe30efb8c7ab53ee3088d77b8ef8c55ee31d1767b8c56bd1ee3159d7bb8c2e756ee3b7516bb8cd2452ee3917104e779dc61002a7718fd8b1dc617fe87718bffbedc63ffebb71d018b6dc6181e9b7184afbadc67186ab7195a1b2dc610a68b719341bcdc62da6b3718e79b4dc62a16937184e5b8dc62c6aa37198f6b0dc618a283718428bf5c63bc2bd718af0b75c611e29d718f08bb5c63f12ad718b40b35c62d4a8d718ac9bd5c63b325deadab8c7ab5aae30bbf4ab8c31fdcae31e0552b8c22358ae3be3142b8ec785f2e31ebd5cb8c2e7db2e31e974cb8c58fdd2e3159d54b8c2e7592e39ed144b8c2b25e2e3349158b8edd45a2e30c2f48b8c7715c2e3619350b8c7f6582e30a9940b8c3245fce31ceb5f38c2badbce3082b4f38c28addce309ab5738c246d9ce31feb4738c7ac4d705f671d8f0ad9c7cf2228c6eb38c20052ce31fb17338c5ab54ce3c8716338c2efd0ce316717d38c55c574e30c7f6d38c7e3d34e31e057538c223554e372636538c2e7d14e31ebd7938c7a5d64e3163f6938c243d24e30ac97138ce30d44e3) (ReplayFast.packedGroup 6 0x1d3532ce6eea62d0edba984b085beb3753166375d4c584c1445aba9852eb2ea6abaa8ba985ffbcea7c752b3a990828297ba7531efd04ba64ea61456169af1d4c7ffd4753099361d4c737507531edd7ed4c57757b5317396ed4fb6a53b531d351f257b6a6f15aada9c6d4b36a6dd12b5a8c6d4c317deb53096105cb6d6a72b52d5a9b8ce87a1b2b531fff72d4cf92d4b5385a962d4fa5842bad85a98400be6a63d5ab9a98f76b66a63c7699a98a9dba6a62f96a9a98515b26a6193689a98fedbc6a62f56b1a98ebdb46a69a1691a9e254b86a6e116a1a9bcb1b06a62c1a81a9f154bfaa62d0ebea98b2fb7aa6173e9ea984afbbaa70952aea98afcb3aa62e0a8ea98e82bdaa6112eb6a98ba7b5aa6179e96a98530b9aa610c2a6a9bc8eb1aa62d0286a985c9beaa618a6baa984a6b6aa6111a9aa98bc9baaa614a6aaa98456b2aa63b3e8aa98645bcaa61616b2a98566b4aa62a6292a98ac19120bc5530961615468aa7fc521d86e154c5bed05530c577e54c7e5d79531e976e54e12a539534bd77654c57e559531d056654c564d19531f937a54c545d69531d936a54c214d2953dd297254c560d4953174b3e66712a6e1165dacc254c2005f1538f295c54c597db1530b9f4c54c32bdd153095f5454de58d915308974454c2985e15308615854c2415a15316814854c564dc1531f935054c594d81531d934054c214dfe531e535f94c5d2dbe5309cb4f94c2e2dde53088d5794cc7b59e53f9290ecf63ca612c2f729a5ebadca62b26d7298fc9a5ca62ca6e7298ec9a9ca610a6c7298f29a1ca62e96fb2984e5aeca61716db29858ba6ca6f2c6eb29aed6aaca73a52cb29f184a2ca6140af3298438acca61246d329848ba4ca6129ae329855ea8ca6115ac3298b31a0ca6105afd298489af4a773821608ee94c22342d2d9d298b56bb4a63c46ad29da94b34a62efa8d298fbebd4a63d8615feda94c315daa531e974a94cc7b5ca5309c35294c22358a53c1290b4b614a7fc520a3efc94f04a41385b9298438b64a62f569929861dba4a6155aa9298656b24a62e9a5ba4c494c598de2531dab5894c77345899d12985ffa44a63d26e12984c9827fb425328c72409704a62d5a8129c3488cc03fc5383095f14c20e5bc5317394f14c54e5dc530b395714c5ab59c531e234714d5755ec53e2295b14c59b5ac531e6d4b14c28f5cc53163d5314c24f58c530aa34314c5a8df45315475d14c239db45314f74d14c217dd453fcb15514c2c3d94530a4f4514ec8a5e453175d2c026c8a75c62d229c598a48a610a6b4b0f114c2005445316ad6114e20a5045315c97e14c7725785309fb6e14c5f1d385308d77614c28dd58530a576614c275d1853d4297a14c5fa568534a874a14750a62c0a0816ca14c5fa5c85309b35214c294d885317d34214ee0a4102df8298f6289fb370530bb16c14c5a3530531db77414c5d75505396316414c58c5341188298fd8bc0a63c46b029eee4b40a6150a90298b42b80a6130aa0298a83b00a6114e80298e97bff263adebfc98e91b7f2618ee9fc98457bbf2617eeafc98547b3f26fc468fc9b9debdf26ceaab7c98e8bb5f26176297c9cde4b9f26753aa7c9907fb1f265d7a87c98477bef263c52bbc98546b6f26e96a15aecde4c2005d793ae3155e4d5e1d9793085345e4c2acde793087359e4c59cda793164b49e4c764dc793378151e4c564d879315e141e4c5a05fb9309115ee4c748411b1ddc98b56a77263c46edc9cd64ab72612dacdc98bbea37263efaf5c98451ad726198ed5c984f3a57263b5ae5c98436a97262deec5c98f27a17262cbef9c98f87ae7273392d9c98f92938533393c9c90fcb7a7275c62a9c9ced887b0b9393160544e4fbb25e3930bb158e4c5ec5a393e1c948e4c2234167de1c98b18a87261262c1c9c8c4a07262d1afec98ec9afb262bfedec98ba5a7b262eba1ec2f764c20055d9315d36764c774d1d930bd37b64c764d6d9317936b64c214d2d9315937364c20cd4d930c736364c792d0d931fb37d64c292d759316d36d64c73cd8b619ac98400bab263f62aac9fe64b2b2619028ac98b28bcb26144eb2c985d3b4b263c4e92c98a93b8b263b8ea2c98564b0b262c0a82c9a3f285ec3f9931fb15e64f5d25b99308474e64c5fbdd99316715664c55c5999317774664c7e3de993090f5a64c2e7da9931e974a64c2b25c99316055264dcef589930bb14264c5ec5f193407d5c64c2005b19316ad4c64c24c5d193cf495464c578591930ac14464c78a5e193168d5864c31fda19325fd4864cc90dc19357875064ce14d819308534064c2acdfe9315b35fa4c21cdbe931d934fa4c794dde931e8b57a4c5fcd88e1cf49ba5aa3d265802f749907fadd2674062dc2eba4fed25fa919749d984b9d27cf12a749c3a4b1d272112ee48c3a4f42243b3dfb498400aed263e02db498bfda6d262d0eeb498403aad26140ecb498b7da2d261592f3498b02acd2664dad3498e69a4d262da6e3498ec9a8d2610a6c3498f45a0d263d664ceafea4c7ec57a93db096ea4c2b253a93e14976a4c303d5a9315f766a4c5edd1a931ff77aa4c58156a93088d6aa4c783d2a9373bd72a4c2ec54a9317b162a4c58c50a9309317ca4c5a35729391896ca4c323d32931d9374a4c5d75529309f364a4c5d2d1293968978a4fe62562934e0768a4da755229315090478785263e6aa149c644b0527f0928149f3c4bf926a0fabe498b02b792766129e49b332bb926a5d6ae49a3f2b392617628e498bd8bd9275492b649907fb592612ba96498f45b99261316a6498ac5b1926171686499b19be9263b26ba498bc9b692610a69a498f29ba9263c524206d524c2005949316ad4524c7ffde493ae315924d5e1da49308534924c2acdc49316b35124c56cd849316d34124c21cdf89316735e24c73cdb893164b4e24c552dd8931d935624c5e4d98931e534624c564de8931ef35a24c5fcda893c4494a24c26b5c89368475224c77952061c449beada11278da29188fc24c2005709316ad6c24c7d95309308e57424c2c055093))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158758ccc2f5da33316af48ccc7bbdc3331d5f50ccc557d8333088d40ccc54d4664dfe998abaafa677e32de99a5eba7a66d752ee99c24caba66178ece998f8ba3a662ffef6998acbada66162ed699e774a5a661326e699c94ca9a66142ec699e04ca1a67d632fa99f04caea661032da99860ca6a6784d2ea998f7daaa6610aeca99986ea2a66cfc6f2998b0baca663a6ad299859cbc06325330871714cc7ffd45331739614ceb26505330c097e4cc561d793317476e4cc7b1d39330b87764cc74d50321ac998fffb3266192e8c9985cbbd26610aeb49984cbb52663a6a8ee8ca4cc7ffdc9330c97524cc74d589330b974830612661002f8998564ae2672d12d899ff44a62675bd2e89985d8aa2662f62c8998ec9a22662c62f0998498ac26613e6d0998ba5a4267f3121680f04cc2acd41336863438c702664d068099a5f2bfc663d064e06df8cc564dbe331f934f8cc594dde331d93578cc214d9e331e53478cc5d2dee3309cb5b8cc2e2dae3331ed7c9465c661762e7198bd8a9c663a42c719866085a030e3309b37d8ccf19d76330a536d8cc7a0d36330ccb04e17ac663c46ab198af1b2c662a468b198589bcc661506b3199937b4c6771229319c544b8c661386a3198ba5b0c663e9683198665bf4663b26bd198bc9b746614a69d198ac9bb4663d16ad198b99b346613668d19f774bd466186ab519d6f4b5467323295198bffb94679dd2a51984c98565b8a331769428cc5465f23317195c8cc32a5b2339ab14040664675c32e919e48caa4662e72cee8e48ce046512330bff788cc2bdd62330819688cc30652233c269708ccc4fd4233170f608cc78e42c9d8119859cbf8662a72be19850bb78662c2e9e19abc38785bdc33c969053b6b8672032ce19858ba386617fef6198bffad8663ffed619d50ca58662ebee6198fafa986629bec6198e6fa18662dbefa198ac3ae86610ceda1985eba68663ddeea19bbc0855db54330801650cc2ffd143317ff790cc7bed6433a419690cc79fd2433097f710cc75fd44331f67610cc74dd0433161f7e0cc32fd78334d2f6e0cc23dd38336cbb760ccd4ad58330819660cc3065183359077a0cc27b56833c2696a0cd900528330915720cca4fc1151a41985ffb1066172e8419ec0cbe0663dfeb8198b8fb2063b03309974c0cc2f1dd0330857540cc7c5da031c81985ffa20662f2ef01984cbac066178ed019d01882a5b20330871700cc2ffd403317ff600cc7ffd00331f177ff4edfa57fd308096ff4c30253fd3158777f4c251d5fd3174767f4c231d1fd31ec77bf4fb784170db7e985ffb5fa63ffe97e9cdf4b9fa7c442a7e985e3b1fa62f2e87e9864bbefa6172ebbe9842bb6fa6132e8ee8cdf4c2f1dd7d317ff55f4c565d97d30b1745f4c7ffde7d30c9759f4c215da7d3cee949f4def4dc7d30b9751f4c21c587d3092341f4e4185fbd399a15ef4c5e35bbd31f8d4ef4c24dddbd3c0a105966b7a61762cde98bd8a37a62c62f5e98498a46236bd30cbf6af4c7d7d2bd39c0172f4d34bd4bd33f6d1180717a6180285e98fffbe7a703d2b9e98bafb67a6141e99e98ec7ba7a62abea9e98be7b27a6664e89e99967bc7a63b8ab1e98bb4b47a66ada91e99bfab87a67122a1e98554b07a6bd561fd8c0f4c21c5fdd309235f74e4185bdd31f8d4f74e2f043bbdeee98628abba6f3ce0850e774c2ffc2f2d8ee98bffbdba720c21596db74c5355fc51d6e9c574a5ba6e27ae6e9bcb1a9ba6518e09f6e374c20050dd320ff7d74c2d7575d3095d6d74c7a2d35d3098b7574c562d55d30b8b6574d1cc5f8d18ae98fa1bb9a3e5d30a355974c5c45a5d3ae314974d5e1dc5d308535174c2acd85d316d34174c782df9d31d935e74c7e45b9d30ad54e74c5785d9d31e1516006b3a610e2cce9845da33a729d20cbafa74c21c569d30c7b6a74c59ed29d317cb7274c28ad49d31dab6274c30ed09d30cad7c74c2ab571d31fcd172e763a6147e98e98aa7ba3a728d20c8ed474c54e5bed1c8e98491a23a62cc6f0e98be68c93361d31ead6874c253521d30aad7074c7f6d41d317cb6074c53ad01d315eb7fb4c25ed7ed3d7695f1877da63d5a9f69e0a8bbda65406af698fedb3da62f968f69df18bdda629d6b76984bdb5da6173a2ce0cbb4c29949025e7698527a9da76452ec08e3b4c25350ed30aad7db4c7f6d76d317cb6db4c53ad36d315eb75b4c25ed96d1ab69859cb0da396d31ead45b4c22f5e6d31ebd59b4c7bb5a6d30b0f49b4c2e75c6d3b22951b4cb384149dc3698587a0da62a72fd69d9148293b7ad3e069042f775a615669d698f59bb5a63b26ad6984299d4439ad316690ab6635a63c1a49bcfab4c58256ad3355d4494755a63d5a95698491b95a6117aa569855eb15a63dda85698b31be5a62f9ae968dcb4c7ab5b2d30b6d4cb4c53b42fb9e9698f56aa5a62b3aa180e4b4c2ce512d3153978b4c5fdd62d3b3090b47745a63d7a0c0ec8b4d1334b929e1698603a85a766121606e0b4c300502d31ead7f34c2b957cd316e56f34c2a1d3cd3f0690af77b9a62c4eae698f7bb39a63cee8e69853bbd9a63ff6b6698bbbbf503acd31fa9040c659a612eee66984fba99a62c4ec6698f7ba19a63ceefa69853bae9a63ff6da698b2ba69a62eeeea698b7baa9a7b0d2ca69ff14a830314d3fe290acf7c9a616fab2698b63b49a63bce926984dbb89a6193ea269ff14820fb84d308014134ced0d2121fc698ec9af1a62f26dc698429a71a63ca6ec698e69ab1a62f66cc698a79a31a61896f4698539ad1a61296d4698b29b16c328d30a357234d1cc550d1a4698ae6b11a6195a84699226be1a64f1ab86984218f02bb0d30a354c34d0c45d0d34731233e6a1a6a5d6c869a7eea21a64d06278af834c248d60d32a036834c7f6d20d317cb5cd0781a62c1aa069b202b01a7fc5217dec034c7e85ff53c5095fd4de755bf5378754fd4eaea5df534d0b57d4eeea59f536e8947d4e1ea5ef5355d55bd4e9ea5af5309934bd4e36a5cf53708b63d469ea617feb3a8e3d4c5ce5f75187a98fff8f92bf753) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab98f29b6ae610669ab98639baae62d96aab98b69b2ae639e68ab98565bcae663dab2b984d1b4ae6138692b9840989fb3c5730c01515cc21c585731ead415cc5645f97321d95e5cc7bb5b973159d4e5cc2c55d9730c0d565cc20d59973094960c0632e63d5af4b9ec5cad2e67fd2d4b98438a52e63d5ae4b98acea92e6162ac4b985cea12e6181af8b9841aae2e612923544ec5cc7ab53173c0b9745cf82e551731eed645cf8ce5117309a5785cc56f561730a99685ccac3521730a910bec782e611d2a0b99a488ac3381731ead405cc248dfe730bff5f9cc593dbe7387394f9cf5ce5de7309a5579cc56f59e731eed479cc76f5ee7316635b9cc590c2a25d7398f56a5ce74e72e7398ade87bb34e730871639cf2ce43d5987398438bece63d5abb3985ffb6ce62e1e9b39d19cbace7c672ab398f76b2ce6162a8b399214bcce63f3ab3399586b4ce6106a933984a483033c6730be54e9c68ce61002c33985ffa0ce62e0afd398e82af4e62d9edd39ecc0878bb3a730c01769cc7ab55a731591669cc74751a73151d7a9cc74656a731f196a9cc25d52a730aa1729cc57043ac1a5398491b14e63aca85398449be4e61526b9398b31b64e612f699398be5ba4e63fb6a93984a685cb3927317ff449cc7ffde273ee39589cc264da2731e7f489cc75fdc2730947509cc7d9d82731d37409cc21bdfc73161f5f1cc32fdbc731f5f4f1cc79f49a5dee398bffab8e63ffece39c91ca38e63cfef6398ebfad8e6128ed6398fb3a58e63a6ee6398437a98e62c3ec639865fa18e63ebefa3985efae8e69a5eda39849aa68e75472ea398b9cb1163547317ff651ce000411ed8a39859cbc8e62a72b2398e87b48e766120c4ec91cc21c5c4731ead511cc248d84731fff411cf60e5f873178d5e1cc7e35b8730c4d4e1cc24ddd8730c1f561cc26fd9873087f461cc5d7de8731e3f5a1cc777da8731d354a1cc2235c8730b2d521cc7f6d887317cb421cc796df0731e3b5c1ccff3c7681d8398f56a60e61246e8398fffaa0e7a7b2c8398a7ea20e639faf039857eac0e62dbed0398b9fa40e6187ee0398e9aa80e62b9ac0398446a00e610aeffd9fdecaff662fa6dfd984a6a7f6614a6efd98596abf6617e6cfd98feda3f661076f7d98be5adf661056d7d98b6da5f6629b6e7d985faa9f6610eac7d9860aa1f6613ca1594fdecc2b2577b30bb16decc5ec537b3083175ecc7d4557b3094d65ecc7fd517b30a7579ecc5b6d67b317cb046d74f66180293d98438b8f663d5aa3d98fffb0f67b8b283d9ef6cbf7661282bdd98aa0b77662aa29dd98ea8bb7662ea2add98bf8b376610ce8dd98573bd76614ceb5d98f33b57662c4e95d98e9ab97662b9aa5d9e0ecb176763c285d984a6be766111ab9d98596b67663fb699d9841dba7662f96a9d98415b27662db689d98f1dbc76629b6b1d98bfab47663fea91d9853ab87662f3aa1d98f0e87bb383b30b3940ecc54e5fdb309275f6cecc243a4dded9e4cca7b663a6aeed9986eabb6610e2ced98491a3b67d1b2f6d9fe6cadb663b0ad6d98bc2a5b6615aee6d98f97a9b663b5ec6d984d7a1b67dc32fad98ae6aeb66111adad99868a6b6795b2ead98b47aab67661226dce56cc7ab515b31fdb796cc28ed65b317cb696cc78ad25b315eb716cc76ed45b31dd9616cc75f505b30b9d16957f367d9b2bcd9f3acb736731b29cd9d46c9c58bd9b30a87566cf136599b30965466cc2ce5e9b315395a6cf05a5a9b3080f4a6cc263dc9b3ab09526cd9ff52e91c4d9b8b1a13673b42f8d9dcb4ae36782d2d8d9b736822eb31b3e75940c87a3672cd2ee68d46cc7ab591b30b87446cc7f5de1b309df586cc2235a1b31ebd486cc5875c1b38259506ccd4ad81b3b0e9406cc2e75feb35dad5facc2eadbeb31fab4facc21addeb3082b57acc78ad9eb3152b47acc77adeeb316eb5bacc5dec59c1d759852da5d6643dab600f3acc25954eb315a563acc29950eb30b397dacc54e576b382596dacead6536b3f35975acf85a43ff5ab598b2bb2d6612ae8b59d9848755be6b3fe2959acc91f5a6b3ee6949acca80dc6b30a2b51acc7f6d86b3151b41acc5f2dfab3097b5eacf1965bab3ad594eace2c25dab30ac946ac6b5662f1ecd59d9848783b1ab315cd7aacc20056ab316ad6aacec5652ab338c372acc214d4ab309cb62accc7b50ab3a9597cacc306572b308196cacc78a532b3092974accd8ccd001a95984d9b256614a689598665bc566157a8e58d8acc57dda2b3726348acc2ec5c2b3083150aced96582b3081940acc2acdfcb309b35f2cc764dbcb30a534f2cc5b2ddcb30ccb572cc2af59cb331ed472ccc935ecb3088304e16d9661246d6598bd4a59663f52e6598efba9966b7de1ef8e32cc5ab50cb315937d2cc7e4d74b316536d2cc764d34b30853752cc794d54b30ab3652cc5d2d14b309cb792cc2e2d64b30819692ccc7b524b309c3712cc570d44b3099d612cd798c2ad982598ebbbf1662c1ebc59d98482e3bb8b317396fcc671662d5aec59851aab1668e62cc59a188a3166899af45985caad1662adad459add3a51663fdae4598ac9a916764021f92e22cc5ffd08b31fff7c2cc79fd70b309476c2cc7d9d30b31d37742cc21bd50b3161f5af47216610e288598491bc1663ffeb059efccb41663f1a9059849bb8166183ea05984dfb01663be280598bafbfe663bbebf998e9a8ac33bf330c014fccc21c5df331fff57ccf6e659f33094147ccc5505ef3317f15bccc219daf330ae74bccc299dcf331e6753ccc74d58f3399a143ccc5735f733094d5dccfb7a4a825db998600a6e663d5aeb99e4ccaae663a6acb99986ea2e67fb32f3998572ace662dcad3998543a4e661702e39985f7a8e662bdec3998ae6a0e66129a94a0feccc21c57b3399a16eccfd6653b330ad776ccc57c55b331daf66ccc26bd1b3315cd15867d6661802b5998f56b5666a8269599c830b96663dbaa5998e6eb16662c8285998fc3be666170eb9998f76b66662b9a999984a6ba6663c76a9999a2682cb393331fff44ccc537de333) (ReplayFast.packedGroup 6 0x164f5a42c5c3da90b0af74a42e2c15c90b0a5f5242c2ffd890bcf054242c7695f10b16655c42d76b5b10b1dab4c42c2eadd10b17ab5442c7ead910b17974442c5f2de10b082b5842c28ada10b1e2b4842d4e4dc10b176b5042c246d810b0c2b4042c7fadfe0b16eb5f82c78bdbe0b17694f82f1465de0b7c4f5782d919c1971cf0585ffa3c1648faf7059501adc161456d7058feda5c162c76e7058fb5a9c162f96c7058a95a1c1629d6fb0584cdaec162f2edb05a9c9a6c163c5eeb058e82aac163b8acb058bb488303160b0bff7982c2975660bbf196982c297d260b84990bcb78c1617fea305852fb0c17ea0a83059f0ebf4163d16bd058ac5b74163b269d058429bb4162ba6ad058519b34164d068d05e9c485e5bea0b0bff5a82ffa6414bdd5058491a5417fa82e5058ef4a94162c72c505e082a1417220af905b89eae41614bad905d882a6416bb5ae905cb02aa4163b56c9058ad1a241760c2f1058be5b5d43620bdf696882c7af554099105d082b841614ba9a04d082e8c253409c1058491a04163f9afe058be6af817dc0ade05b89ea781612ca31dcf702c29755c0bc6596702e68151c0b96057b02fe8156c0bc9396b02e12656d3196058491b9816bb5aa6058435b18162a5686058bbd89b03f40bdf695d02c563db40bb30968b4668161672ea058a9caa8175ab2ca05ff4ca2816181ef205d9848563b640b08716902c7aed240b1dbb7102fb015440b17cb6102c78ad040b1fcd7e02c76ad780b0a3b6e02c5825380b5dad19ce7b0163d76ac058eddb30162f968c058f15bd0163b56b405851db5016bb5a0cacca02c55d5c80b9ff95202c20e5880b0c394202c28e5f00b16395c02cc375b00b09234c02c2ffdd00b17ff5402fffe5900b097f4402c2bdde00b164f5802c5c3da00b15cd4802f14e5c00b1ead5002f0545800b79634002f82e5ce71fff98bffaffe7b7f26618effcdf81d38019ff985ffbbfe62ffeaff9dbfcb3fe62b9a8ff98f3fbdfe7f7f2097edbfccc3752ff1d7f9d8bc8317b2ff317ff73fcfb3e54ff31de963fce6fe50ff3dbf97dfcd34bd77f30a5d64bc76fe61326fd40cdfcc2005d7f31ead55fcc248d97f30bff45fcc5ffde7f3097f59fce94e5a7f3796349fcc5e5dc7f30ac951fcff3e587f30a2b41fcc736dfbf309db5efcc297dbbf3dcf94efccf875dbf3165d56fcc55759bf31e8b46fcc262debf3158b5afcc2e2dabf31d934afcc5e4dcbf3085352fcc794d8bf315d342fcc752df3f3174b5cfcc2d2db3f30a334cfcc272dd3f3165354fcc5ec593f30bb144fccc7b5e3f31f5158fcc20c5a3f3c0f948fcca80dc3f31fdb50fcc5f2d83f3097b40fcf8be5fdf3094d5f7cf1be5bdf31eed4f7cc2c55ddf30c0d577cc220d9df31643477cc550dedf316c35b7cc598dadf31e2f4b7cc798dcdf31e31537cdb57c1005c6f98fd8a1be61246faf985ffaebe617cadaf984baa6be63dfaeaf98e81aabe62e06caf98b61a2be62cc6f2f98b67acbe62bc6d2f98668a4be673f21d82f17cc200545f31fb1617cc2b4505f31ed13b897f3e62f56bcf9aed6ae4a3b9f30bff4e7cec5e414bdecf985ffab3e701f2ccf9c87c82bdb19f31fb17a7cc2ffd69f317ff6a7cc7ffd29f31e8b727cc562d49f31d93627cc214d09f31cd37c7cc574d71f3090b6c7cc28cd31f31635747cc9a0d51f30851647cc314511f30897787cc5ec561f30bb1687cc2424ce0d90f985ffb83e614bea0f98baeac5e381f320d92ed6603e63d5aff798bffafde6117adf79eabca7de614baef79d3bcabde611eecf79b65da3de63ddaf7798a9dadde61456d7798ebda5de6fc0ee779c51ca70034ef31ead63bcc264d0ef3fd417dbcf054576f379636dbcc7bb536f30b1575bcc567556f30b9d65bcecde516f3096579bcc7af5cee1b3798600b4de610e293798ac8b8de65406a379923eb0de63fb683798515bf5e62f96bd7984edb75e611569d798f2dbb5e6181aad79841ab35e612928d798f50bd5e62d22b5798a9ca63c3aaf309234abcd34bdcaf3099352bcde58d8af3713d42bcc2595f2f315a55cbcca80db2f31fdb4cbcc2af5d2f317cb54bce39046f19c979d8bc87e7b12f31fa178bcefea4b5e1b1798f56b45e617fe91798bffb85e63ffea179ce2cb05e7927281798f7fbf9e6118ebe798f73b79e6156e9e798ab7bb9e62e3eae798edfb39e63efe8e7984bfbd9e639beb6798e9fb59e63fbe96798f1ab99e62b9aa6798446b19e74a728679e0a8be9e6f2c6ba79f5dcb69e615ee9a79d93cba9e714f2aa798feeb29e63ada083cc53cc22ede4f36e6d56746c9e63d5ad2798491a49e617fee27984a6a89e6165ac2798feda09e61076fc798be5af1e61056dc7985e5a71e63b56ec798b9dab1e612f6cc798a6da31e780f2f4798f76ad1e63e3ad479858aa51e770f2e4798b87a91e708f2c4798ede8598b08f315e37c3cc590cb555b87985ffb61e766129879fbf0ba1e7bbc2a8799dcbb21e62c9e88798441bc1e6cc76b079862eb41e6183290798b74b81e678cea079b955878bb80f30c01403cc21c5ff730bff5fdcc2f95bf7315bd4fdcc5c3ddf73b30957dcce30d9f732b4347dcec0c5ef7308535bdcc9a0daf7316cf4bdcc534dcf73170353dcc25d58f730bd143dcc5f45f77316095ddcc2d05b7731d894ddcc58856111ebb985ffaaee62f2ecbb98564a2ee6129af3b98596acee7ec42d3b98feda4ee61076e3b9861da8ee62f96c3b98415a0ee61456fdb98a75af6e63cb6ddb98b6da76e612f6edb98fbdab6e629b6cdb98b5da36e63ed6f5b9c65cad6e63a72d5b9849ca56e62e1ee5b98b27a96e70372c5b985f2a16e63d5af9b98491ae6e63a7ad9b984dea66e62a3ae9b98b31aa6e612eac9b98af1a26e63ea2f1b98bd8ac6e617a6d1b98429a46e74422e1b98f62a86e6471ac1b98bacb52c303731ead7f5cc248d7d731eed6f5cc2c553d730bbd775cc538d5d731e63675ce5ae51d7317b17b5cc7d456d7309756b5cc59543ba996b98f11b9ae62ba6a6b985e9b1ae63fa686b98ec9beae610a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97258b2c87463ce4b66515392c7a958e4b614d335661c963ffefb258b82aec963a0adb258fa7a6c966f9617cef592c574d564b17d36592c7f4d164b1d937992c294d664b1e536992c564d264b1e8b7192c2fcd464b0acb6192d21bc138583258e9abf497978abd25cd12b74962e729d25986ebb4963d5aad258491b3497bc4a8d258a7ebd49615fab5258431b549618c695258f63b949617cea525861fb14963cbe8525e112be496146ab9258452b6496194a9925cfa0ba4962e7ea925d7c2b2497f9f289258515bc49639b6b125842bb4496129a9125853ab849610eaa1258fa8b049613ca81258bd8bf896172abe25915685f4bbc4bae254f12c5e9ddc4b76ad61126b897ec4ace258bcfa38975b8ac224fb12e58956c4bc2256b12c28e5f44996258f43b9896195ea6258aebb189615de8625cda0ac783f44b7c535d12cb675b44b8021483066897784aea25c112aa897844aca258b1ca28963deef2258f3bac8963ff6d225853ba48963eeee2258b13a88974182dbf8e112ffa6562f182258e7bbf0962c728384de12c797db84b30dd4e12c5e9dd84b08975612c2b25984bc4254612c79dde84b1ffb5a12c595da84b0a774a12c7dddc84bdbf95212f6d056681c4258b1ca10978cb2f825c3e2ae0963b26d825cfe2a60963d0ee8258657aa0962baec8258bcfa2097df8af0258ecfac096129ad025eb40a4096111ae02584bda80962ef6c0258be5a00962a56ffc58fedaff1610d6dfc5aed682ab33f8b818556f47bf161672afc58a9ca28139f8b092347e2c76adef8b086b5be2c5f2daf8b152b4be2c7f6dcf8b177b53e2c2cb58f8b1dcd136061f161002fbc58ae9aef161566dbc585d8a6f162f62ebc5860caaf174e320818e5e2c2975178be3c579e2c30fd678b1e5f69e2cf875278b5349239878f176b8aa3c58b9cb0f1661ba83c5e6e2bf716e2c6bdc58eefb77162f3e9dc59f0ebb7168e62adc5851c8cb739b8b09af46e2c32bdeb8b7c5333986d7164b3ad5c5dce2a57170b8ae5c58b1ca97162ebac5c58657a8c230b8bee697ce2c29dd6681b9c5862fb67162eba1cf6cce2c3005d38b087154e2c2ffd938b17ff44e2c7ffde38b14d558e2feb15a38b164148e2c7905c38b1ce150e2c5b85838b080940e2c3025fd8b15875f62c251dbd8b17474f62c231ddd8b1ec75762fe6159d8b09934762e9b15ed8b1ffb5b62c58e5ad8be6c54b62c5d75ff09e6c5ebc287a1b4d8b17396362fc7850d8b0abd37f47eb1617febac58bffb6b163ffe9ac5e062bab162ebeaac58fafb2b1629be8ac58e6fbcb162dbeb2c58433b4b1617ae92c58b57b8b163ddea2c58a9ab0b16132682c58fffbf316133ebcc5d262b73167c3a9cc58f45bb3162b16acc58ec9b331610a68cc58ae9bd3161466b4c59341b5317933294c58fffb9317a7120c96d262c7ffd898bd7854262cacadf18b08395c62c30e5b18b0a394c62c58e5d18b15775462ec315918bc5e94462f2665e18b53934a4c6c3163ffed0c58e82a4316192ee0c58be7a8316a726c998e062c21c5018b0bff7fa2c5ffd7e8bf9856fa2eed153e8b17f177a2c7fc55e8b1f6767a2c2b9d1e8b1ee77ba2c2f9d6e8b09936ba2c5e9d2e8ba74573a2ddab5af09a745852eb1d162eba8745b8b1bed162e721626dda2c3005b68b1ead4da2c2ffdd68b17ff55a2e3515968b0ae545a2c5b95e68b1f2f59a2c307da68b161f49a2c747dc68b171f51a2c2a7d868b099341a2c2bbdfa8bed455ea2e6685ba8bc1694ea2c9884bb59ed458f3bab516533acd458b1cb5e131a8b0bff7aa2c5ffd6a8bc9456aa2c2b5d2a8b093772a2c74dd4a8b08b762a2c2add0a8b15b77ca2c264d728b99456ca2e51842bad99458b2bba5162c72a945dfc28575b928b0bff44a2ef615e28b824558a2c7bfda28b156f48a2c76fdc28be98550a2e1915828b08a540a2c2ffdfc8b0a5f5f22c2ffdbc8bce454f22c2235dc8b1d3f5722efc652609ce4585ffa39167c3af6458f45ad9162b16d6458ec9a591610a6e6458ae9a99161466c645f12285e5b0c8b0bff7d22c297d748b9a456d22fd415b9f19a459f0eba9163d16aa458ac5b29163b268a458429bc9162ba6b2458519b49164d069245e774b891617fea245e9c4b0916111a1d3ec122c21c5f88b09235e22c264db88bb8454e22c7e35d88b0a635622c26fd988b087f4622c77c56889f4458a9c9d44b688b179f6a22e1115288bd7857222c20e5488b16396222e07a43eed844592cebe1162e723588dc22f7e15b08b1f6f4c22c32bdd08b7c535422ec115908b1de94422c5d75e08bfe994f6c6c11614eed0458b9ca4117008ae045852ea8116c696c045f110b6e63008bfe99642c7fe1719f2391cdfc2c5d75af09df85d1c2a7e172f0aef85a9a4ade135f0b085767c2c22351f0b173f7bc2efc650931b7858f2fb5e17fd329238cbc2c2975cf0b2dfd53c2c797d8f0b1ef743c2cf875f70b17395dc2c7a2db70b158b4dc2c764dd70b085355c2c574d970b0a3345c2c9a0de70bd38559c2ec8143af9d3858446a4e162e7ee385e9c48215b470be98561c2cc375fc518385862fbf617fd32d7f8dec2c2ffdbb0b17ff4ec2c79fddb0b097f56c2c75fd9b0b086f46c2c32fdeb0b85855ac2f9615ab0b08394ac2c5ce55471e5858f3ea96173802c5859fb6b2a130b0b17ff3e977e61617feb9858bffb66163c6a9985849a825fbd30b0bff54c2e5015930b30dd44c2f3a15e30bde8558c2c264da30b1d3f48c2c297dc30bc18550c2c2ffd0609c185df8cafa13030bfe897f42c7a0cfac9be8585ffb4c13bd0b0bff4f42c5ffddd0b097f5742c79f5a509ce8585ffa3a162ffef685d142ada1612fed685e942a5a1614bae685e542a9a162a76c6858515a1a163af6fa85ce00aea161072da858b9ca6a161672ea858a9caaa17540a08f6e542c5ffd150b23017942c23dd650b1639551c74a169a5e9285851cb8a162c72fff8d142c2ffd850bc1514142de58df90bd5055e42c74fdb90be3054e42c20e5d90b0c395642c28e5990b16394642c2295e90b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd315bdb482e53262b7963718ac8c048539a3158b56b0c562c7283158baebf4574a2abd159936b745639a69d158b69bb4577122ad158ec9b345610a68d158f45bd4562d96b5158f59b54561196951598f6b9457c4b20818d28ac2b242df5c51585ffa14562ffef9158fffae45712f2d915cce2a6457242ae9158f3faa45612fec9158ebfa2456128ef1158fb3ac4563a6ed1158437a44562c3ee115865fa84563ebec11585efa04561802fe158bffaf8563f3ede15cb72a78561072ee15851cab8562c72ce158452a3856194af6158e87ad85611eed6158acba5856917ee615bfb7a9856cedec615a077a185693befa15effcae85612f6da158ebda6856b55eea158be5aa8561456ca1585a0a28562ed6f2158a9dac8561552d215918087c63242b0923710ac2ffd442b1fff610aed795042b1d137e0ac2e95782b0c656e0ac7995382b1565760ac264d582b0893660ac2a4d182b1eff7a0ac231d682b1ee76a0ac2add282b156f720ac5c7d482b1dbf620ac7dfd082b1cdf7c0ac7f7d702b16636c0ac25ed302b157b740ac75ed502b0b7b640ac5f2d102b082b780ac28ad602b1e2b680ac5dad202b0c1b700ac236d402b08bb600ac77ad002b091b7ff2c30ad7fcb1feb6ff2c54ed3fcb16eb77f2c297d5fcbb1e567f2c28d51fcb0c397bf2c28e56fcb16396bf2c22952fcb164f73f2c5c3d4fcb0af763f2f37950fcbdde57df2c297577cbeb256df2c5e5d37cb1ead75f2c2ffd57cb986565f2c2ec517cb17b179f2ff58567cb1e2f69f2c20c527cbd36571f2c7d4547cbc51961f2c5da507cb4ca37ef2c5b3d7bcb091940b27779617fe9de5ef82bb7962f2eade5cc32878bb9bcb0bff46f2c2235ebcbfee50e9f6d79617fed5e58fffa57978f4ae5e58f7fa9796118ec5e58f73a1796156ef9e58ab7ae7962e3ed9e58edfa67963efee9e58e6faa7963fbec9e5c8f2a279615eef1e58b1cac79617fed1e5cb728297b23cb0bff70f2f3b9543cb088d60f2c74fd03cb0a5f7f72c2ffd7dcb0a356f72e5b953dcb08a57772c32955dcb8e454fa073b9617fe8ee5852fbdb972dcab6e5841cb5b974dcacee8cb72d9cc58449e6e5add3855b34dcb0ac96372c2ffd0dcb0a357d72d1f5d75cb0c396d72c28e535cb0ca57572c593d55cb170f6572ef39515cb17057972c741565cb16cf6972c78bd25cb9fa57172cf87545cbfd616172fac9505cb0bb17e72f4d942f61bce58fd8b739617fe9ce5ef32bb3973ecaace5f872b33967c3a8ce58f45bd3962b16b4e5cfd2b53963b2694e58429b93963c5ea4e58ae9b1396146684e585d8be3962f62b8e5e472b63962d9e98e5a383ba39619a2a8e5c6b2823c391cb0ca94472c79154549f0e585ffac397fac2d0e5f592a43961762e0e58bd8a8397a6cac0e58fa8a03962d9eff658654afd963c8adf65d152bed933ecb0bff77b2c29755ecbfd6167b2fac951ecb0bb17bb2c5ec56ecb08316bb2c7d452ecbd36573b2c5b3d4ecb0ca963b2c79150ecbf3657db2c78bd76cb98656db2c236d36cb0adb75b2c5f2d56cb152b65b2c5fad16cb161b1e527cd962ed2b3658ee2ae593a6cb1fb149b2c7ffdc6cb470751b2c334586cb8d6541b2c23c5facb08335eb2d87f5bacb1d934eb2c5ff5dacb16f356b2c27cd9acb1de505ca635961002f5658fffad5961622d5658618a55962d02e5658ac9a95963b26c5658ba9a159639a6f96585f085e4372cb1ead6cb2c32a532cb1e4574b2d298d52cb0c9b64b2c2a6d12cb169b78b2c5f2d62cb082b68b2c28ad22cb1e1b70b2c286d42cb0cbb60b2d328d02cb09797f32c56757ccb1e1d0eee779963d5a9e658491bb99617feae658ed2b399610ca8e65aed6bd9963b56b66585d5b59962f5696658fd5b999610d6a6658be5b1996105686658515be9963c56ba658a95b69962ed69a65860dba99611b6aa65845db29963bd68a65848dbc9961856b2658ff5b49962a7692658b75b89962ef6a265cc32b09963c5e82658bb4bf1978a32bc65ef82b719614ba9c65848cbb1973e82ac65f592b31963a7e8c6585d8bd1962f62b4658418b51963ea29465a651b919629f2a4658aceb119612868465865cbe1963bbab8658b31b61963a060978cc32e7e95d0cb3e1d5432fac9590cb0bb14432c5ec5e0cb094d5832c28c5a0cb1e314832c7d45c0cb91895032c764d80cb09f34032c5d2dff4b0b955fd2c570dbf4b09e569d467e963d16efa58ac5abe961716cfa58ec9a3e9610a6f7a58f29ade962ba6d7a58519a5e962ca6e7a585d8a9e976d4a17b0e3d2c7ffd0f4b83257dd2c5d7d774b14df6dd2c5b7d374b158775d2c219d574b0bd765d2c5abd174b1eef79d2c557d674bdca569d2c2975274b212b71d2c5d75474b3e1d61d2c8ff5074b1e8b7ed2c562d7b4b0b8b6ed2d1cc53b4b173976d2c764d5b4b085366d2c794d1b4b0c397ad2c28e56b4b08a56ad2c74952b4b15d372d2c28cd4b4b165362d2c763d0b4b0a0f7cd2eca95734b0c976cd2c2ec5334b17b174d2e1c95534b083164d2eda95134b17cf78d2c5da5634b1dc568d2e9a95234b5dad70d2c76ad434b0bab60d2c5ead034b17cb7f52c20ad7d4b0a2b6f52c5dad3d4b091b7752c30ad5d4b1feb6752df13d1d4b1d197b52c32a41971b6a58400b5a963f6296a58518b9a963c628188d352c20058d4b0c014352c7ffdf54b17695d52c7715b54b242d4d52d89e5d54ba2a55552c32a5954b0aa94552c7d3de54b5d5f05a06ca963ffed2a5864ba4a963ffee2a5e9c488b9b454b17696152c7715054b1d197e52c2d95794b93a90fb5772963ffe9ca584cfbb2963ffeaca5e112b3296146a8ca5841cbd2961872b4a5851cb52962c7294a58452b9296194aa4a58e92b12963b1e84a58507be2962aeeb8a5cfa0b62963abe98a58446ba296664ea8a5f592b2296192e88a5c392bc29612fab0a58f56b4297ce4a90a58ed2b82962d92a0a5aed6b02963b5680a585d5bfc962f56bf258be5b7c9610569f258515bbc962ed6af258655b3c963bd68f258a9dbdc966056b7258474b5c966c96) (ReplayFast.packedGroup 6 0xdf6944387a4d6115ea9358f868745b926bc7a93f36624d6115ef13584b08745b626b0801689ac5ab5226b0bff709ac5ffd426b1fff609ae1b55026b17657f1ac7d957c6b08e56f1ac7c1d3c6b0c87771ac7a9d5c6b15a7671ac7b5d1c6b172f7b1ac5bbd6c6b1fef6b1ac287d2c6b091f731ac2c7d4c6b089f631ac24050c6b0b017d1ac2eb5746b0c6d6d1ac264d346b1d35751afef55546b160d651add675146b1cef791ac5c5d646b0ac9691ac2415246b9c35711adc58d446b0839611ac5ce5046b0b397e1ac59dd786b1ff76e1ac5d7597a99c35852ebb0d62b2aac3584f9b30d62be68c3585f9bd0d62fe6b4358ec9b50d62f2694358529b90d63ca6a4358b65b10d62e6684358be9be0d61996b8358ad9b60d663da98358bd8ba0d61762a8358ae1b20d7206a88358b3bbc0d62c72b035860cb40d797aab6d4c81ac21c5c06b0923501ac8c05806b1e3b401ac54edffab17cb5feac28adbfab1fdb4feac5eaddfab1d7b57ead76b59fab0abd47eac598defab094d5beac2235afab08ad4beac77bdcfab082d53eac58c58fab160943eac78245801fbd5bcb1aef56eb3adbd5d36aa6f562ceeebd58b1caaf563c0af5d4e5eac565517ab09f379eac77cd67ab17f369eae2a2527ab1d9371eac214d47ab1e5361eac20cd07ab1f337eeac31cd7bab16cb6eeac5b4d3bab1cf376eac56cd5bab268366eacc7b51bab99f11ea67d7562e2eb5d58564b575639de95d58f86b97562ebaa5d58acab175613e685d58af9be7563be6b9d585f9b67562fe699d5c544ba7563b26a9d58bc9b275610a689d58529bc7563ca6b1d58419b47563e6691d58639b87562d96a1d58b99b07562da681d58e79bfb562fa6bed58665b7b562b669ed598f6bbb562f62aed59ea6b3b5618328ed58ae1bdb5733e2b6d58f5c822a3adab0cad4b6ac2ab5cdab0bcd63ca69b562e72c6d591809e3730dab08017d6ac7ec575ab0bff6d6ac5ffd35ab1fff756af755555ab0a51656ac594515ab1e51796ac2bed65ab1fc7696ac329d25ab09a7716ac7e9d45ab1567616ac5d9d05ab14e77e6ac5b9d79ab15e76e6ac264d39ab1d35766ae335559ab1dc7666ac2584174d8cd5d06abd3562c72b4d58f02b535721aa94d585d3b93562ebaa4d5c26ab13563b621dc6c26ac5ab5f1ab15d35c6ac5f4db1ab1fd34c6adf595d1ab1d93546ac294d91ab1e53446ac7a2de1ab16cb586ac26cda1ab0acb4a8a64356174ee0d58f868771b41ab0a27606ac5ce501ab1dc77faac2b257eab09056faac26c53eab15d377aac7f4d5eab1d9367aac794d1eab1e8b7baac5b2d6eab0acb6baacc7b52eaba75573aac7c34174da755ddaab1d562e0a87558593bed56f67e0ba6ddaafcd55b6abbd554daac2e9dd6ab3e1d55aac28d596ab9f4145aac22342ccdf355bcb1acd564602d355bb36a4d563d7ae355855ea8d56e29ac3558e9ea0d563e3afd55be559802b7aabfe2906337755712f29d55cf2abb5562c1aad55da4ab35562bf28d558f02bd556120ab555ef2ab55563df6955585e3b9556182ea55585ffb15562f2e855584c9be556142eb9558b9cb6556132e99558fffba556192ea9558e9ab255610ae89558b7dbc556a7a6b155852eb45563e2e9155e0aab85563cdea155ccd0832bb82ab0b9740aae6685fcab8a695f2ac5355b681de558bff8565b3cab17ff772af81555cab15f9672ac78151cab09057b2ac565d6cab0bff6b2ac7ffd2cab0bc7732afc9554cab175f632ac537d0cab1cdf7d2ac5b7d74ab09876d2ac561d34ab0bd7752ac5abd54ab1eef652ac264d14aba05519937c9563df6b2558600b495617fe9255d02ab8957d8aaa2558ea0b09562bf68255856bbf156126ebc55845bb7156156e9c558adbb6fe3d8ab0bff562ac5e5d98ab0993462ac285de8ab17395a2ac215da8ab84554a2ac741dc8ab0887522ac311d88ab1d47498a61156a7a6f85585cbae1563e2ed8559180a61563c76e8558be5aa1563fb6c855f82aa2156162edbf8f82ac21c560ab0923682ac5e3520ab1f8d059678157cf2ab494d02ac7ffd80abbf95402ac267dff2bcf95064b6fe5617fedf95c7caa7e563a6aef95852fabe562f2ecf958482a5e531f2b17ff7bcac7e7d6f2b15976bcad9f4d2f2b1f0d5a4a79e57192aa795d5cab6e538f2b0b4d43cac5d35f72b08715dcafd5a41245db9585ffa6e5614beeb958f8685e5b572b64cf65cac264d172b30dd79cae4e55672b179f69cac7c34132d9395e1cab8e56178ea3958f8685e9b872bbd9541cac305dfb2b1f0d0aeb6f657db2add958f7da76563e1a1e86f6cae36555b2b0b1766cac7c34195d8d95eacabd65615deb5958f8687c5bab2b1fff4acae9655cb2b51c104cf696563a6ac595dccaa16563bd2f995f4cab6fe3732bee696ccac58e5332bc99574cac215d532b1f0d0f2f72656f2c68995cd4abc656121ab1958f86b46562d2e919584a6b8657bd2aa1958f5eb06562c2e8195ad66bfa57aaf20a96df4ac5735c571de95e7e2a7a56bb5aee958556aba563fb6ce958be5a3a562bd6f6958f5eada563d5ad6958b0ba5a5643b2e695ad66a9a563ddac695854ba1a56162afa9585ceaea562b3ada958ae6acde3352b7013754ac2975552b4013654ac225d152b1d0d794ac767d652b094d694afb255252b5dad714ac76ad452b086b614ac5f2d052b152b7e4ac7f6d792b177b6e4ac2cb5392b15cd6b407b25761d2ac958ac7b3256cfb2d168c64ac5a1de92b1f0d0b7d6d2561002d4958fd8a525617fee4958bffa92563ffec495e28aa125616c2f8958bb0ae2563ec2d8958e7da62562bf6e8958e83aa256110ec89584c3a2256188ef0958f23ac2563a8ed0958fa3a4256158ee0958b00a825700d2c09584c9a02563a6aff158b43afc57462adf158bfda7c562e72ef15d28aabc562d5acf158fffa3c57262af715d154adc56146ad7158bc8a5c5639a6e7158569a9c562da6c7158ec9a1c562f26fb158429aec563d16db158b65a6c563de6eb158ef9aac561196cb159f0ea2c5663daf315adc1acc562b86))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17114706c2145ec1b1cd35b06c5b4dac1b1d934b06c214dcc1b09d35306c31cd8c1b0bd34306c2365f41b0bb15d06c3315b41b1ec50f98668363d5aea0d841baa836129aca0d845ea2836142af20d8456ac8363ddad20d8566a483680d2e20d9225a88363a0ac20d8b88a0836ccc61556fe06c7ffd781b17e96e06c5d75381b0ab37606c5acd581b1eb36606c26cd181b15b37a06c764d681b17936a06c214d281b0a537206c794d481b08336206c5b2d081b1ef37c06c332d701b17f36c06c9a0d301b31ed7406c570d501b395f6406c2e55101b15fd0ef27c0362d5ab00d8f11b403617fe900d8bffb80363ffea00ddb7ab00362cda800d861ebffd6147abff58b1eb7fd6127a9ff58b51bbfd62a8eaff585a3b3fd611ce8ff58e73bdfd63e6eb7f58b37b5fd62a3e97f58f5fb9fd62efea7f5847fb1fd62b5a87f58b3fbefd611bebbf5c034b6fd613269bf58e9abafd7edeaabf5c5fab2fd61472ec08c5faf4fd5e7eb1d9759fac7c3410bdd3f5d0faa4fd6f2c6e3f5defaa8fd6853ac3f58b9ca0fd629eefdf5d378aada37beb0a5d6efac8c053beb14f776fac217d5bebab6966faffbd51beb1d977afae67d56beb17df6afaf1da52beb431172fac28d54beb28cb62fad76b50beb0b957cfadb1a573eb094d6cfaf3f142a7d99f58491ba7d7c3eaa9f5aed6b27d72c0a89f58ed5bc7d62b46b1f58be6b47d62f9691f5eba8a9183c3ebdf6973b4687d7c4eac1f58befa07d7bdeafef585648765b7deb0a5d0eca77bd610be9ef59465bbbd63b2eaef58446b3bd62a7e8ef5b634973c3edeb09050ecb6dbd62d5ad6f58f11a5bd617fee6f58bffa9bd63ffec6f5d9baa1bd612dafaf585beaebd62efadaf58fbea6bd61946eaf58663aabd62d8ecaf584f3a2bd63bcef2f584dbacbd62eded2f5864fa4bd63f7ee2f58a7fa8bd63b5ac2f58436a0bd62dfefcf58abfaf3d615bedcf5c034a73d61326ecf58e9aab3d716eaccf5fa7aa33d6120a1f96fa7aec3d569eb17396a7ac54e529eb0b39727ac5bdd49eb1f97627ac793d09eb1f0f7c7ac2b2571eb98f56c7ac7c342cbd98f58b2fba3d61002a8f58baeb23d722d2e9c8c47ac248de1eb0abd67206c3d7f6ead0f58400a43d6f2c6e0f5b89ea83d74daac0f58b2fa03d614baff758b7bafdd63f2edf758564a7dd63e1aef758f61abdd62e96cf758665a3dd61596f7758ec9addd614a6d7758f29a5dd62b26e77584d9a9dd63fa6c7759ea6a1dd72e320c18fdbac583576ebf2696dbad504d36eb0a5d75bad2f9556eb1ec365bac917c2cbd8b75851cbcdd63d7a1f0ed9bac7ec5a6eb1e2349bac2ffdc6eb17ff51bac7ffd86ebb13541bac3215faeb0a855ebac5a15baeb1e854ebac2615daeb150756bac2c1d9aeb08a746bac2a9deaeb1cd75abac74bdaaeb0b2f4abac2abdcaeb0baf52bac7ebd8aeb0a6f42bac25bdf2eb0b6f5cbac29c5b2eb09714cbac748dd2eb1f2354bac264d92eb1d3544bae24d5e2ebb87558bae89d5a2ebe17548bac20e4a825e175df3aa85d6e27ac1758b06a05d7c4eafe75de3a87abb7ceb17396f3ac54e53ceb0b39773af71d55ceb0c77673ac2a3d1ceb0bf77b3ace30d6ceb08536b3ac21cd2ceb1673733ac592d4ceb154b633acde050ceb15e17d3afa9d574eb57876d3ac2acd34eb1d934c5a7a9d617feaa758fffb29d63cba8a758eaebc9d614fab275859eb49d629b2927585f485e63c4eb160d5b74689d62bf2c2758f02a09d6f7a6fc758b9c831db78ebb1e16e3ac200538eb1739763ac54e558eb0b39663ac31dd18eb0a8f7a3ac2fdd68eb17116a3ace30d28eb0853723ac21cd48eb1673623ac592d08eb08d97c3ad33946f01b875852eb61d7d26a98758457ba1d61246a875c15ab21d76dd288758f57bc1d6146ab075f4dab41d62e7290759180b81d61276a0758a9db01d6105680758515bfed61956bfb58ef5b7ed611f69fb58575bbed63af6afb5855eb3ed62cc68fb5e3dabded7af6ab7b5851c96d53af6b1d3d4bdac7af5cf6b0bf753dac2a650f69c7b584828745b0f6b67557ddaef6d5776b0a8f6ddacb385376b082575dac5f65576b364b65dac5ea5176b176979dac5845676b082d69dac273d276b085171dac544d476b1cd361dac220d076b1d937edac5dcc16f1bdb58400b76d62e229db58428bb6d639a6adb58569b36d62da68db58ec9bd6d62f26b5b58429b56d618e695b58fd9b96d63be6a5b5b9e9b16d611b285b58bccbe6d6172ab9b58ecab66d610fa99b58b909f58bd36b0c7754dac58e5936b1e0544dacf57de36b085358dac5b4da36b087348dae4ad5c36b16ad50dac7ab5836bf2b540dac78edfd6b093b5f5ac54edbd6b17cb4f5ac20addd6b0a2b575ac22ed9d6b1deb475ac2baded6b1d7b5b5ac74f5ad6b1ebd4b5ac22f5cd6b0bf7535ac5f758d6b1799435ac7c75f56b0b9d5d5ac24a5b56b156d4d5acb385d56b1e8b555ac2a3d956b1d93455ac2accaf0df2b58400acad62d5ad2b5e19a87ab3256b1539715ac2a3d456b1711615ad9d5410a182b5bcb1bf2d74daabcb5863bb72d62c729cb58f02bb2d7516aacb58a9cb32d616728cb58547bd2d617eeb4b5abc3b52d75c6294b58559b92d610a6a4b58ec9b12d610e684b58b39be2d62c96b8b59bc0b62d62bc298b59600ba2d610d286b0d45ac248d916bab35445ac7695e16b16c9585ad76b5a16b0bab485ac7eadc16b086b505ac20ad816b1e2b405ac54adfe6b0cab5f9ac77adbe6b08fb4f9ac5badde6b177b579ac2af59e6b1663479aca7edee6b1eaf5b9ac28d5ae6b3d5f4b9ac214dce6b3fbb539ac202d8e6b1ebd439ac2b35f66b799d5d9ac2fddb66b0a994d9afcba5d66b364b05476acd61002cb358b56a2cd63d5af335ec9aaccd63d5ed335851aa4cd67abee3358429a8cd610e6c3358e9ea0cd63d7afd35845eaf4d65902dd3585fba74d63ddaed358af0ab4d62f32cd358f8ea34d61252f5358ab6ad4d63d16d53585c5a54d63b26e5358f29a94d61566c53584f9a14d62ca6f935840cae4d7ec021d94ec9ac5355326b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd22d8a8fa48b77ad214f6f116f6735445b822d6116c5a342b8d822dece6bf0b7b85abc2d8b4687a7bb85bd9cd4e16fc0b5d85b16f75616c589d985b17fb4616c29dde85b16775a16c31dda85b97094a16f89d5c85b0a175216c25dd885b1d774216c2b25f05b0a355c16c2855b05b7e154c16d9985d05b60675416c2975905b1fb74416c54e4e2c5f02dece6ac0b69d5ad02d8400a40b7b39ae02dc3e6a80b63e02c02d8e83a00b6198effcd84e3aff374a2adfcd9936a7f374552efcd8546abf3639a6cfcd8b69a3f362d0ef7cd8bc3adf363b26d7cd8429a5f36146ae7cd850aa9f363d16c7cd8ef9909e30f9bbbcd7de6f6734ccc9bbcdece6b6f369eaa9bcdece6baf37279aabcdece6b2f37e79a8bcd8b46b8f33e79bd9cd59e6f89d5a79b168d0a7764f362d1a169ef1e6f61a4147da3cd8fffb0f37b39a83cd84c6bf736108ebdcd8523b773612ce9dcd8eb3bb7363c6eadcd8bd7b3736103e8dcd855fbd7362d7eb5cd8bdfb573616be95cd863fb97363a6aa5cd8b46b1736f2c685cd9463be736e27ab9cd84b2a5da3b39b1fb14ce6c788dd39b0bff54e6c5ffd939b1fff44e6c7d0de39b878d58e6c2635a39b158d48e6c7635c39b0b8d50e6c7a8d839b084740e6c291dfd9b09675f66c759dbd9b0a374f66c78dddd9b17af5766c5fbd9d9b081f4766c22fded9b0abf5b66c5afdad9b15bf4b66c2efdcd9b17bf5366c59c58d9b15714366c5c8df59b0b5f5d66e01a5b59b09934d66c74d5d59be74d5566c20e5959b09654566c5695e59b17395966c54e5a59b0b394966c5dddc59b1f8f5166c243d859b1e054166dc98df99bef4d5e66de58d3999dccd855eb23a3399b16ad7666c7ab5599b09236666efd35199b2a037a66c7f6d699b17cb6a66c25ed299b0b9f7266cda75499b38536266d5e1d099b0ab37c66e23d5719b1d936c66c2af5319b08bd7466c58fd519b1e8b6466f23a5119b16637866c7bb5619b090d6866c220d219b1e437066c7c75419b1ec36066c30bd019b156d7fa6c5ff45a05bf4d8aefb7d36173e9f4d9b4ebcba3de9b160d57a6c7a5d9e9b088d47a6c2b25ee9b17b15ba6c2ec5ae9b0b9f4ba6ee3242c7de74de326a9d362c1ac74df13aa1d362bbefb4daa09aed3614badb4dd5a6a6d361472eb4d8f5e8243b569b092365a6c2e7d169b0a3579a6fc535669b230169a6c78ed269b093b71a6c54ed469b17cb61a6c20ad069b0a2b7ea6c7f6d7a9b0cab6ea6c77ad3a9b17ab76a6c2bad5a9b1d7b66a6d76b51a9b0abd7aa6c598d6a9b7fbd6aa6fa5352a9b1f8f72a6c5c454a9b085162a6c734d0a9b1d937ca6c2235729b0a0b6ca6c58fd329b0a15056a7a536104aa94d8f5eb25361532894db7728d92be29b0bff58a6c5ddda29b1e0548a6cf57dc29b088d50a6c7a5d829b085340a6c58fdfc9b0ac95f26c5b4dbc9b1e0b4f26c552ddc9b0a155726c21459c9b1d954726c7355ec9b17115b26c27cdac9b167d4b26c764dcc9b1e835326c222c2ee9c64d8f56a19361246fa4dbcb1ae936e27ada4dd36aa693614baea4d85cfaa9362eeeca4d8b1ca29363c0af24d84a6ac937a09ad24de0a8a4937909ae24d8556a8937bed2c24d8feda09361076fc4d8fc7af1362f96dc4d8415a71361156ec4d8ed5ab13629d6cc4d8f2da313612f6f44d8535ad13643b2d44d8f76a5136173ae44d8f5ea9136157ac44deab4a1136121ef84d8b31ae136957ed84d8f4ba61363ea2e84d8564aa1363e1ac2c8e426d76b5109b96057826c76ad609b17cd54cc741363d5a904d85ffb81362bbea04d851ab01363d7a804d845ebfe36121ebf8d8f76b7e3671869f8df974bbe363e3aaf8d8429b3e363f1e8f8d8f05bde362a96b78dd874b5e362cfa978daed6b9e3639aaa78de7e2b1e36142a163ec3c6c2005f71b16ad5dc6c2ffdb71b17ff4dc6c7ffdd71bf00d55c6c2a05971b09c945c6c5725e71b1dc959c6c2f25a71b09fb49c6c77edc71b17c751c6c209d871b08d741c6c535dfb1b16d75ec6c775dbb1b16374ec6c54dddb1b0b3756c6c5cdd9b1b0cb746c6c5addeb1b1eb75ac6c7805ab1b1d014ac6c5eb5cb1b099352c6c74d58b1ba88d42c6de58df31b8e815cc6fc635b31ba98d4cc6d0a75d31b230164c66a6362e72c98d852ba26362ac209d6f8c6f9a35631b2c7d68c6c7af5231b155770c6c795d431b57a960c6c75f5031b17397f46c295d7d1b1e056f46c5fa53d1b0ab37746c7acd5d1b1d936746c214d1d1b08337b46c31cd6d1b26836b46e12352d1b175d122179a3614baa68d9180b1a3614ae868d84ebbea362c72ba8d8f02b6a362fd29a8d8559baa363d66aa8d84d9b2a363b268a8d8429bca3614a6b28d8419b4a3618e6928d8b65b8a362da6a28d8e79b0a361996828d9341bf23663dabc8dc246b7237d91a9c8d8f868205bd91b09c35646fd235991b17d74646c28d5f819f48d8491ad23753ead48defb4a52362aaee48d8f5ea92363caec48dfc14a58c3091b15397c46c2ce5711b15576c46e58c5311b1d117446c7b1411b1a88d8b06b2237c4ea888d8bebbc2372a1ab08d852eb4237ca12908d84ebb8236146aa08dc046b02361072d90cc046fc435fe1bf90d5f86c248dbe1bfc0d4f86c295dde1b23015786c24ed9e1b153b4786c20adee1b0a2b5b86c32adae1b1e6b4b86c77adce1b08fb5386c5ead8e1b0aeb4386c75edf61b5dad5d86c2af5b61b16634d86c205dd61b0ac95586ef435961b08374586c2855e61b1d955986c27cda61b1df34986c764dc61b08535186c7af5861b08334186c5b4dfa1b39330f2b6f4362aeadd0d8ee6a74379c1aed0d950aab4362aaecd0d8612a3436b67ef50d8441ad43613ead50ddc489fdf32a1b09d77286c28d54a1b850d6286c2584102d850ddc86be4361472f208dc86f2435b21b17394c86c2ce5d21b0a575486c7814c129c90dbb36a2437621af10d84828205b621bfc0d6886c295d221ba10d7086c2b24102da10d8ebeb04363d76810d8be5bf836102ebe0d8f1db78363b769e0d8f15bb8361476ae0d8446a68339c1b) (ReplayFast.packedGroup 6 0xe41d84a6a90763d7ac41d8603a1076cfbaf81d85c3ae0762b9ae438ec0ee2075303bc81d740ef1735503b1fbf5af6720763bceb5ecc40eedfb5e03b0bc7580ef1735a03b0871480ec248dc03b178d500ec7e35803b0c4d400ec77c5ffdbf0555ff6c7f6dbfdb17cb4ff6c22addfdb1e5b57f6c78ed9fdb28c747f6c7af5efdbf4451eb86dfb610e2d7ed8f56a5fb61246e7ed8a86a9fb737dac7ede2e6a1fb63f1afbed8626aefb7e0aadbedd21c878fb37db0c0175f6c21c557db1ead65f6c554517db1d5179f6c5d4567db1e6769f6c253527db15cd71f6c2cb547db1fdb61f6c20ed07db17cb7ef6c20ad7bdb16db6ef6c78ed3bdb14db76f6c5fd55bdb0c7566f6c29d51bdb0b157af6c2c743dd9b5edd2f6b57b78b9a95ed85e3b97b6d87a0a66d2f6c777d8bdb1ebd42f6d2d2c2a1df9ed85b0ae7b639f6d9ed8e83a67b6110ee9ed8623aa7b62a8ec9ed8663a27b74a2af1ed9936ac7b62df6d1edc740a47b6f2c6e1ed8e69a87b62da6c1ed8b02a07b6518efeed8ec9afbb610a6deed8f5ea7bb658faeeed8f45abbb63d66ceed8403a3bb699d60a06fb76e1bb56ddb0c856b76c2c1d2ddb0aa77376c2cbd4ddb0baf6376c31bde55986edf976bebb6168ebaed8e73b6bb62cde9aed8a8fbabb63d7eaaedbcb1b2bb6518e8aeddce690a73e5db08015976c3005a5db1fb14976c21c5c5db1fff5176e0cb585db80ed4176c2905f9db1e415e76c2025b9db16c74e76c7bedd9db0ac95676c581599dbe4ed4676c2e1de9db43115a76d1cc5a9db0a354a76dd01d2d59e4ed8a6aa93b711dac4ed9463a13b63c76f8ed8a9dae3b62f96d8ed8515a63b63fb6e8ed8ebdaa3b7d75ac8ed84b2a80c311db71637876c259561db0a656876c54e521dba4697076ceb7541db16076076eca243f0d80edc6d6bfdb629aabf6dd7b6b7db63bce9f6d8bb7bbdb6193ef2acd7b6c30059edb087147b6c248deedbac6d5bb6c7615aedb17854bb6c5a9dcedb1f2f53b6c2c5d8edb0ac943b6c5815f6db916d5db6fa5b5b6db168f4db6c54e5d6db1d7d55b6c7aed96db17cb45b6c2f2de6db15eb59b6ca705a6db17d949b6c5ea5c6db161151b6c324586db0b4141b6c5d05fadb9d6d5eb6d32adbadb3633136e675b61002ed6d8fd8ab5b61566cd6d8f59a35b61366f56d8ec9ad5b610a6d56d8529a55b62b26e56d8419a95b62da6c56d8be9a15b62d02f96d85c8ae5b62f62d96d85d8a65b618625550f4b6dcef552db17b164b6c2ec512dbf66d78b6c257562db4e0768b6f1ba44db9916d852eb85b6518ea16d849db05b61676816d8415bf9b62a56be6d8ef5b79b612569e6de336bb9b62d1eae6db9deb39b62f628e6d85d8bd9b64dbab66dabc3b59b7dc92966da975b99b61566a66d99b9b8be38cdb08014336c3005f4db15395d36ca705b4db17d94d36c7af5d4db17a95536c268594db16114536c5fdde4db08195936c2d05a4db0ab34936c7acdc4db09b35136c5d0584db1d934136c214df8db0a535e36c564db8db238d4e36c5f4dd8db748f0b406b1b61802cc6d8438a31b61246f46dded6ad1b7e55ad46d8ea8a51b616a2e46d8fc0a91b6178ec46d8564a11b62c0af86df9d6ae1b614bad86d8a6ea61b6518ee86d8f1daa1b61276c86d8a9da21b62f96f06d8415ac1b61456d06d8feda41b616d6e06d8ef5a81b61236c06d8575a01b63af6ffadf5d6afeb63b4adfad8b32a7eb612caefadfbd6abeb6efcecfad857ca3eb63f0626c0fbd6c749d6f5b1ee96bd6dcef52f5b14f973d6c5ec54f5b0bb163d6c7c9d0f5b1fa97dd6c28c5775b1e316dd6c2065375b3a0348c47aeb61246abad8556b2eb6195a8bad85a68e083e75b716359d6c2595a75b0a6549d6c54e5c75b0b3951d6e91a5875b1d2741d6c249dfb5bb2890f336f6b61802ddad8f56a76b615caedad8b72ab6b63b4ecdadcea2bc1a31b5b0c017ad6c21c56b5b1ead6ad6e06b52b5bcaad72d6c73954b5b1ee562d6c769d0b5b0c9f7cd6c2e05735b15ef6cd6f5d65335b49bd74d6c2fbd535bfcf964d6c28ad135b16ab78d6c736d635b094d68d6c21d5235b0c7570d6cfab5435b150360d6c2a243fa181ad8400bfab63f62bead8fffb7ab62ede9ead858bbbab6135eaeadb3eeb3ab615928ead8b02bdab68622b6ada398b5ab6146a96ad9465b9ab641fea6ada7eeb1ab62f6286ad85cabeab610a6baad8560b6ab611a69aad8b69baab618a2aaad848482f83955b92ad4556c779de55b79635956ca31da55bb9cd38b164ab61802e2ad8438a8ab7315ac2ad8a6ea0ab6518efcad8f1daf2b61276dcadbcb1a72b62f96ecad8415ab2b62aa2ccad8ea8a32b62ea2f4ad8fc0ad2b614ced4ad846da52b61736e4ad8f6da92b6192ac4ada4dea12b63ccef8ad8406ae2b6129ad8ad8ee1829d3315b71637456c2595515b0a656456c54e5115b0b397856f02b5615b0ac96856c7c95215b26837056c785d415b52eb0b0b702b63d5a80ade596bfcb62c0abf2ddd96b7cb614ce9f2d8b07bbcb6171eaf2dbcb1b3cb648fa8f2da3f2bdcb6a5d6b72df724b5cb61456972d9265b9cb6e036a72d8b3db1cb6119e872d8f8ebecb667861622dd96d1cc5b65b67dd4d96c28d5d65b4fdd5596d66542bedcb2d8b56a2cb6152ef32da188accb68e62d32d851aa4cb62c2ee32d907fa8cb6bc8ec32da266b9b93065b08717e96c248d7a5b1f8d6e96c31353a5b16477696c307d5a5b1fbf6696c77c51a5bf0557a96c7f6d6a5b0a3b6a96c5f2d2a5b1e2b7296c22ad4a5b1e5b6296c78ed0a5b1dbb7c96ca31d725b1ebd6c96c543d325b2c7d7496cf5c4d695a92dece6b24b62c1a892dd896bc4b62d1a0a7ed896c2005a25b1fb14896f6735c25bba2d5096c3205825b0a514096c5945fc5b0afb5f16c329dbc5b09a74f16c239ddc5b09e75716c5f9d9c5b0a274716ef555ec5b0a8d5b16c771dac5b0ba74b16c599dcc5b0ac95316c58158c5b0a354316c2855f45b4b950bd86e8b62d5ada2d8f11a68b7c45aea2d8b36aa8b62d46ca2d8aa3a28b6168ef22d8e73ac8b62cde)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc03d8effa00f62bfeffdd85dbaff770a52dfddf13aa7f77b39aefdd84afabf776722cfdd852ea3f76899a7b82fbeec5ab56fbb1e236beec2ffd2fbbd9cd73eec59b54fbb0aa363eec5a8d0fbb1f377deec547d77bb08ff6deec56b537bb1fad75eec73fd57bbe27565eec2a3517bb17df79eec765d67bb085f69eec54fd27bb0ac971eec28d547bb431161eec285507bb5fbd0eca7f7761472bdddc148b7777d8129dddece6bb777353aaddd8aeeb3776c6925412c6eec7ffdebbbd9cd5aeee8f35abbb81dd4aeec20e5cbbb163952eec289d8bbb14f742eec27ddf3bb16f75ceec73ddb3bb1f774ceec589dd3bb1ef754eec55dd93bb165744eec5fede3bb1e7758eec29dda3bb1ffb48eec59ddc3bb0c7750eec74d583bb168d6b746077661bafedd8600afb761246dedd8fffa7b77b39aeeddf32eabb763a82cedd8afda3b7617f6f6dd8fe3adb76184ed6dd8e6ba5b7615aee6dd8f6ba9b7617aec6dd849ba1b763e6efadd84dbaeb762b6edadd8420a6b76176eeadd8b2baab76182ecadd8e9aa2b761592f2dd8b02acb762d1ad2ddbcb1a4b771d02e2ddebaea8b763d7ac2ddb89ea0b7612aefcdd84b2af37614cadcdd8a9ca737648faecdd8eabab3761456ccdd8b3da33762c46f4dd8511ad377eebad4dd8a6aa53765406e4dd8feda93762f96c4dd84bda13762a06f8dd8501ae37616aed8dd8b31a6376108ae8dd8bc1aa3763f06c8dd903ea2376186ef0dd8fabac376af0ed0dd9e27a43775c62e0dd8a98a83776ea2c0dd8fd4a03761566ff5d8429afd761362df5dbd83a7d763b26ef5d8b69abd762ce6cf5d8e79a3d762a96c448fbaec7f5d6ebb67dd0aeb75d7614ba975d8aebb9d770ebaa75d8febb1d76cfba517cc3aef6735f6bb14d55daef8d75b6bb09654daed76b5d6bb9bd155aec76ad96bb150d45aec5f2de6bb0c3759aec7f6da6bb094d49aec57341659e35d923ea8d77e9d2c35d9501a0d761456fd5d8f5eaf5763fb6dd5d841da75762b56ed5d84edab57612aecd5d8be5a35761056f55d8455ad5763cb6d55d84bda557614d6e55dc72ea95762a1ac55d861ba1576129af95d8ae6ae5773cbad95dd4aea65761846e95d84d2b733352bb092364aec280d12bb166378aecc93562bb082568aec7a9522bb0c2570aec5f1542bbfb9560aec5ac502bb3d717f2ec7fd57cbb09556f2ec2ed42b119e5d8491bb9762f0626c0d72ef23a59cbb0a03061163977b39af65dcde8ad9762a72d65d8eaba5976e77a871cf32ec7ab54cbb0923632ec7ffd0cbbd9cd7d2effe7574bb0b7d6d2ec53f534bb1cfd752ec2bf554bb0863652ec318d14bb0ac7792ec7b1d64bb15e7692ec2f9d24bb0b6f712ec227d44bb08ff612ec5b7d04bb1dff7e2ec7bdd78bb08576e2ec74d538bb0ac9762ec581558bb168d662ec797d18bbe45d7a2ec599568bb5dad6a2ec308d28bb3f5d0ed57917780baa45dfa74b11761846845d8582be176125eb85db693b61776ea2985d8b9fba177f9f2a85d8ae6b2176129a885d8515bc17639b6b05d84edb417614ea905d8ffab81763ea2a05d8418826c380bb0c3f402ed9f74c691ff9d8fffafe77e73adf9d8bafa7e7611beef9d856fabe76130ecf9d8ac3a3e763f4ef79d8433ade76155ed79d8b57a5e762ddee79d8f77a9e762aeec79de5cea1e76664efb9d861aaee762a6adb9d84cfa6e762abeeb9da398aae7641fe4510e5cec7ffd173b160d3e1a7ce77b39ab39d8e9ab4e77525a939dceceb8e7614a2a39d857db0e76194e839d84d3bf6762acebd9dd57685f9bbb3b0a6527dc67677b39aed9dd2ceab6762ecacd9d8f83a3676190ef59d8ad3ad6762e5ed59d8ff7a56763c3ee59de2e685a7b4b3bd9cd62cee86750b3b14f77ccec27dd733b16f76ccec7ddd333b162774cec5fed533b1e7764cec29dd133b1ffb78cec31dd633bd6e968cede58d233b096570cec29954251a19dece6b0677b63a819d8477bfa7614febe9d84e3b7a763d3e9e9d8ae3bba763fceae9d8a77b3a7639fe8e9d8affbda76f2c6b69dc740b5a77763a969d8564b9a762c0aa69de84eb1a7614ba869d84afbea77d53aba9d851fb6a76cfba9a9d8f5e8323bd53b14d5554ef0545953b1ead454ef6735e53b094d594ef2135a53b247d494eca80dc53b0a2b514ec7f6d853b09db414ec5f2df93b08ab5e4ec796db93b097b4e4ec8765d93b352b564ec7c75993b159d464ec2e75e93b1d9d5a4eea3a5a93b154f4a4edcef5c93bd89d524ec2ce5893b0c8f424ee1c75f13b150d5c4eefa543e7dd89d8491a6277b39ae89d8f5eaa276157ac89deab4a2276191ef09d8b31ac2761226b9d0e84ef6735213b713d704ec7af5413b2c7d604ec2595013b15a57f8ec323d7e3b154f6f8ec257d3e3b67dd778ed1f955e3b52eb678ef1ba51e3bd8e97b8eca80d6e3b1fdb6b8ec5f2d2e3b097b738ee1c754e3b150d638ee23d43e7d871d8bd8bec776cda0bb0dd8ef673418addb1dc98ea6c7615deeb1d8b43aac7610becb1d8657a2c762f3eb31cf98ec29943af9b31d8bd3b4c763d0ec5ccc98efe7b5c63bf6ed518efb475863b0c85418ec2c1dfa3b0aa75e8ec2cbdba3b0baf4e8ec31bd8b99ed1d8b56ab4763c46cd1de08ea34762c7af51d8f1ead476127ad51d85a3a547639cee51d8b37a94762a3ec51d8f5fa14761646f91dff7aae4763b2ed91dc740a6476f2c6e91d8a86aa476518ec91d8a9fa247658faf11d8527ac476e30ad11da14ea44762fbee11d84b2a847614caa468e08ec7ab5023b921d7f0ec7cbd7c3b176f6f0ec2c5d3c3b150d770ec76bd5c3b094d670ef48751c3b09af7b0ec57356c3b0b2d6b0ec7f6d2c3b0c3b730ec28ed4c3b17cb630ec28ad0c3b1e2b7d0ec78ed743b167b6d0ec76ed343b28c7750ec75f5543b0965650ec2995143b278d790ec588d643b0843173e74876cfba26dcc90ee7075c43b0a87510ec307d843b0c9f410eef6b5f83b15ef5e0ec7c5db83b67dd4010670761802ec1d8438ab0763d5acc1dec0ea30762dc2f41d8b63ad0763df6d41d8a86a50763f0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87fd8415beff63c56bbfd8bb5b6ff619369bfd8fedbaff63bd6abfd8bedb2ff62dd68bfd8f96bcff6e94620c0d9fec2e0da7fb082549fec288dc7fb0c7b51fec59ed87fb1e7b41fec5f2dfbfb0a2b5efec78adbbfb14eb4efec57addbfb169b56fec23ac4181cdfd8491a37f63c76f5fd8a9dad7f62f96d5fd8515a57f63fb6e5fd863da97f63af6c5fd8b11a17f61446f9fd84a6ae7f61406d9fdb8d987cb333fb0bff74fef7bf553fb1d3f64fec248d13fb094d78fec780d63fb162368fec31ed23fb167b70fec5f2d43fb0a2b60fec25ed03fb0c3b7f7ec7cb57dfb1dcd138a77bf62aea9efd84a6bbbf63c06aefd85f2b3bf62c468efd863dbdbf614f6b6fd8be5b5bf6105696fd85adb9bf629b63848d37ec7ffd8dfbd9cd437ee3775f5fb1de95d7ec5ce5b5fba3bd4d7ec30d5d5fb1d35557ec54d595fb0b5f457ec5d7de5fb08df597ec537da5fb0adf497ec5b7dc5fb0987517ec561d85fb1fa7417ec219df9fb0bd75e7ec2abdb9fb16af4e7ec5bbdd9fb1eef567ec7b7d99fb099f467ec557de9fb08855a7ec5775a9fb168d4a7ec5ab5c9fb1ead527ec7ffd89fb967d427ec7c75f1fb1d6d5c7edf2adb1fb64414c7ee95f5d1fbb37d547ed0c4591fb4731447ec55b5e1fb80fd587ec5f2da1fb0c7b487ec288dc1fb0843507ec757d81fb63113ce2603f61802ff7d8438afdf61246df7d85e5a7df63b56ef7d8f8dabdf617b6cf7d8b9da3df612f6f77daed6addf62cc6d77dbf55a5df62cf6e77d8515a9df62d36c77d861da1df6f74efb7d8b71aedf63e5adb7d85a4a6df6125aeb7d8421aadf69866cb7d85a0a2df6e166f37d8474924f366fb092369bec7ffd26fb0c3971bec28e546fb1d8f61bec283d06fb08e97ebedc2cd7afb17196ebec74653afb237b76bec30055afb157b66bec75ed1afb082b7abec28ad6afb1deb6abec30ad2afb0b4172bec5964ff21a57d8600b15f610e2857d8491be5f62b46b97d85c1b65f61446997d863dba5f614f6a97d8b3db25f62f96897d8415bc5f61456b17d85e5b45f63b56917d8a75b85f62e76a17d84f5b05f62d76817d8b4dbf9f6bb5abe7da619b79f6f74e9e7d85a0bb9f6184aae7d8412b39f62f7a8e7d8554bd9f62c12b67d8b4cb59f62fc21558cb3ec7ab5ccfb0923533eebef58cfb4731433efa1f5f4fb8a7d5d3ec7bb5b4fb1e3b4d3ec5f2dd4fb0c7b553ece82d94fb14e30b11629f62d5af27d8491ac9f613dad27d8ab6a49f62c2ae27dee3ea89f63c06c27d8b11a09f618f6fc7d8be5af1f612f64ee0ee3ec7ab538fb0923763ec7ffd58fb15a3663ece82d18fb151d7a3ec5f2d68fb16236a3ec76ad28fb167b723ed76b548fb0a2b623ec325d08fb169b7c3ec2b2570fb78136c3ed819d30fb08250ec77a1f63d5aa87d8491b21f62d7a887d865ebc1f63ddab07d8f1db41f62a76907d8be5b81f61456a07d864db01f618f6807d8bd5bfef63af6bfbd8511b7ef6bb5a9fbd8b31bbef63c267812d7dec7ab59f7b092347dec7ffdef7b0c395bdec28e5af7b1d254bdec763dcf7b0a0f53dee4ef58f7b17cb43dec326df77b0cbd5ddec7bb5b77b153b4ddec28add77b17ab55dec75ed977b5dad45dec5af5e77b166359dec2095a77b7b2d05b264ef63d5ae3bd8f1d8c0ab477b087161dec7ffd077bd9cd7edee2cf57b7be5bd6edefc6f53b7b0b6176dec20255b7b0c0966dec2bed1b7b15877adec2d1d6b7b17476adec7b1d2b7b80bd0ae3796f610e2a5bd8fffb16f7b39a85bd8528be6f62fe2b9bd8ff8b66f639f699bd8433ba6f639cea9bd8573b26f617ce89bdc05e87f9be37b1fff58def6735a37b30dd48defbaf5c37b088750dec269d837b1f2f40dec7bbdfd7b0c1f5f5ec547dbd7b0a9f4f5ee02f43d3deebd8438abaf61246cebdece6a3af72e7af6bdde5eadaf62b0ad6bd856ba5af63edee6bd85d1a9af629dec6bd8442a1af62bbafabdf15eaeaf63d5adabd8ebea6af63d76eabd8addaaaf62f96cabd8515a2af63c76f2bd8b3dacaf6ca221eece95edc2cd257b0ba90e8c78af63d5aa2bd8f8eb0af63ada82bd8f5ebf2f63a7a434ade5ec248db97bd9cd4e5ee12f5d97b0863565ec77fd997b0885465ec5775e97b34dd5a5ec31eda97b167b4a5ec5f2dc97b0a2b525ec76ad897b0c3b7aa0612f7b39af8bdd45eae2f7a17ad8bd8fe3a62f62acee8bdd85e85f9b517bd9cd645ec57ed117b0c47785ec271d617b088579aa742f7b39a90bdff9eb82f6126ea0bd8f9bb02f6176e80bd8aee9e373fe7bd9cd5f9eebcf5be7b15dd4f9ec8c05de7b0a7f3cb16bcf71e7acf3d92e5bc1531e7bd9cd7b9ede9756e7bf3556b9ec221439fd973d8fffb9cf616bea73d8bafb1cf611be873d856fbecf62dbebb3d84c3b6cf63f4e9b3d85ebbacf6155eab3d8b57b2cf62dde3326c59ec7ffde67bd9cd599ec5835a67b2a4f499ef6735c67bf12d519ec21c5867bd9cd419efb4f5fa7b08095e9ec2d1dba7b17474e9ec7b1df721ed3dece6ab4f71a7acd3d8b4682bfb1a7bd9cd7a9ef4f356a7bd9cd6a9eee4f52a7b0a51729ec73ed4a7b1ce7629ec2f9d0a7b1fe77c9ec5774a825b93d8400b64f63f62993d8b56ba4f7b39aa93dd51eb24f61902893d8b28bc4f63ca2b13d84a8b44f63f8e913d84d3b84f611cea13d84f3b04f62bce813d8bf3bf8f77aaabe3d8aeeb78f6151a9e3de3c8bb8f6174eae3d8b33b38f615928e3d851abd8f6142ab63d8ad8b58f62ba6963d8be9b98f63b26a63d8529b18f61116863d8f45be8f617e6ba3d8a7ab68f6878e9a3d8ecaba8f6193a156cd51ec2005947b1fb1451ec5ab5e47bd9cd591eff775a47b883d491ec7c05c47b1f61511ec5385847b15fb411ec221df87b15475e1ec331db87b0ac74e1ec271dd87ba2a9561ec5775987b0a8d461ef1e45e87b16875a1ec5e1da87b0ac94a1ec28d5c87b0a15521ecc9b5887b1cd3421ec5b4df07b68255c1ec764db07b08534c1ec282dd07b1df3541ec5b55907b089d0eca620f7b39af03dfbeeac0f62d1ad03d8b4fa40f611dee03d863fa80f63d3e) (ReplayFast.packedGroup 6 0xddc38491a770e17feedc38501ab70e2a06cdc3d72ea370e2cc6f5c38b67ad70e104ad5c38be2a570e100ae5c38b27a970facd21e2ee2e1c248d0b870bff7ce1c280d7387d8c36ce1c2acd3387944374e1c764d53871fdf64e1c31cd13871e4b78e1fe6156387f4e968e1ca80d23871fdb70e1c5f2d43871e5b60e1c25ed0387ae5d7f61c598d7d8708c56f61c244d3d8715e37761c20955d8717c56761c20d51d870a7d7b61c593d6d871e2f6b61c58452d871fa90b6c79b0e2d5aa6c385ffb1b0e3c7686c3bcb1beb0e2f96bac3fcc2b6b0e11769ac38fefbab0e17baaac3a398b2b0f28868ac38f8ebcb0e2adab2c3c961b4b0e2a0616cec961c2014d279e2c38b56a8b0e17fec2c3c8a1a0b0f3a86fcc3fcc2af30e3fbedcc3c861a730e2c72ecc3a398ab30e41feccc3ca21a330f0986f4c38afcad30e3e0ad4c38582a530e1832e4c3840ca930e2d9ec4c396e7878bb0987d8c37c61c253571870a0357a17630e2d5a98c38f56ba30e17fea8c38f01b230e2a0688c38f76bc30e2d9eb0c38f8eb430e100a593cc861c2ffdc1870af75061c22158187f0834061c20e5fe87094d5fa1c280dbe87af434fa1f8d0dde87f3430e9f6bd0e1246cf438f1da3d0e2a76f7438be5add0e1456d7438feda5d0e18f6e7438ebda9d0f37521f2ce3a1c58550e87087d7da1d819d768726836da1c30cd3687163375a1c5e4d56870a5365a1c582d16870c0b2c237cd0e3d5ab3438f01b4d0e3dda93438421bb10bc6871ead51a1c2ffd86871e0341a1c7bb5fa871f1d5ea1df855ba87150d0bcb6750e17feed43bcb1ab50fea86cd43857ba350e110ae702faa1c7ab56a8709236aa1c2ffd2a87163972a1f9c0d4a8715f962a1c26950a870b057ca1c5e5d72871e2f6ca1e220d32871d3f74a1f5b5552871fdb64a1c780d12870a0378a1c5f2d628747a50f767450e17fe0a5ec8a1c5995c287096550a1c2ffd8287f08340a1c2bddfc8716395f21c297dbc870bff4f21c5a35dc879b835721c74fd9c87e2434721c588dec870c7b5b21c59edac8780834b21c5f2dcc870a2b5321fe6158c871dab4321c25edf4870c3b5d21c7f7db4875dad4d21c248dd4870bff5521c253594871f2d4521c7735e48716635921c76f5a487170f4921d9f742f2de24385ffa890f6f06c243aed6a090fc506fc438fefaf10e146adc43a398a710ff086ec438511ab10e18f6cc438b3da310e2f96f4438515ad10e12f6d443861da910b28870ab37221ccdcdbad1a4438491b110e129a84438501b000bf0871fb15c21c21c5b0870bff4c21c5e0dd0870a435421c78bd90870bf94421d3f75e08708535821c5b4da0870a334821c9a0dc08739335021c21458087170f4021c5c45ff070b115fc1c593dbf0708f14fc1c7825df07160957c1c7f159f070bcd47c1cbd75ef07094d0f966de0e3b56d7838bd5a5e0e10d6e7838be5a9e0e1456c7838a95a1e0e18f6fb838a9daee0e2ef6db83dd818288b37071ead75c1c248d57070bff65c1c55d51707d58379c1f060d67075dad69c1c5e5d27071dab71c1c5ead4707086b61c1c5815070788837ec1c5f2d7b070a2b6ec1c54ad3b071e2f76c1c31ed5b07153b66c1c5ded1b070a237ac1c7e0d6b070c4355817560e17fe95838b11b960e18f6a583853db160f010685838be5be60e1056b983861ab660ff30a998385adba60e29b6a9838fefb260e2e6a8983850abc60e8622b183a398b460e41fe918384a6b860e10eaa18384f2826538307080140c1c5ab5fd070bff5f41c7ffdbd07e2834f41c7f7ddd078d695741c28d59d070a154741d0c45ed0747315b41c83fdad0715034b41c2655cd0716cf5341c20158d074fdd4341c214df50716d35d41c28cdb50726834d41ce5b5d5070c515541c564d950708c14541c764de5070ab35941c5bcda5070c194941c30743bc9e283fcc2a8a0e3d5ac28385ffa0a0f0106fc839501af20f48d2dc83bcb1a720e1446ec838fedab20e3a7ecc838be5a320e12f6f483d241ad20e3ddad4838621a520e3c5ee48385fcb220b490709236241c2ffd090709037c41c300d710716cf6c41c598d310708057441c7e0d51071e2f6441c5e5d11070ac95ba87c20e17feb0838b46b420e14be9083e381b820ef2c6a083c041b020f7e061622c041c31edfe07419d0b3d6fc0e3d5adf03f381a7c0ebb5aef038ed5abc0e10d6cf038be5a3c0e2a56f703863dadc0e2ef6d7038511a5c0f1a062e7cf381c780d4e070a03187e71c0e17fe8703fcc2bec0f96061fdedd81c7ab5b60709234d81c210dd60717835581d689c3dd9cb0385ffa2c0e2f2ef3038f56acc0fea06d303aed6a4c0e3b56e3038bd5a8c0e10d6c3038be5a0c0e1456fd038a95af40e18f6dd038a9da740e2ef6ed038b11ab40e1446cd0397d6a340e4cfa0922fa81c7ab56a0709236a81f37f52a0799fd7281c7bb54a071f1d6281f900d0a0716237c81c31ed72070a7b6c81c59ed32071e7b7481c5f2d5207082b6481c28ad12071e2b7881c2f2d62071dab6881c2d6d22070bdb7081c25ed42070aab6081c29ad0207156b7f01c536d7c07169b6f01c30ed3c0708eb7701e580d5c0715a36701c25351c070bff7b01c7cb56c07fffd6b01c77343a7d96038438b980e1246a60385ffb180e2cc6860385a6be80e3e5aba03e501b680e2c129a0385e6ba80e3a7eaa038a86b080b94070c014501c5d15e4070b555901c76f5a40715894901c2f45c4071dd15101d2985a579c2038438a080e17fefc038abaaf00efc2adc038b9aa700e125aec03851cab00e14eacc03843aa300e29e2f40385a4ad00e2e1ed4038bf2a500e764e1fd0f201c7ab5480709236201c2ffd0807094d7c01c780d70070a036c01c7bb530071f1d7401ffff550071d3f6401c210d10070a237801c31ed6007167b6801c5f2d20070a2b7001c25ed40070c3b6001c598d00071dcd0f967fff610e2bffd8491b7ff617fe9ffd8ababbff62a1aaffdbf0ab3ff618728ffd8b27bdff611d2b7fdd9feb5ff62cc697fd84bdb9ff62af6a7fd85bdb1ff62f96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfa8c4f1c2ffde3c791e358f1c5cdda3c7a6fd0fbf6478e17fee1e3ece6a878f4dc6c1e384e4a078e3bf6fee38413afb8e29aedee38b6ba7b8e2c6eeee3865babb8e3b6ecee3d051a3b8e3a6af6e3bcb1adb8f1d02d6e3c041a5b8e518ee6e3f98e8588b4dc71ead6371c248d0dc70bff7d71e9bf575c7e3236d71c5bfd35c71f477571c231d55c716e76571c7b9d15c70ab77971c25bd65c7156f6971c2c7d25c7171f7171c56fd45c71dbf6171c5dfd05c7a0a37e71fbe8d79c70c356e71fe61539c70a5f7671c7f7d59c790e36671c20e519c70a397a71c58e569c7170f6a71c2bdd29c708857271f1c0d49c709dd6271c2b7509c71eed7c71c78ed71c7153b6c71c5f2d31c70a2b7471c7f6d51c70c7b6471c5ead11c71d7b7871c308d61c71dbd6871d76b5bf4590e38b56b838e17fea0e3a188b038e8e6280e3ca21bfd8f2ec6bf638afcb7d8e110a9f638f82bbd8e160aaf63857bb3d8e2d9e8f638f17bdd8e41feb763a655b5d8f2586cd68cbb1c7ab5cec70bff53b1e8d8d8ec71f4943b1d76b5f6c791435db1c5e5db6c71dab4db1c5eadd6c70a5d55b1c5f2d96c70a2b45b1d9985e6c70c7b59b1c54eda6c71d3f49b1c308dc6c708431ff468d8e17fec363d8b1a0d8f4ac6fd63dab1af58e3a7edd63850aa758ff8c6ed638f1dab58e2f96cd63863da358e2c46f563c631afbd36ac71ead6ab1c210d2ac7178372b1ee58c3dd9a56385ffb158f60c68563857bbe58e41feb462dcb1c248db2c71e3b4cb1c54edd2c717cb54b1c28ad92c708db44b1c7f6de2c71d7b74316c58e3d5ad1638f11a458e1246e16385ffa858e1846c163863da058e2cf6fe638be5af98e1456de638f1da798e12f6ee63861dab98ff8c6ce638e9fa398f3486f6638bcbad98e15eed6638564a598f60c6e663b6d0a998e3ddac663856ea198f8e06fa63849cae98e2c9eda638b88a698e10a2ea638e69aa98e129aca638ec9a298e3e5af2638ff9ac98e1416d2638566a498e3b9ae263bccea898e2cc6c2638f6aa098e3cc6374cfe31c7ab578c70bff6e31e318d38c749bd7631df85558c70af76631c7c75e8c58c6385ffb750be8c7b0630f766d18e2d5ad46385ffa518e13dae4638ab6a918e899ac463ec31a118e1486f8638f17ae18e17f26adcec31c2ffd30c7dd430e9f7a18e2cc6a86385a6b218e3e5a88638afabc18e2aaa0874d831c5ab5a0c70bff4831c27b5c0c709dd5031c55b580c7f0834031c24e5ff47164f5fd1c5c458e85dfa38b31a7e8e2c26f782f7d1de58d5f47808367d1c7ab51f470bff7bd1eda8d6f4715f96bd1c29952f47166573d1c26954f47088563d1c7c150f470b057dd1c91f5774717976dd1c2bdd374716cf75d1c78bd57470a2b65d1c58e5174709db79d1f268d67470b4d69d1c2ab5274709bd71d1c76f547471fdb61d1c7bb50747170f7ed1c5f2d7b4716296ed1c22ad3b4714eb76d1c57ad5b471e5b66d1c2a651b4795a37ad1c7f0d6b4708436ad1f9a8c14bd95a38f56b968e17fea5a3852eb168e173a85a3860cbe68e14beb9a38eecb668f288699a3c441ba68e3fbea9a3df4a874fb9347092344d1c2ffde347dea358d1c297da347888348d1c74fdc347d6d550d1c7f6d834717cb40d1c25edfd471f7b5f51d92442cc5dea38491a7a8e17feeea3852faba8f1106cea38e9fa3a8e2f06f6a3a1e6b5b536d471ead6b51c588d2d472819061179a8f11061d3ed351c2ffd8d479aa34351c5b9df5470cb75d51c25bdb5470b1f403466a8e3a6aeaa3c251aaa8fc946caa3da51a2a8f7946f2a3d151aca8ff946d2a38642a4a8e194ee2a38b97a01a345470a516151c2a9d054715a740347f28ef2c6eca2de51c5d95b94709a74e51c2cbd00d1eca3ece6ab28eeb3acca3e576a328e2fcef4a38477a01a369470afb6a51c2c1d29470c8740347928e3f8ea4a38e6bb128e3dae8068c251f6735f14709c95c51c77edb14708274c51c535dd14716d75451c76dd914779634451ca31de147a98d5851da04da1470abd4851dc535c147dd9d3dae6828e17fec0a38bffa028fb39aff23eb91afc8e1392df238efda7c8e104eef238a6babc8e2daecf238a9ba3c8e196ef7238edbadc8e3a6aaaeceb91c5ffd2e47e3237391fcc8d4e47a6fd6391c59fd0e47157f7d91c791d764709476d91c5d9d36471f677591c74dd56471faf6591c21bd16470a1f72917cc8e17feb3238b7fb4c8e163e93238bbfaf48bc6470bff5191c5ffd8647d9cd4191c27fdfa47a6fd05bf6f48e17fedd238bffa748f8a46ed2384bfab48e3c8ecd2384a3a348e2ecef5238fb3ad48e3a6ed5238fd7a548e10dee5238b0fa948e117e5bd6e291c21c50a471ead7c91c248d72470bff6c91e9bf532471f477491c231d524716e76491c7b9d12470ab77891c25bd6247156f6891c5c7d224715bf7091f450d4247e2c36091c297502471dc37f11c78757c4717c36f11e488d3c4708397711c28e55c4716396711c5c3d1c470af77b11c2b756c471eed6b11c78ed2c47153b7311c5f2d4c470a2b6311c326d0c471fdb7d11c5ead74471d7b6d11d76b53447094d7511c280d54471f2d6511c598d144709137911c20b564470b656911c75142c1192238f56b888e17fea223cc11b088e15ee8223856ebf08e3ddabc238f1db708e2a769c23bcb1bb08e2f96ac238515b308e186a8c23fcc2bd08e3fb6b4238bd5b508e3af694238fefb908ebb5aa423a188b108e17fe8423d221be08e3a7eb823850ab608fba861d94cc11c7ab5d04709235411c2ffd90471de94411f9b0de0471eed5811c7c75a0470b9d4811c7675c047abc35011c7d2580471da54011d76b5ff8717975fe1c2eadbf8717ab4fe1c21addf87160557e1c20ad9f870a2b47e1c54adef87091b5be1c23edaf871feb4be1c5dedcf870a0353e1c540d8f87166343e1c32e5f78715135de1c73e5b7871dcd4de1c78bdd787b7510e9f6af0e17fecbc3e2e1a2f0e3d16f3c3a398acf0e3b26d3c38fefa4f0e1566e3c3fcc2a8f0fe9d2c3c39501a0f0e3fb6fdc38be5af70e12f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa1138abfb044e3afe81138f23bf84e128ebe138bb3b784e3ece9e138a9bbb84e3a6eae138fd7b384e10de8e13850fbd84e2c3eb613845fb584e197eb812cb09c2ffdcc2717ff5309ea84d8c27a2134309c3215f4270ca75d09c535db427172f4d09c21bdd427b5e30ab76a84e17feca138bffa284e2acef2138b1bac84e175ed2138ff7a484e197ee213daf1876fb44270bff6109c5ffd04271fff7e09f6735782798136e09c59fd38271e7f7609c25fd5827157f6609c75fd18271e477a09c251d682717676a09c7d9d282715377209c74dd48271faf6209c287d0827161f7c09c22fd70271f5f6c09d6f5c16fd9813cef1ba04f7fc6a813d809b204e3ffe88138eebbc04f002689e2d809c2ffda0271fff4809e9bf5c027e3235009c737d8027168d44f16004fb39affe38b46876db7fc71fa16ff1f678d3fc7a3e377f1f578d5fc7160d67f1eb3551fc7e5097bf1c2ffd6fc7baa36bf1c74d52fc7f9e373f1f67354fc7abe363f1e01a50fc70c857df1c541d77c70c6f6df1c23bd37c77e6d75f1c57759269abe3ece6b2f8e3e0e8be38b97bcf8e3c3eb3e38b4fb4f8e9baa93e38aeeb8f8e2e72b1e0d1f1c7ffd87c708df41f1c7e9dfbc71dd75ef1c2abdbbc716ef5fd46778e17feede38af3ab78e3d6ecde385b7a378e113ef5e38f7fad78f00d2a6fceaf1e278d2bc71fa172f1f678d4bc7a6a362f1c559d0bc716377cf1c2ebd73c71fef40347678e187a99e38a73ba78e2e6ea9e38537b278e123e) (ReplayFast.packedGroup 1 0x3a44e17fea9138bffb244e3ffe8913ece6bc44f2c26b113e894b444e2cfe91138f3fb844e12fe)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119)) (b8 : f 8 = true) (b32 : f 32 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b118 : f 118 = true) (b119 : f 119 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 152, 193, 200, 213, 237, 238] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 213 ||| 2 ^ 237 ||| 2 ^ 238).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h237 : (2 ^ 237 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h238 : (2 ^ 238 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h152, h193, h200, h213, h237, h238]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b76 b96 b100 b106 b118 b119
