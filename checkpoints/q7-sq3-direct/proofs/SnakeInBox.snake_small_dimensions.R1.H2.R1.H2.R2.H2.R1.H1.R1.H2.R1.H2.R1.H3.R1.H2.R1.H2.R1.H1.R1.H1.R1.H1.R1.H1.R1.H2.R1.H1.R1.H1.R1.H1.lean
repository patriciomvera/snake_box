import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 26939175854093) (.fork (leaf 26939175854089) (leaf 26939175837705))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114909770817673))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 1253401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 48932092846103) (.fork (leaf 48929945329673) (leaf 48932092846101)))) (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 105014032031895) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125906229502117) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 92919941079177) (leaf 101716168335497))) (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325255864341) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508519)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 17248559289) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 118210990497927) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333745221) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 119311039013001) (.fork (leaf 137826103698209809360273604) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (leaf 53331750412361)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158341) (leaf 64327135158293)))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704738771155))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 47834326425623) (.fork (leaf 52232641372183) (leaf 65426780905495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458470552)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 140202699579551) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 141303419363565) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4309295) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4260185)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4456863)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4424101) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319))))) (.fork (.fork (.fork (leaf 4506087) (leaf 4424173)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4424181) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828))) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe52c76a0ca16c0a84c547f428c03a9c1dbe079807cd83e7d0fa54f721ffe541f2a3b01ff00ec00efa03ef01fc81fdf4c16a8be547143a501d581d8f514ea58e8ca72a0ca16c0a8ca54692a2624628c2154b1da83285b002d91873a963a329ca83285b01e86a21e83ba54b1da718541942d8150980c220ebe077b83d180f9c07f929bd07e6a963a329ca83285b02a262f2b510f41d620a68d2c769c6150650b6054262a1fa3a980ee0079907cf03e9ca6921f26a58ed38c2a0ca16c0a84c543443a483a680ebc0ec629bd0eafaa1923cfe982d50bca85c87f4a60b1261a84953056963b4e30a83285b02a1303f7ca6f43f2a1ffe53001fcd52c76a0ca16c80ef053911d9f52c74653950650b601846443d0f37820023ffca7fc840c025a01d301d36076a079703cbc0f3c0f3e03d081e880f4887a607a714e581e6e8a67429a34b1d19fc538c027604984161d491e14ce8fff2963b4fa90eac0ee6079b01f141f1c07d803ec83edc0fb807de47df81f80a72c0fab42c4012c686ac3ffca7b48518075383b7c0f300f9707cd03e6c1f3e87d229ee2299d09634e56a718537a0f910fff29ea81ff00fe40fefa72f05d6465d34c00a78885de0308819981d760ebe03bd03bdc1e8c07ce03fc8299da71804b1a0a10cba69d4a315c0cc80762076381df81dfe0f4f07d301fe8a72c07e84533b4b1d19fc53ae11a121b790d08069a0917d3958533b4b1d194e0cfe29c6539fa9cba1d701ddc0778079f81f301fbe07f429cb14e787e5429de9244299d09620a676963a329c19fc538ca4911261a595538ca6e30a676963a33f80ad94932a58e887a0775216c0887143b60a8c079a03e301f681f7407e109308299da58e8cfe29be81f590b60056c05874e3ba963a21e8a5961e2a14ced37143b7012c414ced2c74653833f8161f490e0a6885d6443d14da5177e0ebb03bd013b2995c14d1a6c88eb6077701e7a9a4c14d10bacd35e42f081d880efd4d2608008a6769a414d58a69488170767212c29a14100114ce85346963a329c08140e964dab812c009d80c1f282e5303829a213b298f4299d0e9807680783212c0a4aa14d2122c8fff022f012380e940769076f01dc81dde0ef6077d23bf80a68d2c7427614cbd0b6005b226ad07748533b4b1d19fc0586a48f0a6742eb232e9a58e8ca7067f14c790bbc0bbe03090309c0ccc07cea0bf531a47c701f6024c3495214ced2c74653833f8a61287cc07f384984a61488ff02d914c2c08580b0f060fd1a1a92793ee843d078c8533b4c151f4c04b1a4a9056c0930d2d28533b4b1d19fd3c4a122e8a67465da16e816f605be05bf0335c1d6e0eba077781de41e7c07a007cb81f641f6c07f003f883fa81fd606690258814d1a5980f1a42760299da58e8ca7067f14b390ac00b6e296d22c1c0b124f699c5752d242aa11bf4a58e8ca703908393c1cf4f2ae14ced2c7467f13daa78943f2d161d43eaa58e85b20533b4b1d19fd495a14ce8fff2943212c09dd84d3d275a1494097f20fff295d14a99a4963bee0a688fff03b481e641e6c0f3f07a303d1c0f4a8f4f03d401ea987300c1e0276028b892b0c94202db13ed83ce43ffca4b0528a03fe03fe81df407d003ef03ef80fe40fef07fda22a8a520491453b0a3a1d1bbe0dde294884fba4bac16c694643ffc16ac05b607e7a10c40b10a0ae91d0524a27899310e929c299da4b40fff293981ff01ff40761077d81e941f3e07d007df01fc81fcc0fef03fc03fed1e3c92619a13526803ea03ff80fec078107fb83f1c0f0407aa03b304986929414d11a0c525c248fa1e641e8e07a80783a28bc16de04ec060f49588533a1e825ffc3a68096325a21ffe497d0ff10586a48904ec0587d0fa87e381618295144121d3525a20de4d05b46f34aef85874d4ea474078285d72179a4bdc1622921c1001a1ca881602b64e3b8216014d119748fff291aa315c0cc8066503b103b1c1dfe07fa03fe213b288243ffca3b6860102671477ca4448752075383b7c1f360f9f43e90307c4ed087c84733b0ef81bcc2c9c1e1f0fff1807948481ff4076003b083bec0f4807f207f781fe0a42893ee4800bd1687ff943bc7e7c307ca418843e074d81d701d7d4436080089164533b47c110fc087f024881d241d76075e076309da11cce845946f3034790d208691437901a101a1e06880e9581b881b7e0d9e074b21446811d47ad0ed40778077b81df28865479d1e9c07f403fcd109a8f123f7c1f94a768564f43f6a882218440f45441e0b6005b2288726540c5cc14d11ffe056c288a146b4a3a28edf07cfa1f4809d9469ea396874903b503b980ef00ef7a1f7053468e0221e810ee511c199c0ccf4601e51274276146f28d3d4694601e51bb28d0a1fe68d8c14d11ffe04e602760275c09d4076003f903c79612f44f61d8c0f4e03fa12736715c14601d4c0f2f07c701f300f9d43eea26851a142d902d6830840f1b9e6f09164533a14d119748fff28b3212480ea40f2e03e283e5c1f340f9b07cfa19801e1ed123683a13538087813ee43762377936cc8dda06ef8273c139c0e76074381eb10f68900713dca15a884b085c005d5a36691b3686ce533b01a100d0c0d0f068381b181b1e06d806978501c6f0448f1254783dd90c320a4704bf073591a2c1001122cb00f28afa102409220ebb9c77513942b0144f5a2b0861103d103f7e715c1001122c8cba688222dd816ee0b7a03cf03f78197e269343c6341d01b348d9b4367236790d080686068781a201a0e0d87036001b601a5e069183030fff03d201fc81fdf38ae1ffe333d2884143e891e63c7a1976887a043b94470a246300f199c0ccf4a24ed11e4308819a80f452bce1ffe07a407f303fbe54d41d481e5c07c507cd133a83e44cce0667b43ea0b600b5a07d583f281d5e07c803f303cde620410f81d360ea703ab01d701d7d43ee313ef442a1de1d62a212510468778eeaa87787e9a3a2078e860f83f390b6143be14ced0fa479783e380f9c0fa627baa33f80ad84f6a9c770a676872a3cf80fb207f007f512fdd19fc50e82874943b47e5cf3484ed7409a79a42e6513b590f628134158282ec329c0b6019af79610400429a21759a19a8a8e0547815201f6e0fbf275aa329ca1aa8c1f2868a61090a2c483a1f568a67467f016c2868410b09d7c15b01154042c42bb509a45ab142e8a17e50c62816a329ced3c299d0a6885162811233f89d684c06a1710c1f285c33ad1194e087a308d05d642ef50508533b429d194e0cfe02d902d680b600b5e285681fa092fe874e085813ee443d010f0a0b60f1f957948e803ff010b0a13c93ee443d1416c0f22c8cb978105346816a14589197408a14ced053282d1421519fc0a6e029d014f014f44c41275a123a092eaaa640baf04fed0dca868a069d110c14b7f3b46a0e24c41275a123a092ea856c19bb8f48498749e7646cd21a100d3450740216021e87a021e4614ce8a1a053b4fde820021759194e5064425b01e841e6e856c1e90886fc9d5e087a1ee18f0682eb232e9a0ba8612061381760176f40720ad938ae27dc9c9387290a676621233f89d908d0f069b81b39e2241580a06a50454533a175919748bbf03090309c0bb00bb72620a329c19fd407214ce856c281ba33ec0cfc0cfe0537014e80a780a7a275a0a9902ebc43d838dd4eb0275a4d078533a1759197485e106639310919fc056c99d54eb4247401ff892ea9da703c8b1de1d4ccf3485cca3cda79ab49610cb1501f247401ffa603c16c0329807e8583f056c0533a12c4a02885b202d803c6d10f41f9a14ce8534427613fb511fe051128062307e803c1f99161c392f4217010c1a71c15800b085001021e04fb93927073608008fff02e0048951756855206cd21b393906868406878341c1a5e06d606df820690c080658421102c9c48743c6d11540b0f260313f9810f4042c78f10a6744e781ec50ba01d2b443d01bb13a4c9ee614ce8fff27ca223fc0a22050e050f934f49d684eec27e8a3cfc98861fca9f8e078103ff01d941f8c078207f70161097ec8b5b82c10fff27d881ff01ff40760077d03bec0f4a07d003ef03ef81fcc07f825fb22d6c9f688560058712bb21df43ffc1f9e85b697830401429a22eb91976c8e844b7025bc0970079903d003d1c0f5007964795213b0183c099e47032381d1bb406ee071381d080e204f9603362297d513c14d10a4a9d7e0a688fff278fa2d589f0284b4074d01da40f300799079b03cfc0f400f4703d2a3d3c0f504f6a0276497a87ff93dd09ed08518075303b781e5e0f8e03e601f411f4c4f6a24740faa87ff810f80e940e9b075381d580eb807614763925f1194e0b5a95d30fff27ac81ff01ff40efa077d83e7c1f7c07f207f301fe01e3ccf5a26848ffb8653cf02a7952329c16b405b0276513cdd9e864f4f42dd01f6a79ed3d209e7a8eb7077783cf81f2e0fea98810eab03b901e680f8c07e19881045e03a481da81dbe0778077fcc40a798a1d781dec07a207cd83f7e781c6110308c1b571e8683c3c1e3f31029e5e887a1f95087a03ba01f201d5e07e895094c43275a13bb092d04c42247401e041f8c0782261d216b277041001122c8fff2788a2058102e091e048f81da41df4877e2789123a03c0c161271dc3ffc9e088eb603cf03cfc0fb007f26621a1e31194e087a07e522c3a66942c3e77b41fea578c3ffc0ff8076003b083bec0f4807a507cf81f400fbc0fbe07f34af6a76013b409a7a4eec07ff93bbc0ff93bae0a68cede26214eeb87ffcd4087ff93b801ff40efb03d281f401f7c0fe603fc03fed9a123c7a0a68ced343cc81e801e8e07a803d521e711e0ec398060f016e009d9256291d04975443d0791a766a3cb80f4d394e9d844eca0c39ce3b87d5a21e83c4c17591974862c062d017640bb850860f90887a1e1f0560274e13ae99d608f2e03e2cd4e87ff93ad09a9c8f3603ef323a07e343ffc096807a4647407a982164ea28200217591ffe040c04b581d300f4407a447a701010101c0bb605ddcea1a74bcea0a72fce9185d522ead170c0b879d3305d642f0017866a748575439efa220d9c8d0f035f10fec9a9c87a64e690a6742e002ead1b348d9b436721a100d0c0d0f034d0359c1aee0d870363036e80dc40d8f036b0501c9cf885119ca74e53448b2299d1974ce6f432f018c4195ca702064b2249914ac08ea0a090cba4667a22a808580916465d23ffc0910890f53df8a0ac119c0abb030202499674032be3cecca18227fa366d1a1e06860693835d80dac06c002c7139381e0c88aa0216021e842ba3cde14ce88ff0288814d109d84e4642b00ce29d30432e91ffe0604032c232bd0c840ccf43190336c36f83daf09110a6766a7138ad1d34076903ce2cddc7a424ba94f3b236690d08069a2716214466abc21e8783c299d9c4e843e03a54e04a6b10299d9c30874907752cddc7a424ba94f3b328601b348684034d137a90a230e8614cece07475581f5966ee3d2125d4a79d994300d9a434201a680d424dd726eda299d0a2322fe14cecde9475b878bc66ee3d21183d12ea53cecca18227fa36691b368d0f034201a181a56069a0350837389bd48a760535829bc0a220a1e2548936c90b812a269b35376e9ba48ea603e4acddc7a424ba94f3b328601b348684034d01a849bb04dda26abca5d8533a144636e4299d0b804dd4254aca368533a144659b41001122ccdcc2620221f810ff355a14cec9660f49103f49ad84daa453b029ac14de0511050f03a583cecca18227fa36691b368d0f034201a181a56069a03508373895224a9002002172833fac5a820802108808b4845208f54d8819bb8f4843cecca18227fa366d1a1e06860693835d81b1c06ca0360037389b3085c0259b4a3682c60299d0bac8cba42e50ad98178cca636548a1908199e8b8602900337c94babdc98ccb0400448b221f810fe04410403135e40bac8cba42e502ea91b34868406c381b8a097417590b804d5145d5a36691b36868403430361c0d80057442a8935545e341001122c88ff254d221f810fe080602030116592c010ca080089164533a22f8117e077466aca144410f43b3a10f446271d9d3dc57a03495e9aa505d645f5017d82c0c10b022cc17009302c9801757091642b01351109200491074d01d8892d0842c10d6215d87ff933a89a7a4d3943cc03e7d91d01f5208028fff0209125f03b0c10050a688bae47ff9347112dc096f03b481e641e7e07a007a381e951e9e07a803d530e60987c9e2f19bb8307809d80a2e0f45925618e9a0b6f0783b10bdd1943ffc9a308fbe64740fc787ff9341c0ff80ffa077d03bec0fa007f207f301fe01ff6b377268483c79885f23ce16de4c1a92294c432474131080f024c3e4f178cddc943044ff4f3b27a2c1a1e0d9a46cda36380d940684034301a681b0e06c0267802abe45ec1001122c85d6465d21728155f316e0800891646539336d117c08bf048f0247c0efc4cde4216021dd9ac4299d1d9c85118c4f4cd743cc03cfc1e9f272a1ffe4cd203fe03e7c0fe52732995a8b3a262a932f00bac85ca055782ea91b3486ce43420343c0d8c06c9036801af84ed60ac6454d02a6c0b182b66178d0400448b232e916ec0b7a1349acc551b348d9b434201a181a0e06c01468319761fbc14d11974cc89462b819900cca0ec7077f83e980fc20fea03fd013b011540a676645ab2784ed0042c0e95a1bb11bbc8dda06ef839181cec0e8708038f169139c09cf03dc23d995948409a1e3eb38a48d90bae465db31fd0bc8066a066b03afc0ef80f9b07efcaf3829a222a898bc4c612620214601d4e0edf07cb81f4809d84c710787acdc1c97cb2784ed04c6303d6210b04a0e8d1e434821a101a1e0d07036801af84ed6f3563a56c9930dd92693598ab10b06cd43b9c0f8c07da9731442e02c6016810b428422227f081a82eb232e90c580c5a062d817640bb80fdb42c202d680b940baa46cd21b390d080d0f036489c44a10d23a03fb523a03ff523a07fb4299d19fd2ea61ffe4c3a477db24903c1414d11ffe4bfe2614a1e640f400f4703d2a1ea01e7687aa61cc03c1d183c04ec0e9d02dae4ac4299d1ffe4c1907fd01d840fa00fbe07f301fe01ff68fda478f22dac983404b192292bbf4ec3053466000498491d0497b24be052a01fee0fc703f723ea80f228584028b016d010f407ea6602ab351593c9da266ee43d81e708693957d2b33e14cec9211fdd0a6747ff823fc09604bf643d003f9991d03fba0a688fff25f1a1398150e3b0107ff852a00fa007f807ff83fe80ec20ffb47ed3245116ac0b6a1ee248eb829a23ffc97664bc007fd01d840fa00fbe03fc03fed1fb48a2e25e20161097a44975657648f382b010ef416d413ee4376237790de48dda06ef837980e7c0e87073389d8490842d580b62497561d8c914a4bd923a092f80ff707e383ea811540b0f2381216c416be1da74e16c3b9829a23ffc0f320f4703d2a1ea01e7687aa61cc028ba4904299d194e4ae9259ab2e7d09620b0f24e601e7110f524d614cecb98425882c3c93980eea638143a1829a213b014cecb8e453b029dc161e3dc4183d010b231dd2ce024c20b0f24e60f71060f41e2f10df92b5033604b82636e07c98216111184a0e4b7d61d00758a54d062e40f0a8784478b32d2414ce85d6465d254018c8219fd46cd2366d0d9c8536029c01a100d0c0d0f034d0357c1ace0d87037101a780d4a06b206e712d4c13b419b944bf12d581e1cc20e05e33298d190c68060990099e4e278e0682002175994f4b3ac24c1b25c84ff88658420c02f584bdc14d1144c0514078721e192a00c64106cd2366d0d080686034d0361c0dc4069e06e7125ca53d4299d09611c0e161f172e14ce853442eb232e91ffe0ffa03b083bec0f4a07d007df03f980ff04af6025882c3c93983dc41e908c1e83c5e21bf257aa23fc8b9625bf0dacb1118121ebced12838f40109cc0f6f44738cc811754a7c203d921804170c127d5078a4cdd19de0684069b232b994c60db6034302f190c708d2a02fa0277c4bba08f747c3a1080144c052e02643cf5a54d3d1a87ff926d478f43f3995dd2b6e14ce851195b70e6720430b0e24e6a299d09603377885f0b5602d8016c816bc0b0f05d7232ed95b485e405e5019a819ac0ebf03be12a683c74299d09624ad54783a21e83ce52b4d91561e2a1ffe4acc03b083bec0fa00fe6254d0f1ea562a21e80eb00eea03e483f2c0fd32a0a1e343cb2074b83b3c3b4e87900a54022a808580a67460f84fb90dd88dde4379237681bbe0de6072301cd01cec0e8707338401c9554078544e7183d8533a2eb9197684dc1e57018a10c48062505e7219b118f617554260013080f0889cf930f49d142c212a590b612a4a93992a4a14ec0a6b0537ca89843d0fcea53285d682e04a8e863349738a80236690d08069a0350824598db4c651422404b462d442d58161f2a020a688fff94f9053447ff9261810f40fcf4276497f82002245914ce85d6465d23ffc195e8cae6531818c80c088ccf42fb02fa80b98342564d002c1914b61cae4210c5678643929885e3504a02eb432e90c843d3c0667a30b8d4ac299d0bac84b10f17886fc72bc9e764687836691b368d8e036501a100d0c058c034d01a840d800dce15b301728178cca455e9e41278533a175919748cae432c219080bd005ea0667a6a55170c05380535015d98b5072ba122c85d6465d23ffc94304a190f17886fc72bc9e7664c0a343c1b348d9b436501a100d0c069a037501b000db04a1c5e9e017a40c6249f0178d0cae43210321e508d2834533c1b890dca86840345036681a74122f3ced0a67465d2333d9404895f029c848bd0d348d3743420343c1b3406de037301b464f2c10010bac9e2f10df8e5793cecc98145e32343c1b3685e802f50349c0d900686059721b001b9cf37e199e8bea02fb02e5820a4c9dc033ca2c780c3225210825857682e0127897968174a0bac8cba46572196117d606428787091645d3a16811b348d9b458f81a100d0c24f1434f09486394d26449396842c24c322c3a4e4415824dd526d50ac00b0e937549c409178f3413c5e9dae0bac869a469ba1a101a1e0d7a068701b443caa276b675f0a674455012c47b8843d842bb49a742730299d0a688fff0276013a809d007b247b7a12c4161e0449183d4432843d03ffc1f9e88aa0533a12c4161f267a14ce8536684b499a0216021a83268f2fa14ce89cf07af274ad10d406ec4c9a037683c389ee614ce8fff05ab016c0930a4986043d03f3d09620b0f92ff183d337d087a0fd305344276189fa4b90ceb134cc1701e63c6930367416c03298b07e91d03fde91d01d9a91d03ffa0f54c3980e9d1256192970e4e1ffe49631f9f05510b290a6742eb232e97a400644064302f19199e8b860290428e87ff925883b0432e90dbc9e881b7f48e80fd548e80ecb3d13195f0d1b59d4068e868f21a450d0806880371036794654329c9292494f0533b248508028bae44b7025bc4cf432ed1c0c870461d4070582d61247879dc299d160e493424a0212c491d08f0745ad9248079dc299d096248e8425a03a680ed20798079b03cfc1e8c0f4f23810f07a490021e814cec9214533a12d01d34076903cc03cd81e7e0f4607a783ced0f3884b1908d04014533a2098096323a2923c126191d1040145d7225b812de0c1e029a3245809d8267a1c0cc84d0e0b053447ff923a00ec00efa03d201f781f7c48ff45171241091f40fff078f216c4376c3f3e0a68c8fb07ff83c790b625c920a688fff247c03c79145e2c9e247728da9ee28161891e685600b921bb687ff90ef87e7c299d08d20a1f09110bae4304830685e743ffc1f9ec3d8886f0401429a22eb91a0c475842a301528152c0a97075583ab80ee40ee703cd01f181f1e07da07db03ee81f7607e103f10207808200586027612105183c056c919546d514cf48c445ab11dc80b6c0b6f23ba078aa45d03ebd908c07d6645f021e83c542d6e38150f05158e8a9a0b190b3a029a222a891548a2f02e8122c4162e856091570e464392237681bbe0742073fba22843d07d6829a21e298e3e470242d881f590858484905170245d0ba0487e200b22dfc170c3f92433b1221c196ec2a21d11232780e848e8646ed01bb81bde0e4f037d039581cbc059a44732249c173e9eea1976873e473f237680ddc07420394019b10c741666197685c902e61218d0e7c8e7e473fa37680ddc0ddf037c81ca80e8406f8039403a380e340b4e42d321930193c066c447f2681c0c74179e467517998533a32dd85440c9e03de21f056bc4473e61c8814d8865cc55622b281a1027b08d1e034b034ec0d620daa03730abaa1aac37680de2074203a03a228533a14f014f518e20b5844ff46878343887b11e3e0a688c1e051711df98ed007d645b791e3814ce842c23c8a2ce88f6291e213e4a3159187c061623e6a30ec8ece0c3a03de2d7111bb40e4f039601cf8196e865c5d1121900193c0c5f074321d150f8286ee06f30286c1cac0dfb22d011f710a6c0538240121b891b8c86840343036680dcc0dd60d4a8948886ba05d442e48fa21169c849c02449258848b232e98fc047ef4342036680dcc47bf46eb2375d0d0c0688069b01b14352a0ccf42e601751170effce122c8917434d01ba8684ac7bf45c3037390d0c0d9b02ea2172417340b4e49310926868f2347d0d0806868f270a6761c4867f51a3c8d1f434201a180d340dce23e8229a80a40d09654c89733631f86718533a1eb9139e311d1283a11241a3c868413ff90ee03c7c87bc428f031ea3b24299d19748c3a1ae2237680e7c0cb7432e267f50c800c5f029b014e04a446a5a7b8811e213e4a3159187c06160533a9a1c8f4c07ae44e7bca18533a30e8349cb5c4453d014d80a700dda0a8021cf81b348d9b465ba19710d08068603200317c0dc4342546e71a9587d7a16b0879d11fe0a688cbb453f8150422a0aa26037e237ed196e865c46ed037981cec0745062b2988431541e298eee43ad03eb30ef90b622e65885f0b5623b9016d80facc42f725f0d07468721a101a1e0d9a069b8371c16ce13fb13780faf82dc43ad829a231e8148e0470059ba393d0e50872946ed01bb81bcc0e1b038c839f81c4ca4b6175c8cbb639d230a81856075e075f83bd80ef807fa060f474c854d4434829a31cf40f1c84ec0314239d91bb406ec8e8743be1f9d13ee07e7216c408620588753345a08649053442760926c314516650ac0060e238aa16e81d6e0eba077781de41e7c0f9703ec81fc01fd40feb2394021e878d4ab94493474e82950471c4583816d88e048b5b07eba9fb49f742d7c87ae26878df73c9745af810b0729243774533a29da36d42eb91976c6f4462b818b818bc0ec603b203bf80f000f4e03e901f800fe807f9237a91c000f208586183d0cdde37dc16e03a3c873e46ed01bb0a1e4299d4b7e132c0cfea540114ecf3b616ad0eea8cae46ef422f01d281dbc6eda8dd6843e03a483a98ddb51b9d0eb8077803e61bb6a372214601d4f186e8dc08e9b03b503cbcddb410b08da843a1236da21e83c450e80ddb42c3c87123cb6583d04fee1ea414f22d0423fc8cb646962366a1d581dcc0f8e376d0401448ba299d0a68c6ad4273029e814ec09cf235611ae90822049a076383a790b6c0a2e13e5a2c1e155d1ac48d6c87700e9d3c978200a245d0a68c69902db439d8583887d8388013ca79dd46a9475f03bdc0f9c6eda0bac8cba634d22c1c8d368c5a062d83f6d33fa9c64068f299210d080b874e47132c395d14a88d1d04610463812521cfc14d10bacc68742f003f6d8d16468c027610ec80b0cf2768d00299e14ce8b07157327e1ce41c17598ce88bbe03f6319f414cec67f453b265f85878f2aa1eac299d0a781c83132f0995d0d2c8684034d0361d333519ad79780a675785119b514ec0b0f79b71c830587b96287d710e6914ce8a76029e0161a21b4bc28174e8d9a436721a101a1e0d07034d3d1e8200220aa329452c416b6075a07cb1bb6859d02da88c60875403b84648820b057486cd2366d1b3c8684034301a200d34069e0348c5ad843d014d1145c04ec23210713d45cc2c5a1cdc36a96b721b5a122c8a67465d22e1cddc41001116cbc5b116f0a674537014e827f6975e153201b95280510c28c464625231521d280eac075c8c3f46262310a1178ddb4c60448743b98ddb43b1c1dfe6eda1d36076a376d4619230ea3a9c1d7d185e8c344617476f9bb6877b9bb683ae01de0ddb4299d8be28a1a053b014f014d60a6f2306210f8161e416c8741460a21d09bb68200a245d14ce853442e801438143e1bb6423102318118e0496076d23b6d38d60c9e150f21cf91bb40e27039501cb80a148b4f452f8b9fa2ec117590ad814a80587917a03a74124821d043a2847f810b00a68c5b1051701005122e9bb661bd21184118e0494073f296850ddc05692839043e03a49bb68200a245d0a68856c0a54116d908c20462046381250145d171e16be337712df916822ddc2eb94f9291e221bd218a10e7c8e7e46ed01bb828388ace02f9437682e002d7c1756b377183d3ced8ddb22c3c085843a0447f822a88b403d0b45afc308848b211693258045221cc986d8200224591156044804470249930da842209550a67467d819f814dc053a053d0a990e3741005122e8534465da16388a008b560a54114288ad0846102310231c0930049903c0012501dd485ac02d881dd91d9e8a2f1e8311444091488aa02a0830785584a8b612d0a1cf91cfc8e7f46ed01bb81bbe072a039403a380e482ca45494819b124400628457702bbc2cd474ea2a6420698724249a1b348684068381a6808008d9b436721a181a1e069e06979156108ccab5e0800c361122d040043712371d871686840687811980d2c0d3b06872ad7a2a221d501f4e07c942d6016c41f2cc5320f110bae465db14e50c5c0c5e03b201fa5196c85b1039f292683c8514c11d740fcb42d6016c41fae8f1a460f09fb4e95d149c183c2a13183603c5916b607e46288853fd784c1005122e843e022102218110e0e9b075381d580eb80ebe07638207c125c075842d6016c40eb48e9754a3016200858a7c60e848e8746ed0377c0e7c0732149cc37a829a211780e940ede077783bf80ee885b10767228bd498410b227cc371e1fe4153810540ac645f5910a9a4ac14d189ce8eaa03ab01dc41dcc0f8e03ec01f641f6e0fbf03f003ead183c04ec18578162087dc1e260a68c4d603e484ec00fd20eea03ac03f2c1e6e07e603e403f281d5e077403f4013b0615f10c6122c8534626421178123c091f03a503b781dde0efe060f013b00b1030af6679053442eb232e9896e8c570332019941d8e0eff07d303fa80bb20c1e027601620615e08aa61ff05346255112910a300ea7076f83e5c0fa40c1e027601620615e43be1e1f053443a483adc1d8c0a2e02c443f1845501620877c3b060e9d11114183c44982247a1d700ef007cc88730bae465da18b818bc076403c001e410cb4a49a0e7d0401448bb11f888c0844204430221c09340e9b075f0207c125c0e9745b78a7c80eb4a687889f0401448ba1184118e049803b503bdc081c04940767a2dbc4b42856c183d0941c1daec4654398243051bb40c37071b0393c0e58055624b105d0058bb113c0e48a7170eed445c222d21f38615e3c6e1e5e30af1e0d056c2229217400f108b6f0e95aa2f53a4c1bb2615e2687188fa299d5e3285ca0537014e80a780a7a1af485d7a218510fc533c3ae80ef20feb078d23078887cf246139c9f0e0ba01d2b4376237681c8ca3e2615f0fda0b103baa0b10ec02791e3c9e116d0aaf22170ac78453045a9e798f169e8104009ac1840082e002a6a212c1a101a0f0f620bac8fff02f402f1937fe301e08008a6742eb232e91ffe264842e502abc1b348d9b5af482b190d08068606c381b240db20dba037101a780d800d8f06db8373827f643ea040d2108808420b474583233b817d60c464667a2f190c90863402f4014a84e709d6e27f6e57a080085d6454702a3c563c108440d43ad81ddc0fe703c62ce79d304245909200ea651d13a6007d583cdc0f90f3ce080089164533a17591974882b041502cb90aec8cdb02f489cb9199e8bc661c9030fc0c8c2519124d2c2108010d0e5359b90b845b222dd0b80140e044702ead4ebd0d7279a43cda13438299d153419fd42b3229e84a0cbcc661bc0d9a8667aada05e341728155e2f3b277305b175dd0fff0b920307c7fdc94cc32cd0a343c8c299d147c1e3e4c27a30bc0c30650a8760299e34b69d8614dc053a029e2620865da2b591c76871e471f237681bbe06f103a101cf00e80989627dc887a1d9f087a1d2f0a2e02db25a1829a228b84c724fba6bb10dde56d2249a0a688fff03d2a34183d54162533ec18383ce411a90ee4299d19748a6a051f81480199e86e24a00c3728200224590dc48dc74372a1a101a1e068a068f034381a7408b64a07022dd33e8249a23fe99f1744506840d8d1c8379670bae439501cc020e416a20800891646e32371d0dca8686068781a280d440d0e069d0249911d404854a84a233c114e206a124c88ea0e0489f48242c1745fc941001122c9f8e049321751113c174b1b350400448b2175919748b8602ea26f4417340926469b234dd1a748686068781a281a3406d4068701b440dca429505e330cc81034be6204470233c08b29c2b4242a15f815fc0cdb02fe214044f54114008ec0aba0263084f868381a680dc4432945c33e5b865d2333d7dd83ee11f813e408cfea1001122c8a67468f2347d0d208691434201a181a1e0688068381a680d4206e2034f034bc0d980d9e218605ccd147e1bd02f630a6745c30148037a2ac1a08028917422102218110e0e9b0495024b87a168916429a232e9197685d005170478848a211ff439f239f91cfe874046ed01bb81bbe06f1070b81d081cd40e8e038081c680e48070504b390acc33fa9c64068f2347d0d228684034301a201a0e069a035081aa00dc4069e06ab835bc857e0e9e4224861281d3e84d0081826148199e867602e60f7410cd8c016431d02e1c519289264627823a85d381d4614ce8534465d2a4e10cec0ccf45c30f901148c1bd1053daa4143a84299d0a6889cf04e703a791d3ea9384298ae27a14f86ed9087c0e9b03ad22d6c81fa1e7659bbbced829a231e81456197208008916465d222f8117e0eeb4242a2d6c0d2c9e881a5f0a67465d217440b980ccf4290031a8185c19c608008a6742eb2307c84b08a8e0547815201d54077103e281f601f6e0fbf02ed02ee81f8c9842028882c3c437e3cbc47ff854011b348d9b43672367d0d080686068781a280d340d87036c81b880d8006d6035c01810195e8658612d8299d1974bd74053daf424199e8cee24570cba433c0a8a0ddf4245914ce8cba5ee1907350a32051a051b01d481d4e076e07cd01f4412340660066301f51161e05b20288810b014ce9b6644e7827380f5887b460f503dfd84660baa46cd21b390d080d0f0683834be0e7410010bac85ca2105a341d0d0a8689434201a180d140d1e034b01ac41afe0d9a036f01ad00d7806c4036d01b480910890f45d5a11d8841c0bc661080116515f61856210889d310833076218ce13d208ac0adf84190644133b8caf87ffc10d820023ffc839c86964697234bd0d32868403430343c0d140d6706c381b400db206b2036001b601b6e0690036701b8483d08bab422b0223815be081a538c211d80c88050446231bd2829a22899bafc10010a6885d6422ca114015f6081a60ea83dd9663485141baf83dfd0c880bc6455302ba90bd00bd70cb1040047ff8233c13d489e7463381068c2bcde09bbfc245914ce85d6465d306810bbc0666075d81de80bb00bb7065f019841fec85b2028882c3c4d5825bf19a4106c10d08069a06c3870f0124c8b87200b250d05d5c3ffc0d2c0d9a06d5036d843d48baa4302034d90b940caf432c21a180c708dbb12ee8c9682002245914ce8cba60bb22dd816ee0b7a075b03bb8197e07f64587861104d26851106cd2366d0d9c8d9e434201a181a1e068806838361c0d8006d8069781a444b7e090f4daca941c82f484560447051c440d417591ffe0aeb4a0905748533b057914ec0a6b0537814440f0207fe03b282c3c82c0848404838120833fa8d1e468fa1a100d0c3d1d434f02e1cbe5cf7104b7e72ba0bac8cba60a6a18b018b4076203bf017640bb807fe4c38a2c3c0b64068411a12341c4b7ecd220800891660a2a22f8117e3d0d048722c3d9d541001122c85d6465d303d910fc087f022082018080c07654dab82c3c824c0baa46cd21b390d080d0f06c381b400dc40dbf02c021609821685f8067702f19195c85e9195f0a6742eb23ffc0b9405cc2085a1b891b8c86840343034780d720d7f06cd036bc0d7806c4036d01169175689cf04e702e1830b28baf062302aec2c0c32e9199ea8cb45c30366d0d0c06ba036002bad0ae88c2e154f0baa46cd21a11276432e91a3c8691434201a200dc40d9e3d093de9207982c3de85c1001122c8a67429a22d58296614b642d902c3c795a3f8e0d36214508006401642e482e680b9840c1049321a691a6e86840687834780d24069606870941c33fa9a6e44e70291c12fc07b9606281165111c081a42370121508ec07c45f91a1320661ac9aa08ac1c2b430b0713e00bc100114ce84482057a341d1a1c86840687834781a7606b906bf8371c33fa84594a08a5fd50a70af0e08008a67429a22eb980b440861283867f508b29a6e429b014e0139c0450057d8291c12fc07b9440d21194127c8d3b434f234fd0d080686034401a501abe0d67069701b0813b404854575a23dd0c2c0505524c1005d0988f7b608008a6742eb232e91a3c8d1f434201a180d1806d0037101a780d7406c006db83738199e8a46049f2119009000465040d25fd480d40bc6461709d4c2bb414d10bac8baf055d031bc109ea7b502628131834dc87b943e22fc8d148e097e02973d3682002299d0bac8cba4320101011a3c8d1f434201a180d180dba037101a780d7406c00647a333d17ec05fa0523024f909000465040d25fd4427c100108028a67429a2941c33fa84594d37214e0139c0450057d8291c12fc07b9440d2105008ca093e469da1a791a7e8684034301a200d340dba069701b083fae8c8f4242a2bad0a9805f4047381858802e8dda03760a2dd1a9c39d91a2c100114cebe8d42ea211201b348d9b46cf271910d0806860344014e01a0e069e0348824f908b28465349f0a6745bf82e18170e05d11fc9219d87fe4be9c43420347833fa89ce03dca4fb9795cccba4cc0fabe122cbfd70493211487f768d074342a1a250d0806860345034780d480da606d5036d80d8806d212838116518dc3eaf4573022380ae20c3f025e245e8533a17590d348d36469ba1a100d0c0d0f068f0353c0d680dd6035801b444a0e19fd44ed069b90a6c09ce033ca1ee5187e0bc645e78fc8d0a0aa718131d04004533a175908a40a5b1fcc234791a3e86904348a1a100d0c0d0f034401a681aee0d87036801b887a3a9c1a1a12a345c1b3c04800475020690c440c3f03dca2f19179e1bfb5f9189eb8d374299d4a0e19fd4d37227387e361ee608008a67465d23ffdfc24100114ce8cba47ff8fa107dd83e881f46afb847edc0ccf493ea1b891b8c8dc7422901a100d0c0d0f068f01b100db40d0e0cfea11657d5e89ce044702b7c188c881a455d0580848b2299d0bacbf504683a1a151a1c8689434201a181a1e068a068f036680d440dd6069b81b484a0e19fd44932f74134dc853604e7023a80cf287b9461f8a41df91c1001122c8a6742eb2fc090d080d16068f01a581b4c0daa1283867f555d41a6e429b027380f72bf1b0493234d91a6e8686068781ad01bac06d1033ca30fc178c8bcf1f91afcb0103488cf04471c1c8228011d84e3084594242a13c409e00ae602b885f0829a21f11144c052e02640cc3465303286133d040042528114808b28444044702b7c10349c07423a0343c2a128d6a06a3a1a200d8a3eaf42c0230f8109c0a0e03e221320795c329847c10400448b2299d0bac869a035081b400dc4092642290296c36aa3d1d5a12a206936e60c3f044702f1908b28aa604bb976b8533a32e9170e0a3f0de8a34ed0d3c8684034301b881b36af7e122c8a67465d2fa207d1abe9c4342034780d2c06b10cfea14d80a703ec84342a34390d0c0d0f0362034dc1b8e09264667a114819dcfabe0800891642eb232e97d5a127d4493233b81a6c8d3743430343c1a5406c403688fabd08a0081a44678121511ee8c8e028102f1912ee279e08b28adf0b050400465d2114808b2888e056f8206908e8150943512351d0d0c068806e301b14199e8cee0b05091642eb232e90d3406a106bb8361c0dc409264667a114819dc1b550583217e855dc17511b348684068381a69f204245919748b9a02e6127982002245914ce85d6465d21978170c05201f2da1a100d2c0d3b0358836687c6a9bd102ea22e68124c8d36469ba1a181a1e0d1a06dd83438191e864945fb017e87cc4081a4228011d8427c32e9119e088e0242a70ad0a040cdb13d50400465d2341c0d343e4042330112037a2869e469f234fd0d0c0d0f03440347c1b360d660361011650ba88afb022807f5d15d6881a420d0336c4f741001122c8a67449322e68384085d444470719110348536381309164533a17591a3c0d3b035201ac40d720d7f06cd036a84a0e19fd42ea2aba834dc853604e702e680f729bd10493234d91a6e8686068781ad00da80d0e03688f850178c8c2e382f040042eb232e90be80baf1f002336c7c0e88cf0447027b908b2841a281f0400440d225ec13dca7fc424001318507410010a688bae4e15a223810348aa7021002ae815ce9016057d017f1098804c603e222898133c8e0646ed01cc00e84326a179d09164533a32e97b8a8b0f0483012044b7e8d074342a34390d0806860687834ec1b3406a2069b8371c7ba00ccf45c301751173417cc124d09164533a17300ba88b8704932114939cc10016748882a020b057692dfa2c3d9bbc100114ce85d643a601da01e5c079e03d081e980808080e05db02eec0f529846028882c3c437e3d211eb52245919748fff0a80236691b3686ce434201a181a1e0694034d035dc1b0e06d906dd01b881a4c06ba0360036dc0dac0aa7030201961195ebd8b43210333d0c640b86066d86df00aec890e42242215865d22aec7ae83d7e43190333d19dc0cef06430f524160c890e422908f7865d218e10cbc0b86066d83378192ca6744dbe028184874299d197488ae04578273841280b06499901730545015da14ce8cba47ff81221395c950044e7036691b3686ce434201a181a1e069a06bb8361c0db206e2069301ae80d800db7036b02a9c0c0806584657a82507a880abb1ea486df119b618e2122c846603190249940de61a2122c8cba52b30190824fa09264667a1120abfc17591974864206438333d0c602f1a0ba00aaa063f013f90e2087114389238990ddc0ddf0378837980e320e47073b8396c1cd607290baaa5e3c5e5816726c2c1a5a0baca77d19750d2f7a030916434d09980bb44299d1ffe0f1e42888ffb85d72182818362f3a19748bab492b0baa87ff83c790b643fee0f0285b21d9d21f60e203cee865d219c019be2b9e1becaa1a46ed01cc149ccec8c45b42d6d774432e9161e3377183d086fc79da0baa45d5a9f08195e8cef24fb190b480b18a082c304cb04d0e3ce310fb0540108008d9b4367250d03906068606878d7a41a4c0d2f61c90a67453b1cae83008f3409d8468104e700576441708d799bbbca086bd21af90d080d0f03673cb890e2015950ab2eec20da0ae630da305d6535a8cddc4d840bab45d5283c50d080d7a4d7721bd4a3105d6454d02b1d155e0558122b02f190bd29c8666ee3c6a792d040042eb22a3c0fb0f2de0b0ae99a0b0c4ebe161e307a116d06314ebb0586721d0faa42d90788878d216c87f741858e8b43a5d0b641d9a341815e6122c8d1e4348a1a100d10069a06cf02ead45442eaa789810020800bc68122d1c73721d09164cfea71901a3c8bab5add8baa82db28bd9e3c0f22479203c8a47f51cae85b7a8bd87d31cae868f21a450d08068806cf23559e413c8887dfbc708e5721fa178b407fe5857891b078fc10010a688d060803a3a1d1bbe0dde1e3aa103077f23cde0bac8bbe1dd487e682eb2f1c50bc03bf90fd13c6f5d7f0fab9dfc874ac1e2cb6da0e201b59834b24a54697cc1e8281c08b6445ba22381034889e049321a696bd2868406cd04b3c5d5c1140cf9c299d19fc2504094b8eeac78a487a602b6215d82002f0c87880bc4107b32f128116caafc116f0d1e4348a1a100d10069a06cf02ead17549422122d09a6784f276b1dd8294250acca682434821a450d080d0f0344036e81b7e0d9e1e178baa82eb21770175eef8614ce85d6465d22f1973400bdb0655aeec432c41001122c85d64f3a21764782e08b6445ba2238281c081a421202278158e89264c2d273782002299d1a3c8d1f434821a450d080686068781a200d340d87069301a941b7e0d9e11a122ead0a22051004bd0eff41034976f45c38941846d42459170e0926444f2715829a233e8150c0d060803a9410252e07424743a37681bbe0de70703037780e6427681dd581759779885dc05dd82ebc77c21d2b66370a6742eb232e90c04250942b2adfa41a3e86904348a17e80d0c0d0f0344036dc1b7e0d9e0655a32bd1756866e41b104014533a1759175c9d2b195aa91b01e3e0f0605e32eec14ed60bcf0210094250acc8bce443da1a4117b6083b0687826791b7e0997032c22878787433bca09c10010bac881a45e329dad357c1b413c881b460a6885d6465d23ffc0bbc0bbf030881848184e0614075f03bdc1e8c07ce07dd01fc01fde87f902ec02edc75dc3b06078da145876a22be902002ee0077128d1e43420341ddc0c22d94dc809165330210011a6e8d0f068709a3c40d4100114ce842002010edd919fc18ba43482343c0ab24ee64a0812971db281ec531768684034d0361c76d08d1f43430355c7676946714cf0916445baec2c9694ed750d348684068f03668116c88b75d940bab848b214d14dc809264252874ad087206ec53dba376812cc05264a350400448b2299d0a6885401d8d8ecd11a3c86904348a1a101a1e0688034d0361c1b3c268f040d2ece919fc0bab45c39c3d8e1e891687fb24ee5183c0ab603f622dad509c299d116c88b75d9221a690d080d7a06cd0ec8919fc0bab5347810011034842402b88ac7820029b2cd27c10011ffe0d7a06d50301c0acca682441f0a6747ff8341d1a1c9e4643420343c19fc0d1e06bd036681b540d37045b222dd180e9a62080088b6445ba2278088c206a0a688fff02730ec0109d83fbe09d81e960a6884ec75f5040042eb22a38151e9cce0a688fff03d203e7c0fbc07f20274013a81ede87b2536d8c1e952443ffc11fe3a9907fd01d841df607a403d283e7c0fa007de07df01fc81fcc0fef03fc0e9681ff6a82b4533a14d1175c8a2e1d5ca18041834060905e721cc10e648dda06ef81cf81d0e27611cd30299d1ffe39a007ed22d9c757c07be463d032d9193c0f87428736078533a287c43ec27df1d33a6799d5bac6a93b0c299d1ffe3aa4429e0287c0f7c8fff1d5283f6955ba393b1caf2e6811a1e0d0e036401b5872e0bc6616ceea6e14ce8fff1ae283f6916ce3a9b03df29f8514f49f7638d62ec8543d14a81d320ea30751e3a911d44a1f700fc0e9820c2207f974c1051807cd81f49d2ac1e641e8e07a874ab282b5d4223cbc0f440f4e7423053445d7232ed74b43a741d3022f2c0c5c0c5e03b201e001ffc8d06060f028b85d90196a0a688bae465da179018540c2b075f81df01fee8d06060f018a148e039da0d08069a037126b0879f81f301fbe07f474233a55428c03e380f9807ce0455282b8533a33f80a22393d1afeb9a58200a2eb9742284b404b7025bc09700798079b03cfc0f400f4602c70299d0a68ba32467d033f814dc053c053d04fed5e1427dd1b01a1ea90dc48f3b4795218040d080b67028a01a5849d09f1a0a68ba2043008e4f40f548a2e04cf234181c0c870546ed01bc40e8407401d110bc6479dc32ed16ce43ae734039a503d52d83914ce8a1a050f814381e549720063d09dc5183c07404a0e899e848b232e9736485ba05bb816f016f4075c03bc01e780fb007da07ef09a4d1b348d9b4367236790d080686068781a201a0e06c903680363c1b6e0d2f035f01a44736a39bd13612100114ce8534430089dac0fec8a2e06830e7241facb4a505b38478848a2128e145ea47fd0e7c8e7e473fa1d011bb406ee06ef81bc40e0c0e1703a103a380e48070502b60d6d55b9a07b644e7022dd116c888e4cf7040145d72b8a869deaf3b07c32c7c1082824fc44cb0265c179e400e6fb4a76b0533a17596dfca6e252852287dcae4299d0a780a7a36b30a675c9ca3ae80ef20f3e07cb81f641f6c07f01415ae6546c5a853c6c150a6742eb232e90a22279a49b9040042eb2e4ec72bc856642b2a343c0ab40ab6068701b453574299d0a6885d647ff81804727a0fee4683028b87292395b5afead7c0247e390b0535829bc0a1c390e46cd2366d0d9c868403430343c1b7406e203600363c1b9c06d61cb801700153436640563a17d8603ce5b815342b1e080085d647ff815840bec0ab60603a20690bd204680243216782cb42ead175485c102e1275d869b81b39378c17a13974299d0a688a2e1ca48bc641fae8b6719bb854010d9c8d0f06978e529143e0f7b463d0bb2032e49f7dc9f4299d0a780a7a09fdabc284fba06e247eba1a1016ce0696127427d18533a1445c77c35e955b61afa080085d65c97a2a38151e07c507db82b1d1af4b5b90d7d0401448ba299d0a68b8b74230823180ed40edf077b8e42114340a76029e029ac14de0a1f028883b690f048d060b930d8b57226354d44bf09f1916cee4260bac923f135a82a686bf8941a17568baa42e635fa86872403937dcbc643bb4d7140eecb60f4533a14d10c0238ef03c12341816ce38f7453d087d8145c34dc4a8029f7dc5cce3190d08069606bd0366866ee090f5c7604888533a33f849ce9dae0800853442b609ad44ed6078245170e360103484760477010981db687764563a327816ce054c065ba9ba4c10c100114ce85d6420c820b8119e0ac7476d217d8178c950042f4014e85e1427a803bb23b5d16cee2e20a6886d0037109dac27f60782596803418145c077645b38d2594fc60eda44bf27c6848b2299d0a688cba5b73214640a340a36051b83a9c1e5c07c607cd02468123606601c07a33e819fc053c053d01f51183c0a2e1c230e23c449e8d074342034780d4806b106bd036d84e0e056653a6250581536097b2f0b05d65c3b2341d0d1286840345034780d4806b106bd036d80da4270713a62e1ec158e85f605e3217a417ac13d20bac85ea06358505812f613d20ad8040042eb222a870763855040d215384e0e888e0563a1a10116e85f6034a0356c0da00d1f434822f190d0c0d0f02f401b001a5e0aea4487a15f015ee0aaf04df823dd6e6e1ed20baca7005c0901a10158e8d5b06b381b400bd40bc6533b82fb817d43725026f07b49c1aa341d0d080d1e06bd03668116c85c0054d02e990afc2b1e0d7c8d7e468781a200d20069836b305c0054d0893d0bacb81f0563a35e91af68d7e434201a180d1006c606c7836dc0d300488532b811a4163426e242f48636820022abc0ab2081a4234012210d2c8d2e434201a180d8c0d8f058d0b2a820021090084c540a14ce853442eb23ffc6fa48a1a053b0287c0a1c051107bb23dfd0fa88d06060f0df891b348d9b436721a100d0c0d0f036301b401b1e06be036b09b096fda85c0054d02b1d0bec35f2180f349b18f82d49518f4df720800b7da42b321b41153e06841341081a82b609418693631f0463d0d5c96e4a09966ba9040042eb215990aca8a9f054f02069156e2f1a14ce853442eb215b06dfc08aa0db322738139e07b443d62dd746f5c8ca7068303078145c37255ba5027f84d840bab45d52ded46eea86984344035f843da9aea1a0e8684068f035e80acc856542b8a11583ea29dac41ae0bab5b77014d16ef4090f42442239c08c837821bbfa9da10e6087314733237680ddc06f1070f81c501c3c378907bfa14b809900a174320032bd1b7e86e0468781a200d200d7e1b808566829a227f84bba09de07bb2291c12fc27da0a688a26028a36f09bbda1320641a10076ebf37751eff05d6434c21a201afc21ed655304004200a14d1121e848852ee811d808c80f76440d2291c12fc04140fd3a37680dd80e1b0413a2778099209f65274899e82640c835954410010da086d2434201a281a3c069606bd036680d12090f45d5a2ea96e020ac74213015f81034888e08b3053447ff81f511a0c0a2e1b92adcdd0d08069606d50dc795c54068543e521a186e4686b405e7899dc603c17591a9c0d670368099dc178c8bcf054d8dc8c0f94ae2a447781a610a08868804c7235f8156c2b1e1efe84c863e10bae45b389144179c86243a5f040042eb22eb91ffe0d1e034b035e81b340daa0487a122117568baa5b8082b1d084c0b3e02fb020690f948c07420a0233c48a20bcf07bb22f3949309df93c77040042a7015c49d9410011534250646cd21b390d080d0f0683834bc0d7c090f424422b1d08d088421efea5dd1eed05d64683a1a250d08068a06bd01b483caa99ea0a68b6cf467d03418200e8e8746ef837786db436d8475f03ee9b684299d0a22db5649ce36d219da83f1c0ecc219166370e9b03cd086452364299d6bfc362b1b6421ea519fc08aa48d90a6742eb232e96d3a861206130309c1fec8cfe0288887d86d702233434c21a201afcd8560800b469034a01a681b0e36a71b55a343c1a5e06be0563a15644d168f16122c86c1036708f94573c1001122c856102a701605103488a70423824994e4e243e14ce85d65b182d9151434053c0535829bc0a1c0511199ba3f1c0ecc331b535609ad42a008d9a46cda1b390d080686068781a681b7406e20360037380d7c06d61b3c22a680b800ac742ac02abc6cc82f1a175c8fff1a25abc6412fc247418d50d9686cc80c0742fa01560179c8ac7463f030dc0a980be75237a376839a41759175e05e802f4817a82772864a0573a19c415eed0960800891642eb22eb919748cbb45c382e18124c9c090667a20690cec054e033622b1d18740558124c02f19179e2f3a399021f6127389dac1f8e0766029a2cc6d51a4346d4a8021b394fbe0d0f07bf234bc0a280a4704bf0122108c8adce6c2e8a67429e054014d6a9b0a14ce85d6465d218046c443610474d83af86c381d9a14ce85d6465d21e681f740fc7467f0144443ec279a1afea4db9b05360793960d2f82b2a15990800854e02ac881a9b04b2b39b05087d84466a6795adc8d2f9b040a67923a27688537360390fb099e50d0806d04ff30a67467d819f80a740a7a6b810ca76baf35f06bf30ac75aef8d9a85cd14198e418d7600910923f05d5a11a0164c9c8a0bd235d90b2906964697a1a101a1e06e2036704fed1aac1a691a7486840345036680dca13fb17550a67450f814383dd41a100bec06c605e3217a44e428aaf48ad1c9114cf058e04550d71d415c14d1148e097e1987211c809fc8e1f4388a37681bbe0706070b0134945dc17590bb0c42e5e14cb421976872a03a1060a0336432e9199e975e037121a1133cc2e1c1734616e0d080d0f034d01b89571417591974b59a42f0017840cc8066503b103b1c0efc0eff07a783e980fc205dc078fa1fa1161c359b12362d2941fb685ca055782ea924224ee66966100208008a675a6e2286814ec0a6b05378d6050a300ea6076f03cbc1f1c07cc03e701f250f108f5a45870287c4d6a33771a96210c0085c206a14ceb572425a03a680ed20798079b03cfc1e8c079c4783a3c99143e348f0587352e8533a10b00b08354d079b83eac1e2c8eea075781f200fcc0fca03ba03d790fac0758050f814384d6a0f7a43e125c9018f431f044cb0265c6aac350e6103347003f2254011b348684036301b240b1824745d9909165aa4a2478123eccf26a8e0f0f66470a67450f814386a78874903b503b7c1dcc0778077b8d4b876bcd4a86a50353442a301e680f8c0fba1a9707ae9a92a3a6c1d4e0756075f03a794d6a337702002d0f82eb424590920a3a20f60a6934d380d9e8200224591974b4fa060f0d40048dc8a37079701eb11efeb1f04a0b2131009900996068f21ed10d080d0706ad8cc394a5226ee08028bae45b38327848a20cb64947094c4179c8e7e4413a1bb847c827fa2331040042eb22a38151e07c510f88ac79a7b21f141f6e34a53cff349b1a792d2945e321fb24d6a33771a52b4e98200217591034a70e455b02fac9dcc10010bacaf190a8023d7d1e74d0f6080085d6465d22ef8177e0cce075db4b182002245969a088be045f82478123e077a076721dd1121c8b0e67550916465d2d30d16ec0b77075b01e311f9487b045d3a2c381b3cb39e34e1040042eb232e969608bbe05df81848184c0c27066703aec0fcc8f1b43d8a2c3868d88430021709ab040d424590a68b4a2424801d241d340ea60757a2c38671c0a2e51d10534460f028b9586c299d692c8f2e03d621f21161c337066c50534460f028b8561a2f190f953490691d057645c382e18124cb3a0199f058467150b0e6715348a478323cdd68de1e4a690e0f164587332482002175968fe8a8e054783ead161c21ff158f05345a3883b5c0f5c0f5a07af23c981d3c0b0e196803d7d183c0a2e1586a46c82c2346e8b922b0d858707100a0b422a99cac87d80800b45e434201a5843d4890f469b21a180d88345f040d28f15352c1539370410010d28069a06c38d1501034854e044b09a2d4dc2918a122c855902c0a2bfd09500926444b82e1c4d482eae08008a6742eb29ad4676a0f675a11229d80a780a6b05378287c4d58150046cd2366d0d9ca6c2434201a181a1e06e206ab836dc1b9c342c45d7830bc17ac13b959fa04d682eb22f1918de0beb05f50d095170c9ed619748ccf42e624f182002299d0bacb3f24537014e814f413fb53ee85d780dc48dc646e3a1b910d080686068781a200d2c06a406ab035e84cf286ae03550243d67f40bc642ac02fb817d40ac742a709d31103484be044b8211c134e84e009a1040042eb22ebc185e13b953d421564112c206a122c85d6465d287d865a0150046cd2366d0d9ca6c2434201a181a1e0694034d0361c1b7406e20375034980d800db706e7034bc0d7c04884487a871867868baf054d830bc2772a3c542ac8225808ca245b19d7215d9124c8af705c30253811d40ccf4325067982002175919748bc646378156017d40ac742a7020694e7a084713da8489c5834299d19fc051113b5878fc4404887643cc2f1a15360c2f15d50c67031927b2834b234bd0d080d0f037101b394654100110349b7c0211090e867701298583410011ddc079e03ec09a4d1f948d9a4218010b8ba5ccdb966e0338c19c70ce290f1884311f950eaf42188e968767210c43ba4100167020f1b078f83c180f120f164bb88216d9bc4cdfd08623eae080084310bb8821681e6e07e803f3020691a0e8d0e43420343c1b340d3706e3a6b883e4210c4787c245914ceb361424901d480edc0f2e03ea21eb11e1e9cc802888273cdb34299d6648b338199e8cd603990335359a60144598dc299d0ef4077e03c0accbc3ba473203880334c199d891b0116e84491ebd0fb707df83ead42ba3f1a0dbc8dbf4370a1a101a1e068a034d01b380d323320499bb32283ec331583bf31888533a91b0139e3d7a1d76ccd614ce8a1f3c6509164533a12440ec407654757a33f90aec32ed0dd88dde46ed0377c0e8c0e870336214d10a4a52661d9c078c60ff0a67598f0baa8533a2ead4d260cfe03c09cc8995a87ea82eb232bd195ca34202f48638877701e781fbc0fe703fb29a4d43a43f2a47c4100608028bae465da17400e848e864743a1d110e8a8dda03770377c0de20de606f3837a81bde06fe0381038181c6c0e4607278395c0e720e76073d01c300e28073a06ef01c380e4c07320384037ec133c93ee041d821ed085232c802688c00c659e320f42842285d0984300b027c82f390ca40bfb058d816e40c50862a459b2339c15de187a55babcae122e8534429f029fc14be0a5e195c893785d7217400980097e05e7213b8142c865205fd82c6c0b720628461d830e80aac6962655a84c21805815b195941e040f229cc848d905d0044d81291171c061e65550bae44c3a2f1d86242c5d3b3479545e34299d0a688f0f42d90144436cc89cf04e701eb10f68852e19350ca18133cb298193007c889f7210d80dd88ddb53dca40591bb406ee02c4815a80ad005690312039d81cdc0600431421948d3541005122e853445d7232ed1c0c870446ed0377c0dec0e17071381cc00e34073c05e7218900c50ae9c4272a30e8135e066c42a2a194012ae0a17442b8454865da1300186e312e463d826790cd8870443128377d561cc91518be325104cf212e412fc0f76427a21ac50d648684034301b401b7c276b0cb10bae42e8038190e088dda06ef81cc00e48073c05e7240790c48aab6175cb22946ed01bb01c2e073005e7218905d388401465da5fe0104e883b041d026791c0e870443770377c0e20073c0314230e8135e066c427f019410efc1005197685d006f3838181c8c0e7603a3026791076097e043da10a00852320f46ef8383c1c3419ef027121395135c0625062b219b128da2c5e0e1c0e2a321304014533a14d10e848e864743a37680ddc0ddf070301c501bbc070e04cf24fb83a56083b03e423c3d104e85b00288810a436cc89cf04e701eb10f68897e51690401429a22eb9194e30af18d58c75560d48742474323a1d1bb406ee06ef838181cec073e038a01ce81bbc070e03990267910762f1d0413a13b9865c24590bac8cba58dc8c00460e8306358bda2f3c16ee05bc03cf01f601fbc0fe71349a6ed81b3486ce47e521a101a1e06c9036801af8178caf3b18608fd6848b232e92e90a52805ab02d9c62f68b7702de02de81fce066207e52bcdc7eb4c69d1d0e8ddf06ef219185d72c00460c68bc718cfa1300133ca4701c0d2470029a22eb91c0c0e76039f026790cb4a19145f3032681bb68dde4314231590ddc0ddf022e01c300e740e0f0313213457c041001122c88be045f81de81d9c8486434b234bd0d080d0f037101b39465c1001122cb14c445f022fc08c0077a03bf03b39090c86964697234bd0d080686068781b880d6406ce09fd82ea91756b1630ddb3150865d21d091d0e974846ed0377c16ce0e06039f01cc81dd6899e45cb012e45e3a0ccf43b6219c00cdc13da6002306345e78c4b9861c10010bacb0e218008c18d179e312e0ddb0c4391bb407301784ac4dd151c0a8f075503edc1f7e07894563a4cb10f8cc3fc51d0310e46ed01cc05e12b10b078d83c1989241300186e099e4703a1c110ddc0ddf073501c900e78a52214ce878444e78c474622c0f1745b3a9018533a33ec0cfc0a6e029d014f054c899160a689e46173e8a920116c87854227014b90f0c3818133c84c0618704004533a17591ffe246c429e029e82658a25405df82edc61e2895a08008a6742eb23ffc0bc2076202ee03c7d0fd0a46c429e029e844aca2540603a36a91b5686d646d721a100d0c0d0f034401a681a4c0690034c091404712206a0802853445d721d091d0c8e875294037680ddc0ddf06f3838181cec073e038a01ce80e1c073204cf2bc7409dc083b043da10a4142c85084327032680a5c0bce45f314a998078c2bd8574100516ce1826464f04a380e7c874046ed01bc41c360e27038282679107604c20413a13b80852285a16dea84e080089165852a22f8117e0ed6476721219268c505a14ce85d647ff8c1fd613885e103b10177050761fa214cea8e81843291b114f40a6742eb232e94ffc8612030a01ec5282c8449068fa1a410d0c0d0f06ab81af81356853a489907e61784a3d79265824510a0b2b9f43f243c6c1e3e0784474b050591a3c8691434201a200d3406e24f770b561509819710e7c8dda039806ed85e1285b102d6290397eba2d585426128e0787a16c427dc1f22376c306046ed30368200a245d0a688bae465da1bb00df80e1b071381cc00e6c219105e7219384ee28e7e43a021bb80de20deb06ff03a380e0a099e441d8209d10ac042903002888d142c8c47029f029fc14bc04ee427c019b15252093744bf02e38a3441005175c8cbb4381038181c8c0e76039f01d18133c865a441d8193819340bce433621cc50e648e664733a1bb81bbe06f106f301c300e28073a06fd0383c1c3c06f210c88209d08522fa744bf09df009a23003600d040042eb22a3c0fb04ebe122e8534427c011c449c614220ba00b170313062a829a214b8ebd410050a688cbb463d018e818ee066c464d0297c43be8dda06f381c081c0c0718039f02679196e9bb6041d82dbc130eafe30413a21ed202ca7b9445d8931909b0151608028bae442b010a4142e87144715a1bb80de20731039c05e4c826c1001122c8a67429a232e919768492028c81468146c0a3703a901db81e5c07c503e88bea918be0c7a031d03dd90cd88c9a052f8877d1bb40e06039f02679196e84b905b382dbc0f948f0f450f89c3d5e7c88cf0358a1ac90d0806860683834b8a0046ed80f90af585f3d0917429a213b8130e8508461d0293814bc181c19d70bae465dabe18133c8e064703a1c110e0a8dda03770377c0de206ec0398039a80e48073c03a008644179c865a464d019b10c34a522080284b9041d8bdf509802f7f0f59052e09c50a6744e798148200a299d0a688bae465da2f390e60873147332399d48a20dda037701bc41bcc07ca4381039d80e7c0714039d038780de42f19432d2209d14f40c9a0214819b15eb204ee04c3a14211874052e2953097e302b04014533a19384ee2873e43a0237680de206ec070d8389c0e6c070504cf220ec104e8856021481801142c8c3e0312013b90f68897e04e72642862f831e809e83dda0bac855a02b2a2fac2d0417590b0a0aaf1349a36690d080d870364836e815fea6830b41061a0b91040050fb088c0121e84885774223b80d34881a4342010641b340ac7459f0baa85d7231e8098414c80cb505d642e502abc17548d9a436721a101a1e06c6036481af82772858c1388a2fac2b2cbbd0533c299d1e6e0fab078b23abc0f9007e803f303f280ee804b01708a2d5816ce07e45760a17280b0826b502160bb9914dc053a029e029e827f6975e037121b950d08068a034b034e8121eaae109110bae556e82ea95c540d9a43e121a100d8c06c902c60bb304322886703762376d1bb406ee039f038e81cdc2ec7055f02f390c9c27714bc9860085d72265c179caec75238073e82eb22f3c18ee0bc6432d219010d84ba790dd88ddb46ed01bb81bce0e060723039d80e8c070c02c20bacd5cca96fe0802932c156e8b9f45c5407c25751ab99c5c260f5e47b5ab8810990042804cf220ec43dc9ee40c54a76648180185940f4b9a40b0cba660a6884c8029709c69748296fd1a0e8d0e43420343c1b340d3706e3aad88533a14d126582add171501f095cec0f5e44e7879185cfa2a48045b23dad089c10304264014b843c439da1a3c8691434201a200d3406e206cf26f08200a2eb9203c873c46ef81c105c6a099e42150265c47c80bce461ba28c858389a1d72e4299d139eb97a1a0e8d0e43420343c1b340d3706e3a6b0820024cb17274100114ce842c09960ab745c260f6b571501f0909902e3f172583d79139e08b7445b2791957e4b8d4133c8e064703a1c111bb406ee06ef8385c1d1c0724039e2e2082002100514ce844e0214022d9104e8a76020a087d8a004100108028a6744bf020ec1ef48827450f8108043ec27d209110a674287023bc487c2eb95c38a950431201384179c84c0133d0534465dab8605b940bae431421395186e646a0a688cbb429f014c45582649a14ce89ce49c90a6749470a2f5297811ec50c882c1c0e7c8e7e473fa1d011bb406ee06ef81bc40df80706070b8386c1c4e072a0747837ac0e140710071701ca01cd40e8e038d01c900de8070516f181f9108582de70a0b03d795af6adcd04e70f6b868f29a1d0d0817ac5b5d0b5b16e009a1c14ce8534421604cb049c808b7445b23dad089c2dcd026883d7952a0ad2c0447814a40a5c2afa428707c2829a232ed5b92abeb5583040145d7218a12ea21c4905e72209d0994083b133d0a67429a229e814ec09cf04e70ab741ebc8f6b42160243d11ce08ef03e1213200a5c190b44bf099e8533a14d148a211ff545b0a820295e073e473f239fd0e808dda03770377c0de206f603830385c1c360e27071f81ca80e840e8f06f5837f80e200e2e071b81c880e500e6a074701c680e4806f403828b4fd134c042c150103cdc1f560f1656bda27381ed6ad2e1491a18a10a82ab0608028a67429a2b5910a3c0a6f05350b549576e0a7f1491813481ed6a8bb1272221ed1a3c8420021501a102f94899e451fad538200a299d0a68ad4016a9214a414fe2923026903dad517624e4443daa99108540a1f04cf225f87bd41005122e8534465da1515557e8c4f15608a82c09a4087b44db22158085204a00bbc02269525219b25a6014d214ce853442160a8081e6e0fab07af23c59139e2d2407b5ab4b05a5c06285560a15040a7caa263b44857851ef0a67428f028f855820f7a4314277643bc47842122c89174533a14d149c88d1e468fa1a450d080686034401a680dc4069e06ab835bc5a00851e0537829a80a440a3e02908ab401ef4abbd4493231e816fe04a51554a75b0126e8a7f044d811c42524299d0a688cba465dab36114d60a1f028701208120e0f7a43e1231e859ce2cda42a08b2915252066c4453019d82ed08ccf42e20223c49f4245d0a688cbb429f0297c14bc066c449baab5543868616025c8112426b414d154ae151614ce8cba453daaedd276cb07d0b5805b015f48b28d542607ee4533a14d110ee1d2b4435010e40dd88ddb46ef21bc9139e09ce06ed01bb81bbe0de607b3a1ee51bd40df6037f01c580e30072107230393c1cec0e7a03a3037e80e400e87073389ee522a02ca455fb030ec33988ad7029f2c2c82e80b1782b60a84c0fdcac51164da399d1bcc06f23a5705d00216021dc3a56886a021c81bb11bb68dde4378237680ddc0ddf0378837d81c3e0718072301ce41cec0714039d037e81d0e0e1e08a80b15c1efc84ee15e08299d1ece84490a0b2347d0d0c069e06ab81b001b6e0dce16308b1a80f888a1b0b99a2e182ddc093e560d0bae465da23ec0a148508432881948099017420cd90a67429a214a454c88a1b03e2223ec14bc048a446f27b7829a22eb908e019fb4245214f961d42eb90a3c08770e95a1bb11bbc86f04379237681bbe06f106f3037d81c3e0e46039c837e81c3c0e6708a80b0c508e0048a447d8277813ec84fc44bf013080c7c0bce430f24c68533a17401efc8a3e15e08f67829a22eb9197685454ce9818a10c4a0624033622f391556677210be085b10350f3715f4824590a688cba465da21dc3a56886a021c81bb11bbc8dda06ef837a80dfc0e4606fd03a1c22a02bea02b60af75170c0b8715e103d7911362bc0468f21a100d3406e204932333d094a067613dba19b111bc0a4f3a730534465da9df008e019fb4336214f80a6424e253dba15e090942938c13c15b15f44aefc803c299d0ba008770e95a1bb1139e0dda07af239195e0c333d0b98175210ee1d2b550981bb10fd48dda07230af081ebcabc04224834791a3e8691434201a180d10069a037101a780d4a0d570360037381b3c14570ba90419127d05d0058ba7b9821614168e95a4618743c34790d2286840344081bc1b3c175214ce8534465da33680cfc066c42b602e1856de851e0535029180a40052207bd23d790a28097e15bf22d585738a4ae0238074ad322ca7b94627a47c878b27691561605b205af82d6c0fc88c7a12288a2d8517a983c4a578a8200e7c8e7e473fa37680ddc0ddf03830386c0e200e37039403a380e34072414938aaf955cc245917568d9a46cf21a100d10069a0348824992faa889e116d0bae525f091d048e291fa0a68ab0c559fa23fc0a2c2b654e3f044a301f0c2e031a06718643a1b0829a2175955f607ea45ad02d78435c140e4224034791a3e8691434201a180d10069a036801b880d3c06a506ab81b001b9c0d9e049f250340ba8846405e32515c0be8183d07af23dad337c8a4704bf08839235c14d10ba00f1655980503938808b560ed2216c816be0b5b051701f91517aa4514ce3053442eb232e9561621bf0f1782ead4d580d9a46cda1b393906068403430343c0d340d26035d01b001b9c0d2f024428718121eaae1023283de90fc88514158681fa936f8940d066d8914c5e342d9d583cac18cfec14d116ac1da4451704a390c8c24591a3c8691553221a100d10069a06cf0249909521752088c693e16aca87e080089164533a29ed2ebc0d6b46b721a101a1e069a069782499094c089e0242a20b840d417591ffe060545d7860685aba6498533a225c0a4224fa0d9c9ac20800891652b30948c49341a591a5e8684068781a69379c4fed3784121543b8878e16ce0b8e0908233ad32f639fa122c89174533a32e919768a3e0291014841ef48ccf4493219d8094a9d520e7818a229fe47fe0ba02906162f05d0555b0cbb42e80aab00cd88625555b0bae465da17401ed684d2155483d7955540bce5556019b1188e28cc162f05d013be0b17861ba4e5848b2245d14ce8cba465da9b6c54908d1e4348aa9910d080688029d014880a42069a03710367840de09264667a1751094a067605bf824dd0cd894995488015b02f1e861a0aad0a6750c88a8e41ebc84d1152b8a98c09dc2a6a553e03dad0a542a440f85040145d7267bc52a0aa44043da8f90089c07c2441d822d92e66899e466d013280a508bce463b978f8baf0a990116caa4802270a5407b5ca5d0533c14d1175c8cbb42e801494521c866c46278311c179c8b17426117398533a14d1197685d002870287c0f848f7a42928a4390cd88c4f152222c5d13de5ce6080088b7445b2111933dc245d175c8c9e0bab8763d0a148bce44cb011f818ee23e452110917429a22eb9197685d0029302938126e866c4326017382814067c458ba2f39207c04c02e730cdb199f0c9a0a130534439f239fd1bb40ddf037e01c68f1e45c91509c2eb90cb88cb7431e107286fb237dd1bb40de6039801d080e8248423a5686ec46ef21bc91bb40ddf06f3039d8e40c10051076041c136f07094385237680ddc0742073f12108200a245d0b5c05b102d60a40d08840886044383a6c0eac075c040f824b81d2e875a54a30299d19748c1e0a7f847fd4da4125f039f239f91cfe887706ed01bb81bbe0e17070d8389c1c5e071c039501cb80e6c0742074781c401cd40e8e038d01c9052c00e9f54ce8a6f80ea289de14d9814a853800750527223479525c8684051f014800dc40e9e4667a19d949c4529d0a3ca4be0a688c9e047d814294dd484ee44cd031e808e004fe42a0848a8533a14d1175c8cbb43a8a27781436075042380529d4f8ca77a02a0826680984066c424522f390c980c470a05216943004299d0a688529029f029fc5300a99203a8a2778143614a70ea1053445d7232ed193c08fb052f812290cd88470031d013b8142c899705e7218680c508ceb42cc121d8533a14d152dc88fb052f8122952700470074f21d41147c27c3468f21a450d0806880371035bcb94432ed0ba0075145332277819ee14a70314218a90ea0a92a0533a3a79147ca4be14ce853454a8214a40a7c053102970a4e00ea289de074f2529c0ea0a507450d828f949742eb909c884e24bc9818902058099a05e722f9d15565d5614ce8534460f053fc23fe873e46ed0273c139c0e17074f23a7d3236a4e225fa2eba1976873e473f237680ddc07420385054143364307946d493912ec6299e18f4047013a80cb6861d8b1782e2818e928dc245d0a688532052f9a66848ba14d11976a918429f014c40a60066c449ba18e8187451aa122e8534465da15150a4c0a4e049ba70043364610008e41672122e8534465da15150a48052543af178f126f0bcf178d19c3175d052905238545860f0a3a50ba028bd4947053fc23fe8e7f46ef81c904322056c162f04015478018a138920c3b0d9aa7788413c32ed189e0625111e019b133ca05c533e128da1e2f0400448b210f810fc087f024883aac1d760eaf460f0a36516ac05b1074b24a38e95c11651a3c8691434201a200dc40d9e5197058a123a279f82e502abc1754902e0b010c3b0c5113fb0e6c8cba848b2299d19748cda0667a17300ba88b7f05c3833ad124c851e37df27f4045528b28200a10710f241c000e304fae0abc209e1ceca7e70e7904ee029705088533aa2810b740eb7077783e5c0fb207f007f5012c408581d2b09f703c691f9685b102c404cb1240410b03a5613ee09308a1fc122c8a67465d2a22c50c68518028c828dc4cde252c03d623159139e04491283a18592f041001122c88be045f83b780ee88ece5337816c41dac848649a3250782002245914ce8409043f021fc088004410753020181d5ea66f1296016200e9c8c56422ca273c0c2c0d1f434301a941aae06c01293a26a9147c1856097d0a6742eb232e95094283245df02efc0c240c27033301f380fcca66f1323094b00b1007b1462b218a9139e1784536381cf91edc8dda35110a6742eb232e91ffe05e002f0819901f4c05d902ee03c7d0fd0a66f02c4016c41ecc89cf1283a93c90d20853c0687889590dac301e50548f8e03e601f250f10858802d884cb1236499bc4c8c252c062b218a90c2c1784439f237680e84102c058785dec50242818140723c194ffc3cde122c8cba45bb02de80f6084494a11040042eb22a3c0a904616500ca7fe07af23dad089225074bd2a2d6cc2541e110f0a84491283a22981a3c9534308f08a62e3705b10bf3a4f2835803598ba647640200c9b084cf28bab45d521a11078c1bb10de48dda06f3039d80e7c0e67299706ec4379237681bcc073e073391ff86ed0377c0e600e7f23ff05b113ee854014d580d9a53cf06ce8533a29b80a7413fb4baf01b890dca8684034501a581a74871a119e206a122e8cbb45bd816f81ef68c7a4dd1053444eb266f8315247881f5e94b218f4065c4a5189fa858797c585d5a2ea9170c50ee122c84884487a2338999c367935c423f85a7437793924863e08029189122f0a67429101860338c1759197486d00371276d8200217591a1c06d1040d225d85e3410010bac8696035203558091084d6420c02f5825f4993d0c8c1a101a1e069a0697a1c6865d29ddd439a06020657a19614f14064103190333d0dc48dc743420343c0d2c0d0e438d05d6465d21a691a6e8d3a43420343c0d1406de036881b94195e86584319276e829a218713aac14d10a4a0c7609f905d653a3087344ed60bc646338658829a23418183c196a18ce0ccf43208bc682eb230180c042f1a175c86084ec50bae4314a315917f4060c179d053453a90cbb863b09f78c2d0d9a848b29d5c65d424590d3406a10255092685cb02e5c93cc149523ec9d2849bc2f6d39c41a0419fe19b20a688545427e2283c4ef41a480d2c69360cd8861c063b02e3c675c1b410da286d243420343c0d140696069b81a250e3424590910a1c60e3ca327852d84aa8a040a67868f03668462e22de11548576158e8d7a434201b8827f64a5e19748cdb0c6d0684068781a680dc406ce4d710d2f468781b38170e2eae4e36245a478a2b1e4a0c92144dc50bab46cf21a200d22503a0d3406c913840926823b050688ffa377c73fc156417340ac750ec0ba68557817282d0498e8244410011a0e06c9040d223b8156c2d1a11d6959608008d1e034b022dd105c12220b8408ce16570400468f01a58116c8847121f0d07468721a101a1e0d9a06e382ead4d642eaa0dc406ce4de10dc705d5a2ea9122c8cba45cb02e5c99744a05111c1bb873f41971166c8e7e437707289342a112082142a69338459f8360410010d2c0d7f0244220b8575424591a0e8d0e43420343c1a3c0d37045ba4b4c45b439d90e788dda06ef81d081cfe0b6b24210916445ba22d9088a99822f8a94904a6da11440a9c6f720bac8d9a436721a101a1e0d07035f087980acc8a9b178d0916465d24fecf1341b453c5e8d0f3021091649198cba89fd97ea82a8056685e32154040d424591a0e8d0e43420343c1b340d3747cd08470b03091646cd2366d0d080686034d0361c0d8005814575a229c829c276c4f5424590aca857e022904a085d34245919748b7605bb8ba68df72347d0d0c06c04d132414122d9465844701539231434792f5a928a08900b8715d70bef0c910400468f035e8116c84240acb06f24809264f844f881a90e20bc6834b035e91194977c2eb436694cd41b3a14ce8a7b4cff8bab8e9411ff82e005949323094b00c54901e4be6978483420343c1a0e0d2f4caf091642e501618174c946542e1011484934720d324c24591a0e8d0e43420343c0d2c0d374ca7040042442243d08d04ffe0910890f44758233849341bb11bbc8dda06ef839d81d0e4ff60b80058402e50ba693160cbb845ba1118111e6ece122c8cba451b81eb10f689416445305e544dfc6ff44f542eb90dd886f25281a37681bcc0e76039f0399c0c54865c465ba2fece32c1cc10e648dda06ef839d80e7c0e870315231590cb88cb743391062829a23ffc4bfc07fc03b001d841df40efb03d203e7c0fa007de07f303fbc1ff693fb4baf01b890dca8684034501a581a74042c1301a28bc14560f1e50e307be87ff84f7828780f1e42c313bb92fc21d581dcc0f8e03ec86ed87e3424590a688cba52eca1460146e0f9703ea216d808580a2e1296018a918ac9784430b01cf91bb4073003a1040780f5884491283a524c4d5c2fac17dc1416080084884487a233d0f1c974d1d7c0ef703e701fc0376c3fda08008916429a2970108bc08be045f81d281dbc0eef03bf01e0527f686e2434201a58121c0ece4517a58e821625bc82002216810bc206a08028917429a2963d08c208c7024c012640e92076a077f812500f0493fb4baf016d80dc486e5434201a280d2c0d3a12d0a28bc14560ecf50e30eda865da17404a58062a462b25e110e7c8e7e46ed01bb80e60074203940396827fa1793059b2339c2e444f292c6c4f78a1e4245d27f6975e037121b950d08068a068f01a581a74256d421f01268126c0e9b03b3216d84ae4252c031525e110e7c8dda039801d08203c25071d3d05344517828ac1d2ea1c60ea10400448b295a110fc087f08b125644e9d25328475890f85cb85a292a623cf81fdc85b612ab818a94a6887304733a37681bcc073e03792551873b21cf11bb40ddf0376039fc0cb88c7a07bda871828783c6a4a6485b60ddb23cbc4a828e76439e237681bbe06ec073fa5398315294d10e608e6746ed037980e7c06f2032e231e81eeea1c60a1e078888caa713c39f41ea5296c1005175c84c1026113f782c21c70884d852f124a088aa113e541a0b6c5d2208008916443f011004d5c11949ffc173033cc245914ce8cba42548296c2e762e9e0c3833ae0e30151614b693c60bac8cba4657a196118cc063105e321b410da286840687836681b8e1255174f0a9a244b058849931c850587941682e002c385d5c1620f2341bb10de48dda06f3039d81cce102118ad091642eb232e916ec0b7707ef03f9c174e8bc650e80d9a894ba44c865d21b880dd40679199f0a5a199f06c60364816302d145d903884119024441b4143e81b46130c136a114c22da14bc24de0a688cbb438c839dc0a8a8cf70c5121f61119a34b91a5e8698434ca1a181a1e06880345036dc0d9c0d7e037082ead0acc8658433702f6c31c44a5c0acaa3010acd0cbb4376237791bb40ddf073b03a1c202e18a248de8dda073b02eb91c0c070904cf2132817fc219143152377911740ddf026ca383c269411c03a5686ec4378237680de20e06070f83878133c89f644cb89de868f21a450d080688034d0367827ea2eaa1cec8dda03761d2b8200a245d0a688cbb4523825f8490a86ee070701c28136e84da4221028ec09a486240265018a12816267a175c8e07073b8267917fc18a20858219148db1fa5179d05c5293306ec46ef237681bbe07090fd38383c09a4136a1cce8de603792191870fa37680dd886460862058810f8a44c85d7232ed3f4e8dda039801d08179c866c461b992482eb232e90c240c2715d505d647ff8181522bc24590b940b9a10f3935082f80bc682eb232e918b62c6a0cb08beb195d0b6729ff0400424429050105c116614ce85d647ff815804658a3a50563a17d84804a40f1218a34790d2086914e2021a101a1e0688028881b880dac0d9e0603a2ead175485d802ec933282002245914cea425453b022d9116e882e022282499094c04a82fb12423120c8459820022459105c04450244224991a5e8d0f036702e685d5490511a5e8d0f0367015f85d5424590910890f4232812984934100114ce869a4342034780d2c0d9a05d52900d14ec04884417211582bf08b68533a17591ffe056c11f7234790d2086914e2021a101a1e0688028881b581b3c0c0745d5a2ea90bb005d941e3091651e7a1a591a5e8684068781a680d9c0bab4a110baa8200a107810f69369104f053451eca37680e120e7604dba15083144245d0a6886fc03a1024dd200e05260314226dd282e39de08008a6742eb28f09176c23c5453b07918116c84241035040050fb08840487c1001476c21f60487a1098103487a103d3054010d9c8d0f036b238382002299d1ffe0a76028887918116c88b74603a109008900daa440d28da00d0807a103d320f382002299d0bac85ea02b088cf80ad80a9a02a708df51b348d9b436721a100d0c0d0f068381a681a4c0d2f036b08e0c1034a389453b022d9116e844846d10400448b21221121ea1c604239a9882eb23ffc0f4207a605dd88574603c1001122c8a6745d5a2ea90ae20b87045ba116514ec04a810fb024990d348684034b0243d108e081a43d081e98a8041001122c8a6742eb23ffc1b3486ce43420343c0d340d2f036b02499113c04a6040d2243d17760511180f0bab51970baa8200a2eb90dd8072a03980209d0b5485a945e721324165e0be744cf25d90735438180e121928133d05d6465d218b018b432ba14ce85d6468f21a410d229c4043420343c0d10051106cf04ee517568baa45db81771078c17080b8281be0aca856645570153045fa8c9a127611ba08008a67454d01538462c2301453b087d84466881a4697a10901a1e04594367015c45d5c100114ce8d1e468fa1a410d229c40434201a181a1e0688050f8341c1a4c0d2f06cf020691756842605c3811b8243410013c8c08b6512188b782002299d0bac8fff025a025ac096c0e9b03b503cbc0f340f3e03d081e880f4887a607a701010454a22d6453b0287c122c8a9a112ba36691b368d9e434201a180d10069a069301a44116c88b742240249908dc5fa20a689c4002442243d282c079244eb08a8508028a67429a227580ad8215d112ba1ea51b348d06060701a100d340d67098e214d8139c0a2e0793a1890099422a7030021cd91cdc8e6f46ed01bb81bbe0e06073b0376c1c1c0e86070d026790c50897f0e24882783200193912c434bd1a1e06ce44af05c2206304884487a8a080ad8053442e8085740f528d06060f028b845180c56458ba2abc1c8c8724479d237681bbe0b672e4f0bae473b239dd1bb406ee0398039a8179c84c0063b8be78533a14d1175c8cba465da1858186e0c3b061d02f390e60873250ae837681bbe07a9439f03a1c1a0c066c433b0895d1b348d9b434201a180d340d6703710373826388ccf429b014e0170c0c1e0517019c518be065a4320032680a0a3cae41222eaa0b10224f4683a34390d080d0f069b93bb8200289091a5e8698468781a200d200d7e045b222dd0aca85664212220f82442243d27ba8690468781af91194245d0a688cbb429f014c00a620937433621718900488c00acaa2140acd0d7a435f21a101a1e069a036721e8839821cc91bb40ddf073b03a1c200e18a60a688e1b07138285d0a18851209dd05d645e321b410da286840687834dc161c87aa11d6249a080084884487a1064084c206a105e206a0a688bae473b239dd1bb406ee070d81cc00e200bce44c3031f8d3a42c3843ec21e646bd21af91afc8684068781a200d3406ce034c21e88683a34390d080d0f069ba1ea835f24d141a1e06ce175506984344035f90e241a581b3421c017570465124d040045871e59841d84d9823b081a86ed01c181c2e608a1c360e27027705098533a28fc170e044a127d0ada0b0109374336219300b9c19f20b6076921b34a0d7434206d0848b212450d641b790dc2868403450341c0d340699024426dcc487c1615093414d10a48047109fd1337175506de507b0dbf865d2170017568d9a436721a101a1e06e206df832bd0cb0864103188ccf82e5015702d0421dc08783c5a0800891642eb210240814087e02208865817548d9a436721a101a1e06d0035f036fc3caa0bc64301015950bf42160195f05d6465d286190c040c06430304014437971d8376237790de48dda06ef837981cec0e870733901e82eb232e942c421790f2a82f190da086d143420343c1b340dc70e6b8bab82eb232e91af48d7b435f235f90d080686068781a200da006e2036001b380dc00bc645d5a2a6c170c0aea4667a2f5c19de32ae424c9e694533a144410ee3a5a080089164533a175919749f5b459d084e50812040a043f021fc08b28d1e468fa1a410d22868403430343c0d1006d00371036dc0d7c0dbf06cf0795417568baa45e321700170c06020667a33bd08a410010baca0ff440b0205c4264212f175505d6509282ead1b3486ce43420343c0da006be0f2a82f190c0405580acb05d6465d22e18421a8a9b02b8884750c04840e0baca11302b2a1560178c86d04342034780afc116641b232be14ce86be4f34a343c14ec0690116f0cba5083815991af486840371122782eb232e90c040c0605e321b451a1e0dc7244f040042eb278bc41de8a8e054782b1d1af486be43420343c0d9c0bab45d522e1c170c81be14ce85d650678835c17568baa42e002e1c170c206f4342035e81b6c06de0f2a82f190c04056642b2a15380bf41e684655a144031c410010bac8d9a436721a101a1e0d07035f1e5c82002245914ce85d6465d23ffc0968096a04b5812d81d36076a079781e681e7c07a203d223d380808080e05db02eec40f2209105d5236691b3686ce46cf21a100d0c0d0f034401a681b0e06d9036001b600d7c0dbf0348815990aca94160e32229d8139c0caf432c28250412c045942be01148124c8b87092a0aeb82b7011582c1432e91ffe0cee188d0916504082ead1b3486ce46cf21a101a1e0688034d01af80d22056545cd015f83520249a170e0b861037a1a101a3c0d7a1035a15c42b3414d10c0204ec1013a1700170e0b861034a81bd0d08773a122c8cba434d01b88918c245925a01166122c8a67465d22ea91b348d9b4367236790d080686068781a200d28069a03508359c1b0e06e206db836fc0d2209264667a505814b607924200a299d0a688cba42e80719108a41509453b0273808b288e70793a2b7c0b048c3e067701414195c8f2b447b218e1144c04c80297023fc13be190b46ed0379c1c0c0e46073b02679162e083b0260018a910f686823c450a67465d23ffc17568d9a46cda1b391b3c868403430343c0d100694034d0359c1b0e06c6036c81b880dd40d26034f01ac80d800d8f036c037381a5e06be06df81a44280e141603c927f54158e9c64429b014e014ec09ce0feb87f65089004560bb427fc50b288631032a0333d0c320679457b9225865d23ffc3fca0ccf430c82b9d15ee0679432a0321809e81a4d11ed0cba47ff81978188c058242b8019c534080654023701414091023da08b2857c0ae909164a0892d1848b2245d14ce8534465d232ed153405610fc4a17243f1c8536029c029d8139c0f274fd20116509500926424e024f90b980afb02320333d15d68cda066d832b909e8064003ca21450148e097e0fd3a37680df807420747824dd200e066c42980189433e4387c3c368c7e09fd0916429a232e908900572049322e6c129e0ccf4487814100ce28632078323cad0f2885160264025f83a56899e4c4e86ec848b222dd116c8448025409268533a7e1914ec719238c88a6742e8014d80a7009ce0793a7dc41e0c9d2b4376237790de48dda06ef837981c8c0e7607438399c200e74c2122c84884487a7da00a0a08f74253011650adc1602122c8cba47ff8195009e8046e4246023dd190c0ccf4623019c515b62bfe080089164533a175919748fff0f9287a750818076805dd83ce93cec9e8b06cd2366d0d9c8d9e434201a181a1e0688034d01b180d9206d90371037381a5e069102e507c990a2204884487a4c7111d6053804e702499170e08ce02c602abc158e856542d0219080ca80ccf4623019c515b6494e3e303c1a080085d6420401024081407594f4587a483caa0bc64f29a18081534159a0800853447ff87a7508180e9b03b401da81e5e0f3e03d101e911e9c080e079d27a2c3cec8d9a46cda1b391b3c868403430343c0d100694034d01b180d9206e206e7036fc0d22141603c9227583db485ca0f77217000b181ea83db71edb454d015840b1809164533a32e90b4085a14322819080ca8047a42530333d116c8459429c015c8338c2abc563c245914ce8cba42b322a680b181ea80f62a29d814de08b7445b211200ae4092645cb812980b4486420655019c4667c14d119748cbb4657a19610c8a0642062f83cad199e8516066d018c80f2884700523825f809fc8e1f4388237680ddc06fc03a101c6422a0100703362297c2a2c245919748b8705c3015c424fe09264667a1165094c06420b45040042eb27a05102e0eeb4f45879543d240bc64301015682b2c32e90da086d143420343c1b340dc73d090cba46bd21af90d080d0f037101b3817568baa45c3104e8f17879d1080085d6454702a3c1f5c8ac7435f2343c0d9c0bab493f8baa8533a17593cc08a760f1f82f190c041e6902b2a15990a9c79a23b6832ea080085d6455b817e810348caf4683a1a1036f410010bac9e46094b87954178c860202b2a1599156e054e10350a9b0603056682eb22f190c04055a0643815951af486be43420343c2e8286ce05c30bab8683a34390d080d0f068f036681a6e4a42153676e6282c84493a4911500a8b0401465da30e812fc066c431287841085418a039570a6747bf214443c342459197486d04368a1a101a1e0d9a069b8371c17568baa45c382e18918c2eb92ff09d5f038622f390ddc1cc60ba07496175c8e06070f8267913ec84ca026402f3913bc8e6643788e1e8200a14d11976882743762376d1bbc9dd446ed01bb81bbe0c37030d0379c1cec070c0707819b110f6862a4268814c408b8139208028bae43a123a191d0e874446ed01bb81bbe06f107030387c0e180dde038701cc80e101de20413a10a83bb2899e4312171c8200a2eb91076083a04cf2132809900bce44ef103f8200a10a80850099e4d4c89c78376237681bce0e06073b0773431543668a8041005175c8ddb46ef21bc90ddc0ddf06f301c301c1e0e670e2482f390994099e44bf020ec09a2087b422e09c78533a32e919fc0c0602b3235e90d7c8d7e43420343c0d1006e2036701b8017568baa4657a2e1892ac76910b6205b00f2307ea42d90f168200a14d13b120f1645ad81f91145c14ff08ffa1cf91bb40706070b81d0820581c490e97a21bc413c1078df6c14d1144e05094a7f847fd3814389e0a688bae42d8816b01e2e9d6943128313c3af287424e54a37680be2073e0517065c8cef04018200a32ed2058866c43982339c0ce40dda0727875b0104e842a02141cc18200a20e8083c16720a689d5d470ba1c311bb406ee039f01cc41d0c0a2e23d90401442b1a948200a14d119769d324e9d0478829fe11ff4315252bc0e7c8e7e473fa117011760dda03770377c0e0c072503a103a3c0e500e5a038d07124104e883a020f047940cd8853102a2a13913a361346145c14d2122c891745bf82e1c0948092642528937829a228b8e97c2c5c8134174023c414ff0e9491ff8200a10e4cebc18a91cfe8ddf3a390dda07230b17868f2347d0d08068603540355ca48c14d1145e19720e482c5e0a688bae461b81498389a2f3a38a48401429a22eb9083c056902f902b3c3a068e864743a72a50ddc0ddf02a0031380e180dde0bfc08278200a401c39f40827437621bc91bb40de6073b1c868200a10a8085204280e78240b1398207324a5b2377ce77c72b4315414d1197685d00707838681cbe1c494312018942058866c4398a30e80ddc04d1072b039ec09c4852e029803298173e16a617568baa45c312278e5084fb90dd88dde4379237681bbe0de6073b03a1c1cce102c0315215a4e294299d19fc0a7a03c8a1f500ffc0ff62fcf0534465da18942058866c439821cc50e648672061d037680ddc0ddf039f01c301c1e065c4268829f827147190a80439d91bb40706070b9c4985d721d091d0e8dda06ef839d80e6410220c550401429a21500200e8c4e074323a1d0ddc0ddf0386037782ff00827420f1c5286ef25df0803c29b80a740a7a09fda5d780dc486e5434201a280d2c0d3a38f30e67205f0d1f48250aeb86cd271f836741cf81d0e0e6738e5068406878341c0d340d2f0200224590910890f4467011a0db7c1148cf9414d1145c4f8a0fa807fe349d08b7444701120dd9c1cc10e648dda06ef81cf81d0e60f20be22f3a0800891646cd236790d080688068381a680d2208b7445b22238089004520228024991e5c07c51035058e0e1d239d91bb406ec27dd0917449ba496132462c6e08028534465da10a8085017f844e3a14c4324a13460d2297aa034417728493211481734519610f41c2f458b051151bbc86f246ef837981d0e0e670803902f8930870b134b6401e376c6e9a122c9c20049321a690d080d1e06bf8366808b28aeb457d85d485cd011480ba8946108b3097705530837848b21a6836dc5da2122c8cba46cd01b980ba885cc05cd024991a74868a03728333d18d419c61bb41cfa114e04742ed10916469b835181b8e092644539b5582e701894a2341b410d0836aa1a5c86860d65091642eb22ebc154c0abb041ba1128124c8b9a02530175115be160214b629ee111c22de0802883b041d014d10ba00a2b063d019711cfc86ee038801ca01cb404fe48f2816710a481722122c8d1e468fa1a100d0c069a03600249915d4849e15cf084e0b0304662f9709164533a32e90a740a6a0290028fc124c889e0de00333d17360baa4255211d008f22d9a1e3e84742a1309164533a32e915ce8aea424f02e182f4c249a0a688a2e09ef13ee82002245919748ccf4baf01b890dca881a434201a281a3c0d3a0c5f08b68533a6e5519fc0a7a03ea01ea40eca0ff603fb03f180f0207fe058784fed0dc48684068f19fd848b2299d0bac8cba4db6a2dd816ee0b7a03ec01fd90f18984405d3a2c3c0a220d9b436721a181a1e06ba0360036fc15d68ae744471b76848b2175908dc8b87049d015d9154e8bdb02f50658820022459119e0466040d211d049342c3c34d48b3a0d47818a90ad01b1d3697076e03e283c3d28fe8d6b46b7235bd0d080d0f03440341c1a5e0691024424f74487c3a590b641d96122c8a67465d24cc8170e0b8604932333d14b6047409550cbb421b04fb90dd88ddb46ef21bc91bb406ee06ef837980e2c071806f701c301cdc0e0f07438399c366a8c3a0ca29916848ba14d1175c84d10d9301391138c845444ab813281336092705e7215150c3414a20a688bae465da14c40a60066c422a018683234271e122e8534465da277c27dc851403762376d1bbc86f04379237680ddc0ddf0378837981c0c0e1f038c0393c0e180dfa070783a1c1c3c0e670d7ea14c40a60066c449ba339ca3641001122c89174533a1759175c8cba4d4da1328133404c805e72645813bc0bcf02f88134413f4978f04fba139108c80937428f01138094a1ad14c23069b9139e08b6468f2347d0d080686035401a941aae1ad4451b81100d38c26ad09a8888e097d0a674d63a273c357888b643a601da01e5c07a103d317a58533a3d5d0f5807b107b301d381dac07844287053cd2fac1222080089164533a1759197489cf045b234791a3e8690434201a181a1e0694035401a941aae0d2f0d52012f809ac84d4443f028dcd38c10010804080604038223826a009ab478783c6c26842679138c897e09a30459449d046e8667a2e18338c10051976842a0cc097f882240459831201894189e1a874727a37680e6007422059040145d7232ed34ea861a0673819c8179c859c43982399d10740dda06f3038ec0de40ad6442b08278d2e0cbb84fda13f90a24277a0c2813420d100691282d0f6742d9078483c3216c87bf4697927dc86ec4d3186f0849ba277808e213f21bb406f10727839381636681e19769a53033623a1d1bbe0dde27dd040145d72688910741a0d166f05344312814c434964fba08a0206a2f4a67f608dc12221a1e36fe0802891745d7217400dd88ddb46ef21bc10de48dda03770377c0de20de606f781c601c9e072c073d037b80e180e5e03a4037e81c9c0e670bfc02c6c3432883a0d11211c43440893742e4052fc12ae0599433e213950be2506a175c9a0d2eeb053442e80145008e2054542e4013e82ccc245d175c85d0092c22cdd124e05f105cf01150179c867c45ff84e582f88c7f85d7216650b3485f102380c7f865da339c0ce4166614ce8632029006718667a2e18a06c367d0d141ae2116c84502fff0917429a228a808e0054542452149091342278111c206a08a05f922e423a1e15ae15ea08028534465da10a8085017f842712189409a28a4e0cd9040145d7210781556082745e721890bfc410a80850138a0a6885c5063d8293c149c675a10d4209e0b38857a446f844c865da30ec186c06740577014a118fe5e3e175c86ec46ef237681bbe0e7603a303a1c0c509022465da30d80c50862528df0a6742b6066e50a201873336f0786443d0f7a82002653d08040414044706548335c8f1a443d0fcb8ca5a10050a6885d00cc601d601dd407d603ce03f380fd207c9078b213b00858086a045ba209d0dd88dde4379237681bbe0de60723039d81d0e0e670803866381ebc8b17203d0a67451f184f829a221e81d2e0ecf03c2a1e201e0e078a03c701e4009d865ea0e188e1a43770377c1d0c0e6f328906ee1d1d042c021b04fb9116e995d0376237790de48d1e468fa1e111bb40ddf06f301a100d0c0e46039a039d81d0e0e67036801b880d8010070c07018a10c48101632450400448b2299d147c184f025d05ffd08b4982f041581148c1c462e5313e8c1f329904004ca5061b4c2a421a8c9a43ffcca3c64a518ce0632328d189e1e3d042c328504ca03002327c3364175919748450045b234790d080d87036801b88178c8ccf455d01730187e2c1a08028bae43ac03ba80fac079c07e701fa497cc1001116e842108b5042c32330628427084da8314230e83364189431441738a0542eb919768bce4c8b230dc2eaa8c7b304f06252e9304ca179d05d64c5ea2ebcc8442eb90dd88dde4379237681bbe0de6073b03a1c1cce100729990e1b0713813b8284411401574190342630631cc6f4299d08a00aba045b234791a3e8691434201a180d10069a035081aa01abe0d870371034980d4a0d57035901ae80d800dce06cf0134013b618e144bda1124147c147a04d5a175115bc160214ce987d451f84f4848b2299d116c8d1e468fa1a450d080686034401a300d3406a1037101a940d640d6f0427a627012f60926451f813d10a0029ee14ce8a3e0a0b2347d2e66868605c3018601b9c19c6113c249a316c8684068f0114045b43ffc1e2c8c1f1e3d05d6434d01a841abe0d87036801b88178c8450045b2347d0d20869143430343c0d100d26035901b001b9c0dbf06cf18958c4e899e87ff821e87e7c37687034299d19748a56023c029ed0954852024610916465d262080cac9888049322e680ba88b860667a33b8190c09db30cb0a67465d22e1c147e05d44a06922782eb22f580bd005ea0c338245914ce8926423602e6813d689ee44eda29a808f012aa0fd0887a1e3f0fff06d501b780c08195a0800881a42192341d0d08346e08a42c1a170e04480aed0400448b2299d124c846c05cd027a9160c8a6a02131509849321a1034d43ffc154e061915d505d645ed174d840d25e50bffc299d0c30052213570400468f2606d0d0804ba2f5708a60a9a055210d085c6e0f5285b21e0d07f642d9078c87e3216c83c4c1005107c083f09fd08a630530cbb432e232dd18ec4216124c8b87049f234ed1a7e8684034401aa00d58604e0d34869c434201a201aac06aa3027151d2bad1812197706250cd90cbb432e232dd0c72421609a2138a0802891742308231c09285072171c24de1a3c8d1f434201a180d500d57302707ac42249495826809a7833d033d82d34371c9fdc235849f41759175c8cba465da185818740c37033622f390cec05f40667a2f19170c0aa60aed0400448b222dd116c888e022401148808c10050850042a09cb0a6742eb232e90b980afb0667a15d115d68a4602f60517849f42ead26642eaa094c121a14ce853c099293fb8200224591b348d9e434201a201a0e069a034882069124c8445116f0baa4243251a4367410011a0e06e2040d24fec111c0bab4a3088b78906873e85230112049f424591974869a0371048c4be1422dd116c888e29b70916465d21a680d420d4e03540356c0dc4092644cf8333d08a204aa4a84226fd11d40620131f081a44932233c11d412160d0806e227f70d07103506914a2101a201b3c2eaa14b6333e1a3c8691434201a200dc40d9e09fd9500829a233ad166c8a4f029288e6848ba14d112ac095a0a8b10431ab7174a1a3d0bae465da31dc0c744062122e85344bc4816710944093f0a8b0917429a21284128e151618d613d21976865c465ba46550c74067a0399219b11bbe3a1e14ce89cf04e70f56865da33d80cf416a6122e8b374a60059986cf0bab842f8217878b422380a9c085f045ba20dd1a3e86861a2f0916434d01a842a12249a0ddc381e0d2297334344019f81ade29ee14ce8d07468721a101a1e0d6b06e3972884cb81938284c174018ac8be745550b17863b830dc0cb8971e0c510bde15d509db09e9081a43420d07829884e483a123a1d1bb40ddf039f01cc8a67c53b85e7417590d8c06d002c602f190ab4414a199e92211b350bae43142311c179c8c7705558be78533a32e91a3c8691434201a200dc40d6f09fd8333d14ae29ee27f629ee0e6052e21ffe0c1e1df70fff060f018407e7c377c39941e59193c3cee29e839fe10ce209e09842f3a080089164533a175919748d07034a01a680d420d4e06ad8361c0da00da706dd01b880dd416c346cda367d0d0c068a034f0355c0d800db706e701ae02da416e6049321484127c96ee0667a173014b40622033ca29ed160c84e042fd0213813fe263e0bac8618026b215d90ce289e605ef02c9c637c100114ce85d6465d22e680a5815094b6a8333d0a440618026b215d908340bde040d21098a78c17590c4416c60cf3091642eb232e9170c0b870a4c04cc8199e89264311019e52a128b06427022cfcaec42459197495004b5a05a750b9405d445c302e1c29300ccf4493218880cf28b3b2a130916465d217000ba88b9a02e602499199e949e030c05a810d1006c202bb216440b20093e4338a1a810d141ba61a7e06e80a38093e82002245914ce8cba4b20a14b014d40a6b0295029682930092643248333d0ba886180b29015d915d68af6057d059682cba967d420101194082c08f7049f212150d3c86861a5d040042eb23ffc103496660b37819c517b60bc64553a17f10d74860643430dab82eb2373d0dd08d0f0344035d80d580aa745ef04d682eb226e8098a09ab45e321ab117b60688037406718b0922d990d0c365e080085d642b102a6c0a9c0bc6440d213142fe410010bac86c14361236191a1e0688034501a981a7e06e806ad024f90ce284d642f702798b0ec1001122c8a6742eb232e92bc6092645c3814840ba885cc0667a18602c0e1612434301ad81b2e0a7b45b3258710d8286c246c32343c0d10068a0353034fc0dd00d5a049f219c509ac85ee02790106025f410010bac85764575a2a6c0a9c0afa05e322069098a13821a4c069e06ab81b001b9c093e426b215d90ce2883604f308db8533a57c4127c869e469f234fd0d408686068781a200d1406b6036e01ab00d8406e9053da13590aec8671450f82f7c637c299d0bac890702328119814f686b6434301a941aae0dce026b219c50bdc12fa0bac8cba45cd054250ba88b860667a18880cf284e045832281c17ee192a080089164533a1759197485b20abf056a5111c04480ad621a101a360d1e0373022d9086488460211056bc124c8d36469ba1a711a748686068781a200d1406ae036881aa80dca099f04dda26f914d40a5a0a4c14a18533a2e680a58532a1a0e069a0350955482002245914ce85d6465d211691a3c8d1f434821a100d0c0d0f068381a680d500d5b036801b880d3c06c006e7036fc133e15604296029a814d60a5a0a4c02499127c8ccf4a0682f190c4209be426282fd817dc081a432b2106419b615da0800891642eb232e90892045a468f2347d0d080686034d01a841ab60d7706c381b880dd4069e03528355c0d800dce0a2b81751170c0b870a4c0333d124c862228bb05d6465d25421137e85f9031102f19199e8c2e05c30175115f42bae080089164533a1124111c0448040d224991734052c025521094a8441001122c8a67468f03658116c845a45b321204111c0448042d020690d0a8d0e43430343c0d440d370a85892682002299d14dc13fb4371237191b8e86e4434201a181a1e0688068f01ab81a1c06aa045b211690892088e04cf82069108c26ee080089164533a36691b3c868403440341c0d3406a10348822d908b4888e022402069124c842205cd014b025542e6825541aa01ab653060828206a0a688c3a052709b68487a4d1845b44da85d5432ed0e6087324860a37681bbe073e0743832dd0cb8864c20b30ddf0e790bab49678baa865d2538c24c053ae19768668030d14a982eb2538c27f605d446cd21a101b0e06d029b905d646e32371d0d0c0d0f036201b4428be2c1a0800891642288227c10348d07468721a101a1e0d1e069b8412c45bc2eb9196e94c90cb9104c0c5111950c5514c709550c7703270bce83512351d0d0c0688035483578133e26ee128c239a122e85d002560b9e873b21cf11bb40ddf03a1039fc8f6452cc1e2e85b20fdd0b5b05ad079183bb22d6c767c1bf11bf68dda06f301cf80e8a48420c4c18a209d814d218f40470032e213f11cfc86ee0e2106210667a50345e34245914ce8cba42908148893cc18f8675c299d0a580a5a24fb141644d3a347d0d0c355e09a026ae14ce85d6465d21848184c061403d8a112408b48d1e468fa1a100d0c0d5b06ab826fd14d426ae122c8a67465d214640a3429ee14ce8cba42e881730199e8522030c05034154e15da084c16020b2419c60cd88c7b02e28ceb8339011c42ce42e38675c343c697c226c25241484111e26ae0bac8cba46130309c2c141a450d10367a0c422f1a0b222a9e09c08b06433ca12a9084a0bf6157709164533a32e90ba20b9a02e602499199e8a46049f21860281a04d642bb219c5106c09e6097d064c0cf90401421c010d0413c34790d208684068781a681a5e4cde23c21006122c8cba44a782e6c121e8ccf491086968200224591b3486ce46cf21a101a1e0688068381a681a5e06910487a1221129e09264232824e89d942e68829c3ffc0dac0dbf03020cab8378870583940396892c42ffc5e742459280832ea0ddc1c2a14ce844904e788b7850f0c9682f6061982240116515f615d2089022de185c06300ce313fe0e790c9f0623867c852306718200217590a922c6a0b8205c224f3068a1a7506840d2d090f4477081a86ef8704862b240f83154299d19748cfb033f0ccf85e721330413c34790d228684034401b881b3c133217570401443b010d8413c245d0a688cbb42e8014701474092b04978259c2a2c32ed0cb89248082d062882db128e8200222dd116c882e0423881a8200a14d1197493ca0667a18441d7c0ef707a301f381f7407f003fc84efc7fb410050a688c57076383bfc1e9e0fa603f083fa80ff407fe4517021d8086c05b626010d1e034b131e82eb23ffc0d7c06d602b2a2b1d0bd4301e1034884708b30c1e0fd504004533a17591ffe05460547015200a9205e2075501d580ee20ee6079b03e380fb20fb703ee01f791f7e07e002028203c0bb40bba098b81e250960132c09c024e0c17568baa49c3040351af48d7e434201a200d340698266f0a674288830787e341b391a1e06be201b040149b702ea90d9c8d0f035f02b1c1f568876021b04d30104e86ec46ef237681bbe0e760743927589b321a690d080d9a09b38bab8376237686f3c2e68967c299d26c08684068f01a581b344cea0d2806e2048b24cc817568d9b436721a181a1e06c0069782e680b94092649a8224e82ba4299d090c8488428708f78200a401d1d0e8ddf06ef021d8413c47b4697c299d1af486be46bf21a101a1e0688034d01a400d9c069805d5a4cdd14ec4a32122c84884487a24ec129e249a122c8cba45cd01730124c85c4199f0a67465d233ec0cfc053c053d0333d0dc486e5434201a281a3c0696069d01221121e8916445b222dd094c093a124d04014533a14d1197488ff093084bfd19f40cfb033f033f8199e8fc64371228bc0d080d7a056383ead10d6043a0307016e0251c209e10d412fb25e50c1606070bce8200a2eb9087208274379237980c10060c07338bce8200a4b8c087208274376237791bb40ddf073b03a1c200e12754971216d00b943eba0a2c14d20b1c0401421c8209d0dd88ddb46ef237680ddc0ddf06fb037fc1bf411500967118a82288223c49342e68493412a00b9849f6122c89174533a14d1158e8d7a46bda1af90d080686068781a681a9c0d5f06b381b240dc40d26035281ac80d2006ce05d5a2ea90b92128c44e70273c0a6c0538053b03da9131c097b09510122911bc09374252814c0124c84ae424f0113822cc32e911ce103a03e021411141c89da46778333d0b88066e24b30d7a435f21a101a1e069a034801b381756928c175506f248091289848b222d9250622de0dd88dde46ed0377c0e7c0e8723d904a8024f092686ed01cf865bc2e5c172c0916465d22e1c170c09264667a34e90d141b960a688cbb47ff82ea91b34868406c381b6415fe8580461f022981ed48c464274819d80c50866c430b114c824e122682588a6785c30ccf86fb237dd1bb40de603a101d048f6411b04f7432ed0ba046460cdc0cef199f0cdb0c3305ca0924a40b85d5439d90e788dda06ef81cc00e840e7f220f05ca15ff06ec46ef21bc91bb40ddf06f301cf81d0e0e67220f0916465d235e90d7c8684068781a680dc406ce091782ead175485c202e0824991736333e122c8a6744af0257c493432e91b0e06e2057fa1730667c23e849bc170017568ae748250d9b834206e2865da19e819ec2d3e122e853442e801515242c0b4e44ad8b9f85d7217f855fc363d0d0c366e15de12921a1e1b3a175c91fb19770b5624190dda0e850a67429a24781096204e60274827581ed48f5b44530112423ea116a0c7433ae175c865c465ba31dc83941971196e864c064d819b10c722f3a1a3c8d1f434201a181b0e06c002c0217442ba4343c34842eb91976865c465ba18e818ee10540cd90cbb431d0339c2ce443c465dc21ac8ea410050a68912208e9a3418200e8fc64743a16c01bbe0fab46ef010e8413c1005197691c7439821cc91cce8dda06ef837980e7c0e87037911ba8200a32ed231c042c08d9818a11cec873c46ed0377c0dd80742073f8209d08740fab42d6016c01f5c90eb1f8d04014533a2eb919768c3e08cba37680dd807420413a10e81076041e07d5a16c00962104907e323da9220e86250312039f90cd88bce4377031ec1cd42f9e0e7c118c45d721971196e8c7720bb059a459ba33982e44185823040fc642d8021e87d5c24dd104e8dfa46ef8dde861f040b020923daa080289174533a14d1197685d0084d844d10e7c8e7e473fa1d051bb406ee06ef837980dd806fc03a103a3c1bfc07280392037dc104e914c0336245400858086e021d010701074041e07d5a1229096205ac07d72193011f410a6049ba18a9162e8aef0252216690a7c05a40cf90917429a212c812cc24de19b40c3a07ada245914ce8cba42588273c08920aea46bfa1b010d080686034d01b881a3e0d9b0667a116919f605cc02290414c2ea41005175c8cbb432e232dd20b0067202f8819b1179c8e87464d8377c1f5c8dde02d60209d08743eae08028917429a232ed103611064259025980a880937437e237e91bf68dda06ef837981cec073e039901d142218910920b90628488383f190b60086b1f57106419770a674258810050a688cbb42160219810d6042a042b010a41f5685ac02d803eb91f8c8d06085a8430421d00628473b21cf11bb40ddf03a1039fc0cb88cb7431d1085829a22eb9197685d0061f041241ed48625031202f3918ee065c439f239f91cfe874146ed01bb81bbe0de6071f81d081bd60722074701c900e780df7056b819b118ac848a458ba23780b8a0aab0675a15e9149c1132197687304399237681bbe0e76039f03a1c0c50865c465ba18e8831432ed213610a7461f0429920920730439923da91bb40ddf031281cf81d0e424e212418aa175c8c3e082483da90c48102c45e721d0918ee0dda039f065c865da39d90e788dda06ef81cc00e840e7f20b710590cb90cbb42e8042110e60873246ed0377c1c8c073e074382c5d196e861c0326066c85d7232ed20e2107946ed01cd80e84066c430d02f3919361802175c85d0072301cf8162e8cb7461b0326c5e742eb90ba0064c082c21cf91cfe8dda06ef81cd80e480600058ba30d85e7432dd20c2067a0cd90bae432e232dd0c720bfb179d0fc6432e241600ce419b2175c865c465ba17c4192e2f3a170e249a197486c9037101681172c333e0c002f3a186e2f3a0890249a0d0c1b0214ce88a604e7022d90b02902d1a3d06841a3d08b7436021a1868fc17c44fd42eb919768c36030e1018848b2245d11ce047c047d824dd1f5c849c02d0a2e5c49343159205818aa1b3486841b0f0bae465da18900c4a0bce430d066c85d7231590c548c3703120bce85d72305c181e2f3a175c8cbb462b218a9186e0c3a05e72311c33641005175c897f0260100386f30e67840d224991a1c8d0f1a6f0601060f0307c1f8c8fab42d80564829a232ed0d0006820cd90bce4413a399d1bcc1bca

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17549 21644 == neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17549 21644 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 43, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b20 : f 20 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b84 : f 84 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 77, 79, 97, 137, 169, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b48 b68 b84 b103 b106
